import OMAReductions.R_oeis_a350400_R1

/-!
# Step `oeis-a350400.R1.H1`: finite count certification for `n = 0..1000`

Proves `OMA.R_oeis_a350400_R1.H1`: for every `n ≤ 1000`, there exists `k > 0`
such that `OMA.S_oeis_a350400.b k = n`.

## Attribution
- Proof formalization and certified kernel verification: `@bdolan02`
- Problem statement (`statements/oeis-a350400.lean`): `@max-otc`
- Reduction (`reductions/oeis-a350400.R1.lean`): `@perturbedmuffin`
- Witness table (`k` for `n = 0..1000`): OEIS A350400 (`https://oeis.org/A350400/b350400.txt`,
  Robert Israel's inverse table of A350399)
-/

namespace OMA.Proof_oeis_a350400_R1_H1

open OMA.S_oeis_a350400
open scoped Classical

private def P19 : Nat := 4849845
private def P433 : Nat := 274580926751004809394139657569159754113980817745962841893428958948415841198959472372732545829229887366290919909234108145876792705029485539736717626875355662728188895434817814985
private def SMALL_MASK : Nat := 0x1861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
private def smallPrimesA : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]
private def smallPrimesB : List Nat := [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]
private def smallPrimesC : List Nat := [271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433]
private def smallOddPrimes : List Nat := smallPrimesA ++ (smallPrimesB ++ smallPrimesC)

/-! ### Kernel primitive bridge lemmas -/

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_beq_true (a b : Nat) : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
private lemma nat_ble_true (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq

/-! ### Certified odd primality test up to `190860` -/

private def isPrimeOddSmall (m : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight SMALL_MASK (Nat.div m 2)) 1) 1

private def isPrimeOdd (m : Nat) : Bool :=
  if Nat.ble 435 m then Nat.beq (Nat.gcd m P433) 1 else isPrimeOddSmall m

private lemma P19_prime_iff (m : Nat) (hlo : 21 ≤ m) (hhi : m ≤ 433) (hodd : m % 2 = 1) :
    Nat.gcd m P19 = 1 ↔ m.Prime := by
  constructor
  · intro hgcd
    by_contra hnp
    have hm1 : m ≠ 1 := by omega
    have hqp : m.minFac.Prime := Nat.minFac_prime hm1
    have hqd : m.minFac ∣ m := Nat.minFac_dvd m
    have hqsq : m.minFac * m.minFac ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hqle : m.minFac ≤ 20 := by nlinarith
    have hq2 : m.minFac ≠ 2 := by
      intro h2
      rw [h2] at hqd
      omega
    have hqge3 : 3 ≤ m.minFac := by
      have := hqp.two_le
      omega
    have hq_dvd_P19 : m.minFac ∣ P19 := by
      interval_cases m.minFac
      all_goals first
        | (norm_num [P19]; done)
        | (exfalso; norm_num at hqp)
    have h1 : m.minFac ∣ Nat.gcd m P19 := Nat.dvd_gcd hqd hq_dvd_P19
    rw [hgcd] at h1
    exact hqp.not_dvd_one h1
  · intro hp
    by_contra hne
    have hdvd_m : Nat.gcd m P19 ∣ m := Nat.gcd_dvd_left m P19
    have hdvd_P : Nat.gcd m P19 ∣ P19 := Nat.gcd_dvd_right m P19
    rcases hp.eq_one_or_self_of_dvd _ hdvd_m with h1 | hself
    · exact hne h1
    · rw [hself] at hdvd_P
      have hfac : P19 = 3 * (5 * (7 * (11 * (13 * (17 * 19))))) := by norm_num [P19]
      rw [hfac] at hdvd_P
      have hle19 : m ≤ 19 := by
        rcases hp.dvd_mul.mp hdvd_P with h | h
        · exact Nat.le_of_dvd (by decide) h |>.trans (by decide)
        rcases hp.dvd_mul.mp h with h | h
        · exact Nat.le_of_dvd (by decide) h |>.trans (by decide)
        rcases hp.dvd_mul.mp h with h | h
        · exact Nat.le_of_dvd (by decide) h |>.trans (by decide)
        rcases hp.dvd_mul.mp h with h | h
        · exact Nat.le_of_dvd (by decide) h |>.trans (by decide)
        rcases hp.dvd_mul.mp h with h | h
        · exact Nat.le_of_dvd (by decide) h |>.trans (by decide)
        rcases hp.dvd_mul.mp h with h | h
        · exact Nat.le_of_dvd (by decide) h |>.trans (by decide)
        · exact Nat.le_of_dvd (by decide) h
      omega

private def boolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

private lemma boolEq_true {a b : Bool} (h : boolEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [boolEq]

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

private def smallMaskMatches (t : Nat) : Bool :=
  let m := Nat.add (Nat.mul 2 t) 1
  boolEq (isPrimeOddSmall m) (Nat.beq (Nat.gcd m P19) 1)

private theorem checkSmallMask_ok : allRangeFuel smallMaskMatches 10 10 217 = true := rfl

private lemma small_odd_prime_iff (t : Nat) (ht : t < 217) :
    isPrimeOddSmall (2 * t + 1) = true ↔ (2 * t + 1).Prime := by
  by_cases h10 : t < 10
  · interval_cases t <;> constructor <;> intro h <;> first
      | rfl
      | (norm_num; done)
      | (exfalso; exact Bool.false_ne_true h)
      | (exfalso; norm_num at h)
  · have hm := allRangeFuel_sound smallMaskMatches 10 10 217 checkSmallMask_ok t (by omega) ht
    unfold smallMaskMatches at hm
    have heq : isPrimeOddSmall (2 * t + 1) = Nat.beq (Nat.gcd (2 * t + 1) P19) 1 := by
      simpa [nat_add_eq, nat_mul_eq] using boolEq_true hm
    rw [heq, nat_beq_true]
    exact P19_prime_iff (2 * t + 1) (by omega) (by omega) (by omega)

private def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => Nat.mul x (listProd xs)

private lemma listProd_eq (xs : List Nat) : listProd xs = xs.prod := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp [listProd, ih]

private theorem P433_eq_prod : P433 = smallOddPrimes.prod := by
  unfold smallOddPrimes
  rw [List.prod_append, List.prod_append, ← listProd_eq, ← listProd_eq, ← listProd_eq]
  exact rfl

private def checkSmallPrimesList : List Nat → Bool
  | [] => true
  | q :: qs =>
    if Nat.ble q 433 then
      if Nat.beq (Nat.mod q 2) 1 then
        if isPrimeOddSmall q then checkSmallPrimesList qs else false
      else false
    else false

private theorem checkSmallPrimesA_ok : checkSmallPrimesList smallPrimesA = true := rfl
private theorem checkSmallPrimesB_ok : checkSmallPrimesList smallPrimesB = true := rfl
private theorem checkSmallPrimesC_ok : checkSmallPrimesList smallPrimesC = true := rfl

private lemma checkSmallPrimesList_sound (qs : List Nat) (h : checkSmallPrimesList qs = true) :
    ∀ q ∈ qs, q.Prime ∧ q ≤ 433 := by
  induction qs with
  | nil => intro q hq; cases hq
  | cons a tl ih =>
    unfold checkSmallPrimesList at h
    split at h
    · rename_i hle
      split at h
      · rename_i hodd
        split at h
        · rename_i hpr
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hmem
          · have hle' : q ≤ 433 := (nat_ble_true q 433).mp hle
            have hodd' : q % 2 = 1 := by simpa [nat_mod_eq] using (nat_beq_true _ 1).mp hodd
            have hqeq : q = 2 * (q / 2) + 1 := by omega
            have ht : q / 2 < 217 := by omega
            have hpr' : isPrimeOddSmall (2 * (q / 2) + 1) = true := by rwa [← hqeq]
            exact ⟨by rw [hqeq]; exact (small_odd_prime_iff (q / 2) ht).mp hpr', hle'⟩
          · exact ih h q hmem
        · exact absurd h Bool.false_ne_true
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true

private lemma smallOddPrimes_all : ∀ q ∈ smallOddPrimes, q.Prime ∧ q ≤ 433 := by
  intro q hq
  unfold smallOddPrimes at hq
  rcases List.mem_append.mp hq with ha | hbc
  · exact checkSmallPrimesList_sound smallPrimesA checkSmallPrimesA_ok q ha
  · rcases List.mem_append.mp hbc with hb | hc
    · exact checkSmallPrimesList_sound smallPrimesB checkSmallPrimesB_ok q hb
    · exact checkSmallPrimesList_sound smallPrimesC checkSmallPrimesC_ok q hc

private def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memNat x ys

private lemma memNat_sound (x : Nat) (ys : List Nat) (h : memNat x ys = true) : x ∈ ys := by
  induction ys with
  | nil => simp [memNat] at h
  | cons y tl ih =>
    unfold memNat at h
    split at h
    · rename_i heq
      rw [(nat_beq_true x y).mp heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih h)

private def smallCoveredAt (t : Nat) : Bool :=
  let m := Nat.add (Nat.mul 2 t) 1
  if isPrimeOddSmall m then
    if memNat m smallPrimesA then true
    else if memNat m smallPrimesB then true
    else memNat m smallPrimesC
  else true

private theorem checkAllSmallCovered_ok : allRangeFuel smallCoveredAt 10 0 217 = true := rfl

private lemma smallCovered_sound (s : Nat) (hs : s < 217)
    (hpr : isPrimeOddSmall (2 * s + 1) = true) : (2 * s + 1) ∈ smallOddPrimes := by
  have h := allRangeFuel_sound smallCoveredAt 10 0 217 checkAllSmallCovered_ok s (Nat.zero_le s) hs
  unfold smallCoveredAt at h
  dsimp only at h
  have hpr' : isPrimeOddSmall (Nat.add (Nat.mul 2 s) 1) = true := by simpa [nat_add_eq, nat_mul_eq] using hpr
  rw [if_pos hpr'] at h
  unfold smallOddPrimes
  split at h
  · rename_i ha
    exact List.mem_append_left _ (by simpa [nat_add_eq, nat_mul_eq] using memNat_sound _ smallPrimesA ha)
  · split at h
    · rename_i _ hb
      exact List.mem_append_right _ (List.mem_append_left _ (by simpa [nat_add_eq, nat_mul_eq] using memNat_sound _ smallPrimesB hb))
    · exact List.mem_append_right _ (List.mem_append_right _ (by simpa [nat_add_eq, nat_mul_eq] using memNat_sound _ smallPrimesC h))

private lemma dvd_list_prod_prime (m : Nat) (hm : m.Prime) :
    ∀ qs : List Nat, m ∣ qs.prod → ∃ q ∈ qs, m ∣ q
  | [], h => by
    simp at h
    exact absurd h hm.ne_one
  | a :: tl, h => by
    rw [List.prod_cons] at h
    rcases hm.dvd_mul.mp h with ha | htl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨q, hq, hmq⟩ := dvd_list_prod_prime m hm tl htl
      exact ⟨q, List.mem_cons_of_mem a hq, hmq⟩

private lemma P433_prime_iff (m : Nat) (hlo : 435 ≤ m) (hhi : m ≤ 190860) (hodd : m % 2 = 1) :
    Nat.beq (Nat.gcd m P433) 1 = true ↔ m.Prime := by
  rw [nat_beq_true]
  constructor
  · intro hgcd
    by_contra hnp
    have hm1 : m ≠ 1 := by omega
    have hqp : m.minFac.Prime := Nat.minFac_prime hm1
    have hqd : m.minFac ∣ m := Nat.minFac_dvd m
    have hqsq : m.minFac * m.minFac ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hqle436 : m.minFac ≤ 436 := by nlinarith
    have hqle433 : m.minFac ≤ 433 := by
      by_contra hgt
      have hrange : m.minFac = 434 ∨ m.minFac = 435 ∨ m.minFac = 436 := by omega
      rcases hrange with h | h | h
      · rw [h] at hqp; exact absurd hqp (by norm_num)
      · rw [h] at hqp; exact absurd hqp (by norm_num)
      · rw [h] at hqp; exact absurd hqp (by norm_num)
    have hq2 : m.minFac ≠ 2 := by
      intro h2; rw [h2] at hqd; omega
    have hqodd : m.minFac % 2 = 1 := by
      have := hqp.eq_two_or_odd; omega
    have hqeq : m.minFac = 2 * (m.minFac / 2) + 1 := by omega
    have ht : m.minFac / 2 < 217 := by omega
    have hq_sm : isPrimeOddSmall (2 * (m.minFac / 2) + 1) = true :=
      (small_odd_prime_iff (m.minFac / 2) ht).mpr (by rwa [← hqeq])
    have hq_mem : m.minFac ∈ smallOddPrimes := by
      rw [hqeq]
      exact smallCovered_sound (m.minFac / 2) ht hq_sm
    have hq_dvd_P433 : m.minFac ∣ P433 := by
      rw [P433_eq_prod]
      exact List.dvd_prod hq_mem
    have h1 : m.minFac ∣ Nat.gcd m P433 := Nat.dvd_gcd hqd hq_dvd_P433
    rw [hgcd] at h1
    exact hqp.not_dvd_one h1
  · intro hp
    by_contra hne
    have hdvd_m : Nat.gcd m P433 ∣ m := Nat.gcd_dvd_left m P433
    have hdvd_P : Nat.gcd m P433 ∣ P433 := Nat.gcd_dvd_right m P433
    rcases hp.eq_one_or_self_of_dvd _ hdvd_m with h1 | hself
    · exact hne h1
    · rw [hself, P433_eq_prod] at hdvd_P
      obtain ⟨q, hq_mem, hmq⟩ := dvd_list_prod_prime m hp smallOddPrimes hdvd_P
      obtain ⟨hqp, hqle⟩ := smallOddPrimes_all q hq_mem
      have hmq_le : m ≤ q := Nat.le_of_dvd hqp.pos hmq
      omega

private lemma isPrimeOdd_iff (m : Nat) (hhi : m ≤ 190860) (hodd : m % 2 = 1) :
    isPrimeOdd m = true ↔ m.Prime := by
  unfold isPrimeOdd
  split
  · rename_i hge
    have hlo : 435 ≤ m := (nat_ble_true 435 m).mp hge
    exact P433_prime_iff m hlo hhi hodd
  · rename_i hlt
    have hlt' : ¬ (435 ≤ m) := fun h => hlt ((nat_ble_true 435 m).mpr h)
    have hm_eq : m = 2 * (m / 2) + 1 := by omega
    have ht : m / 2 < 217 := by omega
    rw [hm_eq]
    exact small_odd_prime_iff (m / 2) ht

/-! ### Prime tree `uTree95430` and exhaustive odd-prime certification -/

private inductive UTree
  | leaf8 (mn mx p0 p1 p2 p3 p4 p5 p6 p7 : Nat)
  | leafL (mn mx : Nat) (ps : List Nat)
  | node (mn mx : Nat) (l r : UTree)

private def UTree.minP : UTree → Nat
  | UTree.leaf8 mn _ _ _ _ _ _ _ _ _ => mn
  | UTree.leafL mn _ _ => mn
  | UTree.node mn _ _ _ => mn

private def UTree.maxP : UTree → Nat
  | UTree.leaf8 _ mx _ _ _ _ _ _ _ _ => mx
  | UTree.leafL _ mx _ => mx
  | UTree.node _ mx _ _ => mx

private def UTree.toList : UTree → List Nat
  | UTree.leaf8 _ _ p0 p1 p2 p3 p4 p5 p6 p7 => [p0, p1, p2, p3, p4, p5, p6, p7]
  | UTree.leafL _ _ ps => ps
  | UTree.node _ _ l r => l.toList ++ r.toList

private def checkGapAux : Nat → Nat → Nat → Bool
  | 0, x, b => Nat.beq x b
  | Nat.succ fuel, x, b =>
    if Nat.beq x b then true
    else if isPrimeOdd x then false
    else checkGapAux fuel (Nat.add x 2) b

private def checkGap (a b : Nat) : Bool :=
  checkGapAux (Nat.div (Nat.sub b a) 2) (Nat.add a 2) b

private def checkPrimeStep (prev p : Nat) : Bool :=
  if Nat.ble (Nat.add prev 2) p then
    if Nat.beq (Nat.mod p 2) 1 then
      if isPrimeOdd p then checkGap prev p else false
    else false
  else false

private def checkList (prev : Nat) : List Nat → Nat → Bool
  | [], endP => Nat.beq prev endP
  | p :: ps, endP =>
    if checkPrimeStep prev p then checkList p ps endP else false

private def checkUTree (prev : Nat) : UTree → Nat → Bool
  | UTree.leaf8 mn mx p0 p1 p2 p3 p4 p5 p6 p7, endP =>
    if Nat.beq mn p0 then
      if Nat.beq mx endP then
        checkList prev [p0, p1, p2, p3, p4, p5, p6, p7] endP
      else false
    else false
  | UTree.leafL mn mx ps, endP =>
    match ps with
    | [] => false
    | p0 :: _ =>
      if Nat.beq mn p0 then
        if Nat.beq mx endP then checkList prev ps endP else false
      else false
  | UTree.node mn mx l r, endP =>
    if Nat.beq mn l.minP then
      if Nat.beq mx endP then
        if checkUTree prev l l.maxP then checkUTree l.maxP r endP else false
      else false
    else false

private lemma checkGapAux_sound (fuel x b : Nat)
    (hx : x % 2 = 1) (hb : b ≤ 190860)
    (h : checkGapAux fuel x b = true) :
    ∀ m, x ≤ m → m < b → m % 2 = 1 → ¬ m.Prime := by
  induction fuel generalizing x with
  | zero =>
    unfold checkGapAux at h
    have hxb : x = b := (nat_beq_true x b).mp h
    intro m hm1 hm2; omega
  | succ fuel ih =>
    intro m hm1 hm2 hmodd
    unfold checkGapAux at h
    split at h
    · rename_i hxb
      have := (nat_beq_true x b).mp hxb; omega
    · split at h
      · exact absurd h Bool.false_ne_true
      · rename_i _ hnp
        by_cases hmx : m = x
        · subst hmx
          intro hmp
          exact hnp ((isPrimeOdd_iff m (by omega) hmodd).mpr hmp)
        · exact ih (x + 2) (by omega) (by simpa [nat_add_eq] using h) m (by omega) hm2 hmodd

private lemma checkPrimeStep_sound (prev p : Nat)
    (hprev : prev % 2 = 1) (hp_hi : p ≤ 95430)
    (h : checkPrimeStep prev p = true) :
    prev + 2 ≤ p ∧ p % 2 = 1 ∧ p.Prime ∧
      ∀ m, prev < m → m < p → m % 2 = 1 → ¬ m.Prime := by
  unfold checkPrimeStep at h
  split at h
  · rename_i hle
    split at h
    · rename_i hodd
      split at h
      · rename_i hpr
        have hle' : prev + 2 ≤ p := by simpa [nat_add_eq] using (nat_ble_true _ p).mp hle
        have hodd' : p % 2 = 1 := by simpa [nat_mod_eq] using (nat_beq_true _ 1).mp hodd
        have hpr' : p.Prime := (isPrimeOdd_iff p (by omega) hodd').mp hpr
        refine ⟨hle', hodd', hpr', ?_⟩
        intro m hm1 hm2 hmodd
        unfold checkGap at h
        exact checkGapAux_sound _ (prev + 2) p (by omega) (by omega)
          (by simpa [nat_add_eq] using h) m (by omega) hm2 hmodd
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true
  · exact absurd h Bool.false_ne_true

private lemma checkList_le (ps : List Nat) (prev endP : Nat)
    (h : checkList prev ps endP = true) :
    prev ≤ endP ∧ ∀ x ∈ ps, prev < x ∧ x ≤ endP := by
  induction ps generalizing prev with
  | nil =>
    unfold checkList at h
    have hpe : prev = endP := (nat_beq_true prev endP).mp h
    exact ⟨by omega, by simp⟩
  | cons p tl ih =>
    unfold checkList at h
    split at h
    · rename_i hstep
      have hlt : prev + 2 ≤ p := by
        unfold checkPrimeStep at hstep
        split at hstep
        · rename_i hle
          simpa [nat_add_eq] using (nat_ble_true _ p).mp hle
        · exact absurd hstep Bool.false_ne_true
      obtain ⟨hpe, htl⟩ := ih p h
      refine ⟨by omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨by omega, hpe⟩
      · obtain ⟨h1, h2⟩ := htl x hmem
        exact ⟨by omega, h2⟩
    · exact absurd h Bool.false_ne_true

private lemma checkList_sound (ps : List Nat) (prev endP : Nat)
    (hprev : prev % 2 = 1) (hend : endP ≤ 95430)
    (h : checkList prev ps endP = true) :
    prev ≤ endP ∧ endP % 2 = 1 ∧
      (∀ x ∈ ps, prev < x ∧ x ≤ endP ∧ x % 2 = 1 ∧ x.Prime) ∧
      ps.Nodup ∧
      (∀ m, prev < m → m ≤ endP → m % 2 = 1 → m.Prime → m ∈ ps) ∧
      (∀ p0 tl, ps = p0 :: tl → p0 ≤ endP ∧ ∀ x ∈ ps, p0 ≤ x) := by
  induction ps generalizing prev with
  | nil =>
    unfold checkList at h
    have hpe : prev = endP := (nat_beq_true prev endP).mp h
    subst hpe
    refine ⟨le_rfl, hprev, by simp, List.nodup_nil, ?_, by simp⟩
    intro m hm1 hm2; omega
  | cons p tl ih =>
    have ⟨_, hbounds⟩ := checkList_le (p :: tl) prev endP h
    have hp_le_end : p ≤ endP := (hbounds p List.mem_cons_self).2
    unfold checkList at h
    split at h
    · rename_i hstep
      obtain ⟨hstep_le, hp_odd, hp_pr, hgap⟩ := checkPrimeStep_sound prev p hprev (by omega) hstep
      obtain ⟨hpe, hend_odd, htl_all, htl_nd, htl_cov, _⟩ := ih p hp_odd h
      refine ⟨by omega, hend_odd, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨by omega, hpe, hp_odd, hp_pr⟩
        · obtain ⟨h1, h2, h3, h4⟩ := htl_all x hmem
          exact ⟨by omega, h2, h3, h4⟩
      · refine List.nodup_cons.mpr ⟨?_, htl_nd⟩
        intro hp_in
        have := (htl_all p hp_in).1
        omega
      · intro m hm1 hm2 hmodd hmpr
        by_cases hlt : m < p
        · exact absurd hmpr (hgap m hm1 hlt hmodd)
        · by_cases heq : m = p
          · subst heq; exact List.mem_cons_self
          · exact List.mem_cons_of_mem p (htl_cov m (by omega) hm2 hmodd hmpr)
      · intro p0 tl' heq
        injection heq with hp0 htl'
        subst hp0; subst htl'
        refine ⟨hpe, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact le_rfl
        · exact le_of_lt (htl_all x hmem).1
    · exact absurd h Bool.false_ne_true

private def TreeBounded : UTree → Prop
  | UTree.leaf8 mn mx p0 p1 p2 p3 p4 p5 p6 p7 =>
    ∀ x ∈ [p0, p1, p2, p3, p4, p5, p6, p7], mn ≤ x ∧ x ≤ mx
  | UTree.leafL mn mx ps => ∀ x ∈ ps, mn ≤ x ∧ x ≤ mx
  | UTree.node mn mx l r =>
    (∀ x ∈ l.toList ++ r.toList, mn ≤ x ∧ x ≤ mx) ∧ TreeBounded l ∧ TreeBounded r

private lemma checkUTree_le (t : UTree) (prev endP : Nat)
    (h : checkUTree prev t endP = true) :
    prev ≤ endP ∧ t.maxP = endP := by
  induction t generalizing prev endP with
  | leaf8 mn mx p0 p1 p2 p3 p4 p5 p6 p7 =>
    unfold checkUTree at h
    split at h
    · split at h
      · rename_i _ hmx
        exact ⟨(checkList_le _ prev endP h).1, (nat_beq_true mx endP).mp hmx⟩
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true
  | leafL mn mx ps =>
    unfold checkUTree at h
    cases ps with
    | nil => exact absurd h Bool.false_ne_true
    | cons p0 tl =>
      dsimp only at h
      split at h
      · split at h
        · rename_i _ hmx
          exact ⟨(checkList_le _ prev endP h).1, (nat_beq_true mx endP).mp hmx⟩
        · exact absurd h Bool.false_ne_true
      · exact absurd h Bool.false_ne_true
  | node mn mx l r ihl ihr =>
    unfold checkUTree at h
    split at h
    · split at h
      · rename_i _ hmx
        split at h
        · rename_i hl
          have h1 := (ihl prev l.maxP hl).1
          have h2 := (ihr l.maxP endP h).1
          exact ⟨le_trans h1 h2, (nat_beq_true mx endP).mp hmx⟩
        · exact absurd h Bool.false_ne_true
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true

private lemma checkUTree_sound (t : UTree) (prev endP : Nat)
    (hprev : prev % 2 = 1) (hend : endP ≤ 95430)
    (h : checkUTree prev t endP = true) :
    prev < t.minP ∧ t.minP ≤ t.maxP ∧ t.maxP = endP ∧ endP % 2 = 1 ∧
      (∀ x ∈ t.toList, prev < x ∧ t.minP ≤ x ∧ x ≤ endP ∧ x % 2 = 1 ∧ x.Prime) ∧
      t.toList.Nodup ∧
      (∀ m, prev < m → m ≤ endP → m % 2 = 1 → m.Prime → m ∈ t.toList) ∧
      TreeBounded t := by
  induction t generalizing prev endP with
  | leaf8 mn mx p0 p1 p2 p3 p4 p5 p6 p7 =>
    unfold checkUTree at h
    split at h
    · rename_i hmn
      split at h
      · rename_i hmx
        have hmn' : mn = p0 := (nat_beq_true mn p0).mp hmn
        have hmx' : mx = endP := (nat_beq_true mx endP).mp hmx
        obtain ⟨_, hend_odd, hall, hnd, hcov, hfirst⟩ := checkList_sound _ prev endP hprev hend h
        obtain ⟨hp0_le, hp0_min⟩ := hfirst p0 _ rfl
        have hp0_gt : prev < p0 := (hall p0 List.mem_cons_self).1
        refine ⟨by simp [UTree.minP, hmn']; exact hp0_gt,
          by simp [UTree.minP, UTree.maxP, hmn', hmx']; exact hp0_le,
          by simp [UTree.maxP, hmx'], hend_odd, ?_, hnd, hcov, ?_⟩
        · intro x hx
          obtain ⟨h1, h2, h3, h4⟩ := hall x hx
          exact ⟨h1, by simp [UTree.minP, hmn']; exact hp0_min x hx, h2, h3, h4⟩
        · intro x hx
          exact ⟨by rw [hmn']; exact hp0_min x hx, by rw [hmx']; exact (hall x hx).2.1⟩
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true
  | leafL mn mx ps =>
    unfold checkUTree at h
    cases ps with
    | nil => exact absurd h Bool.false_ne_true
    | cons p0 tl =>
      dsimp only at h
      split at h
      · rename_i hmn
        split at h
        · rename_i hmx
          have hmn' : mn = p0 := (nat_beq_true mn p0).mp hmn
          have hmx' : mx = endP := (nat_beq_true mx endP).mp hmx
          obtain ⟨_, hend_odd, hall, hnd, hcov, hfirst⟩ := checkList_sound _ prev endP hprev hend h
          obtain ⟨hp0_le, hp0_min⟩ := hfirst p0 tl rfl
          have hp0_gt : prev < p0 := (hall p0 List.mem_cons_self).1
          refine ⟨by simp [UTree.minP, hmn']; exact hp0_gt,
            by simp [UTree.minP, UTree.maxP, hmn', hmx']; exact hp0_le,
            by simp [UTree.maxP, hmx'], hend_odd, ?_, hnd, hcov, ?_⟩
          · intro x hx
            obtain ⟨h1, h2, h3, h4⟩ := hall x hx
            exact ⟨h1, by simp [UTree.minP, hmn']; exact hp0_min x hx, h2, h3, h4⟩
          · intro x hx
            exact ⟨by rw [hmn']; exact hp0_min x hx, by rw [hmx']; exact (hall x hx).2.1⟩
        · exact absurd h Bool.false_ne_true
      · exact absurd h Bool.false_ne_true
  | node mn mx l r ihl ihr =>
    unfold checkUTree at h
    split at h
    · rename_i hmn
      split at h
      · rename_i hmx
        split at h
        · rename_i hl
          have hmn' : mn = l.minP := (nat_beq_true mn l.minP).mp hmn
          have hmx' : mx = endP := (nat_beq_true mx endP).mp hmx
          have hlmax_le : l.maxP ≤ endP := (checkUTree_le r l.maxP endP h).1
          obtain ⟨hl_min, hl_mm, hl_max, hl_odd, hl_all, hl_nd, hl_cov, hl_bd⟩ := ihl prev l.maxP hprev (by omega) hl
          obtain ⟨hr_min, hr_mm, hr_max, hr_odd, hr_all, hr_nd, hr_cov, hr_bd⟩ := ihr l.maxP endP hl_odd hend h
          have hall : ∀ x ∈ l.toList ++ r.toList, prev < x ∧ mn ≤ x ∧ x ≤ endP ∧ x % 2 = 1 ∧ x.Prime := by
            intro x hx
            rcases List.mem_append.mp hx with hxl | hxr
            · obtain ⟨h1, h2, h3, h4, h5⟩ := hl_all x hxl
              exact ⟨h1, by rw [hmn']; exact h2, le_trans h3 hlmax_le, h4, h5⟩
            · obtain ⟨h1, h2, h3, h4, h5⟩ := hr_all x hxr
              exact ⟨by omega, by rw [hmn']; omega, h3, h4, h5⟩
          refine ⟨by dsimp only [UTree.minP]; rw [hmn']; exact hl_min,
            by dsimp only [UTree.minP, UTree.maxP]; rw [hmn', hmx']; omega,
            by dsimp only [UTree.maxP]; rw [hmx'], hr_odd, hall, ?_, ?_, ?_⟩
          · refine List.nodup_append.mpr ⟨hl_nd, hr_nd, ?_⟩
            intro a ha b hb hab
            subst hab
            have h1 := (hl_all a ha).2.2.1
            have h2 := (hr_all a hb).1
            omega
          · intro m hm1 hm2 hmodd hmpr
            by_cases hle : m ≤ l.maxP
            · exact List.mem_append_left _ (hl_cov m hm1 hle hmodd hmpr)
            · exact List.mem_append_right _ (hr_cov m (by omega) hm2 hmodd hmpr)
          · refine ⟨?_, hl_bd, hr_bd⟩
            intro x hx
            obtain ⟨_, h2, h3, _, _⟩ := hall x hx
            exact ⟨h2, by rw [hmx']; exact h3⟩
        · exact absurd h Bool.false_ne_true
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true

/-! ### Prime table definitions (`9198` odd primes `3..95429`) -/

private def uSub0 : UTree := UTree.node 3 4217 (UTree.node 3 1879 (UTree.node 3 829 (UTree.node 3 367 (UTree.node 3 137 (UTree.node 3 59 (UTree.leaf8 3 23 3 5 7 11 13 17 19 23) (UTree.leaf8 29 59 29 31 37 41 43 47 53 59)) (UTree.node 61 137 (UTree.leaf8 61 97 61 67 71 73 79 83 89 97) (UTree.leaf8 101 137 101 103 107 109 113 127 131 137))) (UTree.node 139 367 (UTree.node 139 227 (UTree.leaf8 139 179 139 149 151 157 163 167 173 179) (UTree.leaf8 181 227 181 191 193 197 199 211 223 227)) (UTree.node 229 367 (UTree.leaf8 229 269 229 233 239 241 251 257 263 269) (UTree.node 271 367 (UTree.leaf8 271 313 271 277 281 283 293 307 311 313) (UTree.leaf8 317 367 317 331 337 347 349 353 359 367))))) (UTree.node 373 829 (UTree.node 373 571 (UTree.node 373 461 (UTree.leaf8 373 419 373 379 383 389 397 401 409 419) (UTree.leaf8 421 461 421 431 433 439 443 449 457 461)) (UTree.node 463 571 (UTree.leaf8 463 509 463 467 479 487 491 499 503 509) (UTree.leaf8 521 571 521 523 541 547 557 563 569 571))) (UTree.node 577 829 (UTree.node 577 661 (UTree.leaf8 577 617 577 587 593 599 601 607 613 617) (UTree.leaf8 619 661 619 631 641 643 647 653 659 661)) (UTree.node 673 829 (UTree.leaf8 673 727 673 677 683 691 701 709 719 727) (UTree.node 733 829 (UTree.leaf8 733 773 733 739 743 751 757 761 769 773) (UTree.leaf8 787 829 787 797 809 811 821 823 827 829)))))) (UTree.node 839 1879 (UTree.node 839 1327 (UTree.node 839 1051 (UTree.node 839 947 (UTree.leaf8 839 883 839 853 857 859 863 877 881 883) (UTree.leaf8 887 947 887 907 911 919 929 937 941 947)) (UTree.node 953 1051 (UTree.leaf8 953 1009 953 967 971 977 983 991 997 1009) (UTree.leaf8 1013 1051 1013 1019 1021 1031 1033 1039 1049 1051))) (UTree.node 1061 1327 (UTree.node 1061 1171 (UTree.leaf8 1061 1103 1061 1063 1069 1087 1091 1093 1097 1103) (UTree.leaf8 1109 1171 1109 1117 1123 1129 1151 1153 1163 1171)) (UTree.node 1181 1327 (UTree.leaf8 1181 1229 1181 1187 1193 1201 1213 1217 1223 1229) (UTree.node 1231 1327 (UTree.leaf8 1231 1289 1231 1237 1249 1259 1277 1279 1283 1289) (UTree.leaf8 1291 1327 1291 1297 1301 1303 1307 1319 1321 1327))))) (UTree.node 1361 1879 (UTree.node 1361 1579 (UTree.node 1361 1471 (UTree.leaf8 1361 1427 1361 1367 1373 1381 1399 1409 1423 1427) (UTree.leaf8 1429 1471 1429 1433 1439 1447 1451 1453 1459 1471)) (UTree.node 1481 1579 (UTree.leaf8 1481 1523 1481 1483 1487 1489 1493 1499 1511 1523) (UTree.leaf8 1531 1579 1531 1543 1549 1553 1559 1567 1571 1579))) (UTree.node 1583 1879 (UTree.node 1583 1697 (UTree.leaf8 1583 1621 1583 1597 1601 1607 1609 1613 1619 1621) (UTree.leaf8 1627 1697 1627 1637 1657 1663 1667 1669 1693 1697)) (UTree.node 1699 1879 (UTree.leaf8 1699 1753 1699 1709 1721 1723 1733 1741 1747 1753) (UTree.node 1759 1879 (UTree.leaf8 1759 1823 1759 1777 1783 1787 1789 1801 1811 1823) (UTree.leaf8 1831 1879 1831 1847 1861 1867 1871 1873 1877 1879))))))) (UTree.node 1889 4217 (UTree.node 1889 3019 (UTree.node 1889 2437 (UTree.node 1889 2131 (UTree.node 1889 2011 (UTree.leaf8 1889 1951 1889 1901 1907 1913 1931 1933 1949 1951) (UTree.leaf8 1973 2011 1973 1979 1987 1993 1997 1999 2003 2011)) (UTree.node 2017 2131 (UTree.leaf8 2017 2081 2017 2027 2029 2039 2053 2063 2069 2081) (UTree.leaf8 2083 2131 2083 2087 2089 2099 2111 2113 2129 2131))) (UTree.node 2137 2437 (UTree.node 2137 2269 (UTree.leaf8 2137 2207 2137 2141 2143 2153 2161 2179 2203 2207) (UTree.leaf8 2213 2269 2213 2221 2237 2239 2243 2251 2267 2269)) (UTree.node 2273 2437 (UTree.leaf8 2273 2333 2273 2281 2287 2293 2297 2309 2311 2333) (UTree.node 2339 2437 (UTree.leaf8 2339 2381 2339 2341 2347 2351 2357 2371 2377 2381) (UTree.leaf8 2383 2437 2383 2389 2393 2399 2411 2417 2423 2437))))) (UTree.node 2441 3019 (UTree.node 2441 2699 (UTree.node 2441 2591 (UTree.leaf8 2441 2521 2441 2447 2459 2467 2473 2477 2503 2521) (UTree.leaf8 2531 2591 2531 2539 2543 2549 2551 2557 2579 2591)) (UTree.node 2593 2699 (UTree.leaf8 2593 2659 2593 2609 2617 2621 2633 2647 2657 2659) (UTree.leaf8 2663 2699 2663 2671 2677 2683 2687 2689 2693 2699))) (UTree.node 2707 3019 (UTree.node 2707 2803 (UTree.leaf8 2707 2749 2707 2711 2713 2719 2729 2731 2741 2749) (UTree.leaf8 2753 2803 2753 2767 2777 2789 2791 2797 2801 2803)) (UTree.node 2819 3019 (UTree.leaf8 2819 2879 2819 2833 2837 2843 2851 2857 2861 2879) (UTree.node 2887 3019 (UTree.leaf8 2887 2953 2887 2897 2903 2909 2917 2927 2939 2953) (UTree.leaf8 2957 3019 2957 2963 2969 2971 2999 3001 3011 3019)))))) (UTree.node 3023 4217 (UTree.node 3023 3613 (UTree.node 3023 3307 (UTree.node 3023 3169 (UTree.leaf8 3023 3083 3023 3037 3041 3049 3061 3067 3079 3083) (UTree.leaf8 3089 3169 3089 3109 3119 3121 3137 3163 3167 3169)) (UTree.node 3181 3307 (UTree.leaf8 3181 3229 3181 3187 3191 3203 3209 3217 3221 3229) (UTree.leaf8 3251 3307 3251 3253 3257 3259 3271 3299 3301 3307))) (UTree.node 3313 3613 (UTree.node 3313 3433 (UTree.leaf8 3313 3359 3313 3319 3323 3329 3331 3343 3347 3359) (UTree.leaf8 3361 3433 3361 3371 3373 3389 3391 3407 3413 3433)) (UTree.node 3449 3613 (UTree.leaf8 3449 3499 3449 3457 3461 3463 3467 3469 3491 3499) (UTree.node 3511 3613 (UTree.leaf8 3511 3547 3511 3517 3527 3529 3533 3539 3541 3547) (UTree.leaf8 3557 3613 3557 3559 3571 3581 3583 3593 3607 3613))))) (UTree.node 3617 4217 (UTree.node 3617 3877 (UTree.node 3617 3733 (UTree.leaf8 3617 3673 3617 3623 3631 3637 3643 3659 3671 3673) (UTree.leaf8 3677 3733 3677 3691 3697 3701 3709 3719 3727 3733)) (UTree.node 3739 3877 (UTree.leaf8 3739 3803 3739 3761 3767 3769 3779 3793 3797 3803) (UTree.leaf8 3821 3877 3821 3823 3833 3847 3851 3853 3863 3877))) (UTree.node 3881 4217 (UTree.node 3881 4007 (UTree.leaf8 3881 3929 3881 3889 3907 3911 3917 3919 3923 3929) (UTree.leaf8 3931 4007 3931 3943 3947 3967 3989 4001 4003 4007)) (UTree.node 4013 4217 (UTree.leaf8 4013 4073 4013 4019 4021 4027 4049 4051 4057 4073) (UTree.node 4079 4217 (UTree.leaf8 4079 4133 4079 4091 4093 4099 4111 4127 4129 4133) (UTree.leaf8 4139 4217 4139 4153 4157 4159 4177 4201 4211 4217)))))))
private def uSub1 : UTree := UTree.node 4219 9319 (UTree.node 4219 6703 (UTree.node 4219 5449 (UTree.node 4219 4817 (UTree.node 4219 4483 (UTree.node 4219 4339 (UTree.leaf8 4219 4261 4219 4229 4231 4241 4243 4253 4259 4261) (UTree.leaf8 4271 4339 4271 4273 4283 4289 4297 4327 4337 4339)) (UTree.node 4349 4483 (UTree.leaf8 4349 4421 4349 4357 4363 4373 4391 4397 4409 4421) (UTree.leaf8 4423 4483 4423 4441 4447 4451 4457 4463 4481 4483))) (UTree.node 4493 4817 (UTree.node 4493 4637 (UTree.leaf8 4493 4549 4493 4507 4513 4517 4519 4523 4547 4549) (UTree.leaf8 4561 4637 4561 4567 4583 4591 4597 4603 4621 4637)) (UTree.node 4639 4817 (UTree.leaf8 4639 4679 4639 4643 4649 4651 4657 4663 4673 4679) (UTree.node 4691 4817 (UTree.leaf8 4691 4759 4691 4703 4721 4723 4729 4733 4751 4759) (UTree.leaf8 4783 4817 4783 4787 4789 4793 4799 4801 4813 4817))))) (UTree.node 4831 5449 (UTree.node 4831 5099 (UTree.node 4831 4969 (UTree.leaf8 4831 4919 4831 4861 4871 4877 4889 4903 4909 4919) (UTree.leaf8 4931 4969 4931 4933 4937 4943 4951 4957 4967 4969)) (UTree.node 4973 5099 (UTree.leaf8 4973 5021 4973 4987 4993 4999 5003 5009 5011 5021) (UTree.leaf8 5023 5099 5023 5039 5051 5059 5077 5081 5087 5099))) (UTree.node 5101 5449 (UTree.node 5101 5237 (UTree.leaf8 5101 5171 5101 5107 5113 5119 5147 5153 5167 5171) (UTree.leaf8 5179 5237 5179 5189 5197 5209 5227 5231 5233 5237)) (UTree.node 5261 5449 (UTree.leaf8 5261 5323 5261 5273 5279 5281 5297 5303 5309 5323) (UTree.node 5333 5449 (UTree.leaf8 5333 5407 5333 5347 5351 5381 5387 5393 5399 5407) (UTree.leaf8 5413 5449 5413 5417 5419 5431 5437 5441 5443 5449)))))) (UTree.node 5471 6703 (UTree.node 5471 6079 (UTree.node 5471 5717 (UTree.node 5471 5581 (UTree.leaf8 5471 5519 5471 5477 5479 5483 5501 5503 5507 5519) (UTree.leaf8 5521 5581 5521 5527 5531 5557 5563 5569 5573 5581)) (UTree.node 5591 5717 (UTree.leaf8 5591 5657 5591 5623 5639 5641 5647 5651 5653 5657) (UTree.leaf8 5659 5717 5659 5669 5683 5689 5693 5701 5711 5717))) (UTree.node 5737 6079 (UTree.node 5737 5851 (UTree.leaf8 5737 5801 5737 5741 5743 5749 5779 5783 5791 5801) (UTree.leaf8 5807 5851 5807 5813 5821 5827 5839 5843 5849 5851)) (UTree.node 5857 6079 (UTree.leaf8 5857 5903 5857 5861 5867 5869 5879 5881 5897 5903) (UTree.node 5923 6079 (UTree.leaf8 5923 6011 5923 5927 5939 5953 5981 5987 6007 6011) (UTree.leaf8 6029 6079 6029 6037 6043 6047 6053 6067 6073 6079))))) (UTree.node 6089 6703 (UTree.node 6089 6337 (UTree.node 6089 6217 (UTree.leaf8 6089 6143 6089 6091 6101 6113 6121 6131 6133 6143) (UTree.leaf8 6151 6217 6151 6163 6173 6197 6199 6203 6211 6217)) (UTree.node 6221 6337 (UTree.leaf8 6221 6277 6221 6229 6247 6257 6263 6269 6271 6277) (UTree.leaf8 6287 6337 6287 6299 6301 6311 6317 6323 6329 6337))) (UTree.node 6343 6703 (UTree.node 6343 6481 (UTree.leaf8 6343 6389 6343 6353 6359 6361 6367 6373 6379 6389) (UTree.leaf8 6397 6481 6397 6421 6427 6449 6451 6469 6473 6481)) (UTree.node 6491 6703 (UTree.leaf8 6491 6569 6491 6521 6529 6547 6551 6553 6563 6569) (UTree.node 6571 6703 (UTree.leaf8 6571 6653 6571 6577 6581 6599 6607 6619 6637 6653) (UTree.leaf8 6659 6703 6659 6661 6673 6679 6689 6691 6701 6703))))))) (UTree.node 6709 9319 (UTree.node 6709 8011 (UTree.node 6709 7351 (UTree.node 6709 6977 (UTree.node 6709 6841 (UTree.leaf8 6709 6781 6709 6719 6733 6737 6761 6763 6779 6781) (UTree.leaf8 6791 6841 6791 6793 6803 6823 6827 6829 6833 6841)) (UTree.node 6857 6977 (UTree.leaf8 6857 6911 6857 6863 6869 6871 6883 6899 6907 6911) (UTree.leaf8 6917 6977 6917 6947 6949 6959 6961 6967 6971 6977))) (UTree.node 6983 7351 (UTree.node 6983 7127 (UTree.leaf8 6983 7039 6983 6991 6997 7001 7013 7019 7027 7039) (UTree.leaf8 7043 7127 7043 7057 7069 7079 7103 7109 7121 7127)) (UTree.node 7129 7351 (UTree.leaf8 7129 7211 7129 7151 7159 7177 7187 7193 7207 7211) (UTree.node 7213 7351 (UTree.leaf8 7213 7283 7213 7219 7229 7237 7243 7247 7253 7283) (UTree.leaf8 7297 7351 7297 7307 7309 7321 7331 7333 7349 7351))))) (UTree.node 7369 8011 (UTree.node 7369 7639 (UTree.node 7369 7523 (UTree.leaf8 7369 7459 7369 7393 7411 7417 7433 7451 7457 7459) (UTree.leaf8 7477 7523 7477 7481 7487 7489 7499 7507 7517 7523)) (UTree.node 7529 7639 (UTree.leaf8 7529 7573 7529 7537 7541 7547 7549 7559 7561 7573) (UTree.leaf8 7577 7639 7577 7583 7589 7591 7603 7607 7621 7639))) (UTree.node 7643 8011 (UTree.node 7643 7759 (UTree.leaf8 7643 7699 7643 7649 7669 7673 7681 7687 7691 7699) (UTree.leaf8 7703 7759 7703 7717 7723 7727 7741 7753 7757 7759)) (UTree.node 7789 8011 (UTree.leaf8 7789 7867 7789 7793 7817 7823 7829 7841 7853 7867) (UTree.node 7873 8011 (UTree.leaf8 7873 7927 7873 7877 7879 7883 7901 7907 7919 7927) (UTree.leaf8 7933 8011 7933 7937 7949 7951 7963 7993 8009 8011)))))) (UTree.node 8017 9319 (UTree.node 8017 8681 (UTree.node 8017 8293 (UTree.node 8017 8167 (UTree.leaf8 8017 8089 8017 8039 8053 8059 8069 8081 8087 8089) (UTree.leaf8 8093 8167 8093 8101 8111 8117 8123 8147 8161 8167)) (UTree.node 8171 8293 (UTree.leaf8 8171 8233 8171 8179 8191 8209 8219 8221 8231 8233) (UTree.leaf8 8237 8293 8237 8243 8263 8269 8273 8287 8291 8293))) (UTree.node 8297 8681 (UTree.node 8297 8447 (UTree.leaf8 8297 8377 8297 8311 8317 8329 8353 8363 8369 8377) (UTree.leaf8 8387 8447 8387 8389 8419 8423 8429 8431 8443 8447)) (UTree.node 8461 8681 (UTree.leaf8 8461 8539 8461 8467 8501 8513 8521 8527 8537 8539) (UTree.node 8543 8681 (UTree.leaf8 8543 8623 8543 8563 8573 8581 8597 8599 8609 8623) (UTree.leaf8 8627 8681 8627 8629 8641 8647 8663 8669 8677 8681))))) (UTree.node 8689 9319 (UTree.node 8689 8951 (UTree.node 8689 8807 (UTree.leaf8 8689 8737 8689 8693 8699 8707 8713 8719 8731 8737) (UTree.leaf8 8741 8807 8741 8747 8753 8761 8779 8783 8803 8807)) (UTree.node 8819 8951 (UTree.leaf8 8819 8863 8819 8821 8831 8837 8839 8849 8861 8863) (UTree.leaf8 8867 8951 8867 8887 8893 8923 8929 8933 8941 8951))) (UTree.node 8963 9319 (UTree.node 8963 9103 (UTree.leaf8 8963 9013 8963 8969 8971 8999 9001 9007 9011 9013) (UTree.leaf8 9029 9103 9029 9041 9043 9049 9059 9067 9091 9103)) (UTree.node 9109 9319 (UTree.leaf8 9109 9173 9109 9127 9133 9137 9151 9157 9161 9173) (UTree.node 9181 9319 (UTree.leaf8 9181 9239 9181 9187 9199 9203 9209 9221 9227 9239) (UTree.leaf8 9241 9319 9241 9257 9277 9281 9283 9293 9311 9319)))))))
private def uSub2 : UTree := UTree.node 9323 14759 (UTree.node 9323 12037 (UTree.node 9323 10631 (UTree.node 9323 9931 (UTree.node 9323 9601 (UTree.node 9323 9437 (UTree.leaf8 9323 9391 9323 9337 9341 9343 9349 9371 9377 9391) (UTree.leaf8 9397 9437 9397 9403 9413 9419 9421 9431 9433 9437)) (UTree.node 9439 9601 (UTree.leaf8 9439 9497 9439 9461 9463 9467 9473 9479 9491 9497) (UTree.leaf8 9511 9601 9511 9521 9533 9539 9547 9551 9587 9601))) (UTree.node 9613 9931 (UTree.node 9613 9739 (UTree.leaf8 9613 9661 9613 9619 9623 9629 9631 9643 9649 9661) (UTree.leaf8 9677 9739 9677 9679 9689 9697 9719 9721 9733 9739)) (UTree.node 9743 9931 (UTree.leaf8 9743 9803 9743 9749 9767 9769 9781 9787 9791 9803) (UTree.node 9811 9931 (UTree.leaf8 9811 9859 9811 9817 9829 9833 9839 9851 9857 9859) (UTree.leaf8 9871 9931 9871 9883 9887 9901 9907 9923 9929 9931))))) (UTree.node 9941 10631 (UTree.node 9941 10253 (UTree.node 9941 10103 (UTree.leaf8 9941 10039 9941 9949 9967 9973 10007 10009 10037 10039) (UTree.leaf8 10061 10103 10061 10067 10069 10079 10091 10093 10099 10103)) (UTree.node 10111 10253 (UTree.leaf8 10111 10169 10111 10133 10139 10141 10151 10159 10163 10169) (UTree.leaf8 10177 10253 10177 10181 10193 10211 10223 10243 10247 10253))) (UTree.node 10259 10631 (UTree.node 10259 10391 (UTree.leaf8 10259 10313 10259 10267 10271 10273 10289 10301 10303 10313) (UTree.leaf8 10321 10391 10321 10331 10333 10337 10343 10357 10369 10391)) (UTree.node 10399 10631 (UTree.leaf8 10399 10463 10399 10427 10429 10433 10453 10457 10459 10463) (UTree.node 10477 10631 (UTree.leaf8 10477 10559 10477 10487 10499 10501 10513 10529 10531 10559) (UTree.leaf8 10567 10631 10567 10589 10597 10601 10607 10613 10627 10631)))))) (UTree.node 10639 12037 (UTree.node 10639 11321 (UTree.node 10639 10939 (UTree.node 10639 10781 (UTree.leaf8 10639 10709 10639 10651 10657 10663 10667 10687 10691 10709) (UTree.leaf8 10711 10781 10711 10723 10729 10733 10739 10753 10771 10781)) (UTree.node 10789 10939 (UTree.leaf8 10789 10861 10789 10799 10831 10837 10847 10853 10859 10861) (UTree.leaf8 10867 10939 10867 10883 10889 10891 10903 10909 10937 10939))) (UTree.node 10949 11321 (UTree.node 10949 11093 (UTree.leaf8 10949 11027 10949 10957 10973 10979 10987 10993 11003 11027) (UTree.leaf8 11047 11093 11047 11057 11059 11069 11071 11083 11087 11093)) (UTree.node 11113 11321 (UTree.leaf8 11113 11171 11113 11117 11119 11131 11149 11159 11161 11171) (UTree.node 11173 11321 (UTree.leaf8 11173 11257 11173 11177 11197 11213 11239 11243 11251 11257) (UTree.leaf8 11261 11321 11261 11273 11279 11287 11299 11311 11317 11321))))) (UTree.node 11329 12037 (UTree.node 11329 11677 (UTree.node 11329 11489 (UTree.leaf8 11329 11411 11329 11351 11353 11369 11383 11393 11399 11411) (UTree.leaf8 11423 11489 11423 11437 11443 11447 11467 11471 11483 11489)) (UTree.node 11491 11677 (UTree.leaf8 11491 11579 11491 11497 11503 11519 11527 11549 11551 11579) (UTree.leaf8 11587 11677 11587 11593 11597 11617 11621 11633 11657 11677))) (UTree.node 11681 12037 (UTree.node 11681 11821 (UTree.leaf8 11681 11743 11681 11689 11699 11701 11717 11719 11731 11743) (UTree.leaf8 11777 11821 11777 11779 11783 11789 11801 11807 11813 11821)) (UTree.node 11827 12037 (UTree.leaf8 11827 11897 11827 11831 11833 11839 11863 11867 11887 11897) (UTree.node 11903 12037 (UTree.leaf8 11903 11953 11903 11909 11923 11927 11933 11939 11941 11953) (UTree.leaf8 11959 12037 11959 11969 11971 11981 11987 12007 12011 12037))))))) (UTree.node 12041 14759 (UTree.node 12041 13339 (UTree.node 12041 12659 (UTree.node 12041 12329 (UTree.node 12041 12163 (UTree.leaf8 12041 12107 12041 12043 12049 12071 12073 12097 12101 12107) (UTree.leaf8 12109 12163 12109 12113 12119 12143 12149 12157 12161 12163)) (UTree.node 12197 12329 (UTree.leaf8 12197 12253 12197 12203 12211 12227 12239 12241 12251 12253) (UTree.leaf8 12263 12329 12263 12269 12277 12281 12289 12301 12323 12329))) (UTree.node 12343 12659 (UTree.node 12343 12479 (UTree.leaf8 12343 12409 12343 12347 12373 12377 12379 12391 12401 12409) (UTree.leaf8 12413 12479 12413 12421 12433 12437 12451 12457 12473 12479)) (UTree.node 12487 12659 (UTree.leaf8 12487 12539 12487 12491 12497 12503 12511 12517 12527 12539) (UTree.node 12541 12659 (UTree.leaf8 12541 12601 12541 12547 12553 12569 12577 12583 12589 12601) (UTree.leaf8 12611 12659 12611 12613 12619 12637 12641 12647 12653 12659))))) (UTree.node 12671 13339 (UTree.node 12671 12973 (UTree.node 12671 12823 (UTree.leaf8 12671 12743 12671 12689 12697 12703 12713 12721 12739 12743) (UTree.leaf8 12757 12823 12757 12763 12781 12791 12799 12809 12821 12823)) (UTree.node 12829 12973 (UTree.leaf8 12829 12911 12829 12841 12853 12889 12893 12899 12907 12911) (UTree.leaf8 12917 12973 12917 12919 12923 12941 12953 12959 12967 12973))) (UTree.node 12979 13339 (UTree.node 12979 13121 (UTree.leaf8 12979 13037 12979 12983 13001 13003 13007 13009 13033 13037) (UTree.leaf8 13043 13121 13043 13049 13063 13093 13099 13103 13109 13121)) (UTree.node 13127 13339 (UTree.leaf8 13127 13183 13127 13147 13151 13159 13163 13171 13177 13183) (UTree.node 13187 13339 (UTree.leaf8 13187 13267 13187 13217 13219 13229 13241 13249 13259 13267) (UTree.leaf8 13291 13339 13291 13297 13309 13313 13327 13331 13337 13339)))))) (UTree.node 13367 14759 (UTree.node 13367 14051 (UTree.node 13367 13687 (UTree.node 13367 13513 (UTree.leaf8 13367 13441 13367 13381 13397 13399 13411 13417 13421 13441) (UTree.leaf8 13451 13513 13451 13457 13463 13469 13477 13487 13499 13513)) (UTree.node 13523 13687 (UTree.leaf8 13523 13613 13523 13537 13553 13567 13577 13591 13597 13613) (UTree.leaf8 13619 13687 13619 13627 13633 13649 13669 13679 13681 13687))) (UTree.node 13691 14051 (UTree.node 13691 13807 (UTree.leaf8 13691 13729 13691 13693 13697 13709 13711 13721 13723 13729) (UTree.leaf8 13751 13807 13751 13757 13759 13763 13781 13789 13799 13807)) (UTree.node 13829 14051 (UTree.leaf8 13829 13883 13829 13831 13841 13859 13873 13877 13879 13883) (UTree.node 13901 14051 (UTree.leaf8 13901 13963 13901 13903 13907 13913 13921 13931 13933 13963) (UTree.leaf8 13967 14051 13967 13997 13999 14009 14011 14029 14033 14051))))) (UTree.node 14057 14759 (UTree.node 14057 14411 (UTree.node 14057 14243 (UTree.leaf8 14057 14149 14057 14071 14081 14083 14087 14107 14143 14149) (UTree.leaf8 14153 14243 14153 14159 14173 14177 14197 14207 14221 14243)) (UTree.node 14249 14411 (UTree.leaf8 14249 14327 14249 14251 14281 14293 14303 14321 14323 14327) (UTree.leaf8 14341 14411 14341 14347 14369 14387 14389 14401 14407 14411))) (UTree.node 14419 14759 (UTree.node 14419 14551 (UTree.leaf8 14419 14479 14419 14423 14431 14437 14447 14449 14461 14479) (UTree.leaf8 14489 14551 14489 14503 14519 14533 14537 14543 14549 14551)) (UTree.node 14557 14759 (UTree.leaf8 14557 14629 14557 14561 14563 14591 14593 14621 14627 14629) (UTree.node 14633 14759 (UTree.leaf8 14633 14713 14633 14639 14653 14657 14669 14683 14699 14713) (UTree.leaf8 14717 14759 14717 14723 14731 14737 14741 14747 14753 14759)))))))
private def uSub3 : UTree := UTree.node 14767 20399 (UTree.node 14767 17539 (UTree.node 14767 16091 (UTree.node 14767 15413 (UTree.node 14767 15077 (UTree.node 14767 14891 (UTree.leaf8 14767 14827 14767 14771 14779 14783 14797 14813 14821 14827) (UTree.leaf8 14831 14891 14831 14843 14851 14867 14869 14879 14887 14891)) (UTree.node 14897 15077 (UTree.leaf8 14897 14969 14897 14923 14929 14939 14947 14951 14957 14969) (UTree.leaf8 14983 15077 14983 15013 15017 15031 15053 15061 15073 15077))) (UTree.node 15083 15413 (UTree.node 15083 15227 (UTree.leaf8 15083 15139 15083 15091 15101 15107 15121 15131 15137 15139) (UTree.leaf8 15149 15227 15149 15161 15173 15187 15193 15199 15217 15227)) (UTree.node 15233 15413 (UTree.leaf8 15233 15287 15233 15241 15259 15263 15269 15271 15277 15287) (UTree.node 15289 15413 (UTree.leaf8 15289 15349 15289 15299 15307 15313 15319 15329 15331 15349) (UTree.leaf8 15359 15413 15359 15361 15373 15377 15383 15391 15401 15413))))) (UTree.node 15427 16091 (UTree.node 15427 15731 (UTree.node 15427 15581 (UTree.leaf8 15427 15493 15427 15439 15443 15451 15461 15467 15473 15493) (UTree.leaf8 15497 15581 15497 15511 15527 15541 15551 15559 15569 15581)) (UTree.node 15583 15731 (UTree.leaf8 15583 15647 15583 15601 15607 15619 15629 15641 15643 15647) (UTree.leaf8 15649 15731 15649 15661 15667 15671 15679 15683 15727 15731))) (UTree.node 15733 16091 (UTree.node 15733 15877 (UTree.leaf8 15733 15787 15733 15737 15739 15749 15761 15767 15773 15787) (UTree.leaf8 15791 15877 15791 15797 15803 15809 15817 15823 15859 15877)) (UTree.node 15881 16091 (UTree.leaf8 15881 15923 15881 15887 15889 15901 15907 15913 15919 15923) (UTree.node 15937 16091 (UTree.leaf8 15937 16033 15937 15959 15971 15973 15991 16001 16007 16033) (UTree.leaf8 16057 16091 16057 16061 16063 16067 16069 16073 16087 16091)))))) (UTree.node 16097 17539 (UTree.node 16097 16871 (UTree.node 16097 16433 (UTree.node 16097 16253 (UTree.leaf8 16097 16187 16097 16103 16111 16127 16139 16141 16183 16187) (UTree.leaf8 16189 16253 16189 16193 16217 16223 16229 16231 16249 16253)) (UTree.node 16267 16433 (UTree.leaf8 16267 16361 16267 16273 16301 16319 16333 16339 16349 16361) (UTree.leaf8 16363 16433 16363 16369 16381 16411 16417 16421 16427 16433))) (UTree.node 16447 16871 (UTree.node 16447 16607 (UTree.leaf8 16447 16519 16447 16451 16453 16477 16481 16487 16493 16519) (UTree.leaf8 16529 16607 16529 16547 16553 16561 16567 16573 16603 16607)) (UTree.node 16619 16871 (UTree.leaf8 16619 16673 16619 16631 16633 16649 16651 16657 16661 16673) (UTree.node 16691 16871 (UTree.leaf8 16691 16759 16691 16693 16699 16703 16729 16741 16747 16759) (UTree.leaf8 16763 16871 16763 16787 16811 16823 16829 16831 16843 16871))))) (UTree.node 16879 17539 (UTree.node 16879 17167 (UTree.node 16879 17011 (UTree.leaf8 16879 16931 16879 16883 16889 16901 16903 16921 16927 16931) (UTree.leaf8 16937 17011 16937 16943 16963 16979 16981 16987 16993 17011)) (UTree.node 17021 17167 (UTree.leaf8 17021 17077 17021 17027 17029 17033 17041 17047 17053 17077) (UTree.leaf8 17093 17167 17093 17099 17107 17117 17123 17137 17159 17167))) (UTree.node 17183 17539 (UTree.node 17183 17333 (UTree.leaf8 17183 17239 17183 17189 17191 17203 17207 17209 17231 17239) (UTree.leaf8 17257 17333 17257 17291 17293 17299 17317 17321 17327 17333)) (UTree.node 17341 17539 (UTree.leaf8 17341 17393 17341 17351 17359 17377 17383 17387 17389 17393) (UTree.node 17401 17539 (UTree.leaf8 17401 17471 17401 17417 17419 17431 17443 17449 17467 17471) (UTree.leaf8 17477 17539 17477 17483 17489 17491 17497 17509 17519 17539))))))) (UTree.node 17551 20399 (UTree.node 17551 19013 (UTree.node 17551 18229 (UTree.node 17551 17881 (UTree.node 17551 17707 (UTree.leaf8 17551 17609 17551 17569 17573 17579 17581 17597 17599 17609) (UTree.leaf8 17623 17707 17623 17627 17657 17659 17669 17681 17683 17707)) (UTree.node 17713 17881 (UTree.leaf8 17713 17789 17713 17729 17737 17747 17749 17761 17783 17789) (UTree.leaf8 17791 17881 17791 17807 17827 17837 17839 17851 17863 17881))) (UTree.node 17891 18229 (UTree.node 17891 18013 (UTree.leaf8 17891 17939 17891 17903 17909 17911 17921 17923 17929 17939) (UTree.leaf8 17957 18013 17957 17959 17971 17977 17981 17987 17989 18013)) (UTree.node 18041 18229 (UTree.leaf8 18041 18089 18041 18043 18047 18049 18059 18061 18077 18089) (UTree.node 18097 18229 (UTree.leaf8 18097 18149 18097 18119 18121 18127 18131 18133 18143 18149) (UTree.leaf8 18169 18229 18169 18181 18191 18199 18211 18217 18223 18229))))) (UTree.node 18233 19013 (UTree.node 18233 18521 (UTree.node 18233 18371 (UTree.leaf8 18233 18301 18233 18251 18253 18257 18269 18287 18289 18301) (UTree.leaf8 18307 18371 18307 18311 18313 18329 18341 18353 18367 18371)) (UTree.node 18379 18521 (UTree.leaf8 18379 18443 18379 18397 18401 18413 18427 18433 18439 18443) (UTree.leaf8 18451 18521 18451 18457 18461 18481 18493 18503 18517 18521))) (UTree.node 18523 19013 (UTree.node 18523 18719 (UTree.leaf8 18523 18617 18523 18539 18541 18553 18583 18587 18593 18617) (UTree.leaf8 18637 18719 18637 18661 18671 18679 18691 18701 18713 18719)) (UTree.node 18731 19013 (UTree.leaf8 18731 18797 18731 18743 18749 18757 18773 18787 18793 18797) (UTree.node 18803 19013 (UTree.leaf8 18803 18917 18803 18839 18859 18869 18899 18911 18913 18917) (UTree.leaf8 18919 19013 18919 18947 18959 18973 18979 19001 19009 19013)))))) (UTree.node 19031 20399 (UTree.node 19031 19727 (UTree.node 19031 19379 (UTree.node 19031 19207 (UTree.leaf8 19031 19087 19031 19037 19051 19069 19073 19079 19081 19087) (UTree.leaf8 19121 19207 19121 19139 19141 19157 19163 19181 19183 19207)) (UTree.node 19211 19379 (UTree.leaf8 19211 19267 19211 19213 19219 19231 19237 19249 19259 19267) (UTree.leaf8 19273 19379 19273 19289 19301 19309 19319 19333 19373 19379))) (UTree.node 19381 19727 (UTree.node 19381 19471 (UTree.leaf8 19381 19427 19381 19387 19391 19403 19417 19421 19423 19427) (UTree.leaf8 19429 19471 19429 19433 19441 19447 19457 19463 19469 19471)) (UTree.node 19477 19727 (UTree.leaf8 19477 19543 19477 19483 19489 19501 19507 19531 19541 19543) (UTree.node 19553 19727 (UTree.leaf8 19553 19609 19553 19559 19571 19577 19583 19597 19603 19609) (UTree.leaf8 19661 19727 19661 19681 19687 19697 19699 19709 19717 19727))))) (UTree.node 19739 20399 (UTree.node 19739 20023 (UTree.node 19739 19889 (UTree.leaf8 19739 19801 19739 19751 19753 19759 19763 19777 19793 19801) (UTree.leaf8 19813 19889 19813 19819 19841 19843 19853 19861 19867 19889)) (UTree.node 19891 20023 (UTree.leaf8 19891 19963 19891 19913 19919 19927 19937 19949 19961 19963) (UTree.leaf8 19973 20023 19973 19979 19991 19993 19997 20011 20021 20023))) (UTree.node 20029 20399 (UTree.node 20029 20161 (UTree.leaf8 20029 20107 20029 20047 20051 20063 20071 20089 20101 20107) (UTree.leaf8 20113 20161 20113 20117 20123 20129 20143 20147 20149 20161)) (UTree.node 20173 20399 (UTree.leaf8 20173 20249 20173 20177 20183 20201 20219 20231 20233 20249) (UTree.node 20261 20399 (UTree.leaf8 20261 20341 20261 20269 20287 20297 20323 20327 20333 20341) (UTree.leaf8 20347 20399 20347 20353 20357 20359 20369 20389 20393 20399)))))))
private def uSub4 : UTree := UTree.node 20407 26209 (UTree.node 20407 23251 (UTree.node 20407 21839 (UTree.node 20407 21149 (UTree.node 20407 20749 (UTree.node 20407 20563 (UTree.leaf8 20407 20483 20407 20411 20431 20441 20443 20477 20479 20483) (UTree.leaf8 20507 20563 20507 20509 20521 20533 20543 20549 20551 20563)) (UTree.node 20593 20749 (UTree.leaf8 20593 20681 20593 20599 20611 20627 20639 20641 20663 20681) (UTree.leaf8 20693 20749 20693 20707 20717 20719 20731 20743 20747 20749))) (UTree.node 20753 21149 (UTree.node 20753 20921 (UTree.leaf8 20753 20849 20753 20759 20771 20773 20789 20807 20809 20849) (UTree.leaf8 20857 20921 20857 20873 20879 20887 20897 20899 20903 20921)) (UTree.node 20929 21149 (UTree.leaf8 20929 21001 20929 20939 20947 20959 20963 20981 20983 21001) (UTree.node 21011 21149 (UTree.leaf8 21011 21061 21011 21013 21017 21019 21023 21031 21059 21061) (UTree.leaf8 21067 21149 21067 21089 21101 21107 21121 21139 21143 21149))))) (UTree.node 21157 21839 (UTree.node 21157 21487 (UTree.node 21157 21317 (UTree.leaf8 21157 21211 21157 21163 21169 21179 21187 21191 21193 21211) (UTree.leaf8 21221 21317 21221 21227 21247 21269 21277 21283 21313 21317)) (UTree.node 21319 21487 (UTree.leaf8 21319 21391 21319 21323 21341 21347 21377 21379 21383 21391) (UTree.leaf8 21397 21487 21397 21401 21407 21419 21433 21467 21481 21487))) (UTree.node 21491 21839 (UTree.node 21491 21599 (UTree.leaf8 21491 21529 21491 21493 21499 21503 21517 21521 21523 21529) (UTree.leaf8 21557 21599 21557 21559 21563 21569 21577 21587 21589 21599)) (UTree.node 21601 21839 (UTree.leaf8 21601 21673 21601 21611 21613 21617 21647 21649 21661 21673) (UTree.node 21683 21839 (UTree.leaf8 21683 21757 21683 21701 21713 21727 21737 21739 21751 21757) (UTree.leaf8 21767 21839 21767 21773 21787 21799 21803 21817 21821 21839)))))) (UTree.node 21841 23251 (UTree.node 21841 22549 (UTree.node 21841 22129 (UTree.node 21841 22003 (UTree.leaf8 21841 21911 21841 21851 21859 21863 21871 21881 21893 21911) (UTree.leaf8 21929 22003 21929 21937 21943 21961 21977 21991 21997 22003)) (UTree.node 22013 22129 (UTree.leaf8 22013 22067 22013 22027 22031 22037 22039 22051 22063 22067) (UTree.leaf8 22073 22129 22073 22079 22091 22093 22109 22111 22123 22129))) (UTree.node 22133 22549 (UTree.node 22133 22283 (UTree.leaf8 22133 22193 22133 22147 22153 22157 22159 22171 22189 22193) (UTree.leaf8 22229 22283 22229 22247 22259 22271 22273 22277 22279 22283)) (UTree.node 22291 22549 (UTree.leaf8 22291 22381 22291 22303 22307 22343 22349 22367 22369 22381) (UTree.node 22391 22549 (UTree.leaf8 22391 22469 22391 22397 22409 22433 22441 22447 22453 22469) (UTree.leaf8 22481 22549 22481 22483 22501 22511 22531 22541 22543 22549))))) (UTree.node 22567 23251 (UTree.node 22567 22861 (UTree.node 22567 22709 (UTree.leaf8 22567 22639 22567 22571 22573 22613 22619 22621 22637 22639) (UTree.leaf8 22643 22709 22643 22651 22669 22679 22691 22697 22699 22709)) (UTree.node 22717 22861 (UTree.leaf8 22717 22777 22717 22721 22727 22739 22741 22751 22769 22777) (UTree.leaf8 22783 22861 22783 22787 22807 22811 22817 22853 22859 22861))) (UTree.node 22871 23251 (UTree.node 22871 23027 (UTree.leaf8 22871 22961 22871 22877 22901 22907 22921 22937 22943 22961) (UTree.leaf8 22963 23027 22963 22973 22993 23003 23011 23017 23021 23027)) (UTree.node 23029 23251 (UTree.leaf8 23029 23071 23029 23039 23041 23053 23057 23059 23063 23071) (UTree.node 23081 23251 (UTree.leaf8 23081 23167 23081 23087 23099 23117 23131 23143 23159 23167) (UTree.leaf8 23173 23251 23173 23189 23197 23201 23203 23209 23227 23251))))))) (UTree.node 23269 26209 (UTree.node 23269 24733 (UTree.node 23269 23971 (UTree.node 23269 23599 (UTree.node 23269 23431 (UTree.leaf8 23269 23327 23269 23279 23291 23293 23297 23311 23321 23327) (UTree.leaf8 23333 23431 23333 23339 23357 23369 23371 23399 23417 23431)) (UTree.node 23447 23599 (UTree.leaf8 23447 23539 23447 23459 23473 23497 23509 23531 23537 23539) (UTree.leaf8 23549 23599 23549 23557 23561 23563 23567 23581 23593 23599))) (UTree.node 23603 23971 (UTree.node 23603 23747 (UTree.leaf8 23603 23669 23603 23609 23623 23627 23629 23633 23663 23669) (UTree.leaf8 23671 23747 23671 23677 23687 23689 23719 23741 23743 23747)) (UTree.node 23753 23971 (UTree.leaf8 23753 23819 23753 23761 23767 23773 23789 23801 23813 23819) (UTree.node 23827 23971 (UTree.leaf8 23827 23887 23827 23831 23833 23857 23869 23873 23879 23887) (UTree.leaf8 23893 23971 23893 23899 23909 23911 23917 23929 23957 23971))))) (UTree.node 23977 24733 (UTree.node 23977 24239 (UTree.node 23977 24097 (UTree.leaf8 23977 24029 23977 23981 23993 24001 24007 24019 24023 24029) (UTree.leaf8 24043 24097 24043 24049 24061 24071 24077 24083 24091 24097)) (UTree.node 24103 24239 (UTree.leaf8 24103 24151 24103 24107 24109 24113 24121 24133 24137 24151) (UTree.leaf8 24169 24239 24169 24179 24181 24197 24203 24223 24229 24239))) (UTree.node 24247 24733 (UTree.node 24247 24439 (UTree.leaf8 24247 24371 24247 24251 24281 24317 24329 24337 24359 24371) (UTree.leaf8 24373 24439 24373 24379 24391 24407 24413 24419 24421 24439)) (UTree.node 24443 24733 (UTree.leaf8 24443 24527 24443 24469 24473 24481 24499 24509 24517 24527) (UTree.node 24533 24733 (UTree.leaf8 24533 24631 24533 24547 24551 24571 24593 24611 24623 24631) (UTree.leaf8 24659 24733 24659 24671 24677 24683 24691 24697 24709 24733)))))) (UTree.node 24749 26209 (UTree.node 24749 25469 (UTree.node 24749 25087 (UTree.node 24749 24917 (UTree.leaf8 24749 24821 24749 24763 24767 24781 24793 24799 24809 24821) (UTree.leaf8 24841 24917 24841 24847 24851 24859 24877 24889 24907 24917)) (UTree.node 24919 25087 (UTree.leaf8 24919 24979 24919 24923 24943 24953 24967 24971 24977 24979) (UTree.leaf8 24989 25087 24989 25013 25031 25033 25037 25057 25073 25087))) (UTree.node 25097 25469 (UTree.node 25097 25243 (UTree.leaf8 25097 25163 25097 25111 25117 25121 25127 25147 25153 25163) (UTree.leaf8 25169 25243 25169 25171 25183 25189 25219 25229 25237 25243)) (UTree.node 25247 25469 (UTree.leaf8 25247 25321 25247 25253 25261 25301 25303 25307 25309 25321) (UTree.node 25339 25469 (UTree.leaf8 25339 25409 25339 25343 25349 25357 25367 25373 25391 25409) (UTree.leaf8 25411 25469 25411 25423 25439 25447 25453 25457 25463 25469))))) (UTree.node 25471 26209 (UTree.node 25471 25801 (UTree.node 25471 25643 (UTree.leaf8 25471 25583 25471 25523 25537 25541 25561 25577 25579 25583) (UTree.leaf8 25589 25643 25589 25601 25603 25609 25621 25633 25639 25643)) (UTree.node 25657 25801 (UTree.leaf8 25657 25733 25657 25667 25673 25679 25693 25703 25717 25733) (UTree.leaf8 25741 25801 25741 25747 25759 25763 25771 25793 25799 25801))) (UTree.node 25819 26209 (UTree.node 25819 25969 (UTree.leaf8 25819 25903 25819 25841 25847 25849 25867 25873 25889 25903) (UTree.leaf8 25913 25969 25913 25919 25931 25933 25939 25943 25951 25969)) (UTree.node 25981 26209 (UTree.leaf8 25981 26041 25981 25997 25999 26003 26017 26021 26029 26041) (UTree.node 26053 26209 (UTree.leaf8 26053 26141 26053 26083 26099 26107 26111 26113 26119 26141) (UTree.leaf8 26153 26209 26153 26161 26171 26177 26183 26189 26203 26209)))))))
private def uSub5 : UTree := UTree.node 26227 32233 (UTree.node 26227 29153 (UTree.node 26227 27739 (UTree.node 26227 26921 (UTree.node 26227 26539 (UTree.node 26227 26371 (UTree.leaf8 26227 26293 26227 26237 26249 26251 26261 26263 26267 26293) (UTree.leaf8 26297 26371 26297 26309 26317 26321 26339 26347 26357 26371)) (UTree.node 26387 26539 (UTree.leaf8 26387 26437 26387 26393 26399 26407 26417 26423 26431 26437) (UTree.leaf8 26449 26539 26449 26459 26479 26489 26497 26501 26513 26539))) (UTree.node 26557 26921 (UTree.node 26557 26701 (UTree.leaf8 26557 26641 26557 26561 26573 26591 26597 26627 26633 26641) (UTree.leaf8 26647 26701 26647 26669 26681 26683 26687 26693 26699 26701)) (UTree.node 26711 26921 (UTree.leaf8 26711 26759 26711 26713 26717 26723 26729 26731 26737 26759) (UTree.node 26777 26921 (UTree.leaf8 26777 26849 26777 26783 26801 26813 26821 26833 26839 26849) (UTree.leaf8 26861 26921 26861 26863 26879 26881 26891 26893 26903 26921))))) (UTree.node 26927 27739 (UTree.node 26927 27271 (UTree.node 26927 27073 (UTree.leaf8 26927 26993 26927 26947 26951 26953 26959 26981 26987 26993) (UTree.leaf8 27011 27073 27011 27017 27031 27043 27059 27061 27067 27073)) (UTree.node 27077 27271 (UTree.leaf8 27077 27179 27077 27091 27103 27107 27109 27127 27143 27179) (UTree.leaf8 27191 27271 27191 27197 27211 27239 27241 27253 27259 27271))) (UTree.node 27277 27739 (UTree.node 27277 27457 (UTree.leaf8 27277 27367 27277 27281 27283 27299 27329 27337 27361 27367) (UTree.leaf8 27397 27457 27397 27407 27409 27427 27431 27437 27449 27457)) (UTree.node 27479 27739 (UTree.leaf8 27479 27541 27479 27481 27487 27509 27527 27529 27539 27541) (UTree.node 27551 27739 (UTree.leaf8 27551 27653 27551 27581 27583 27611 27617 27631 27647 27653) (UTree.leaf8 27673 27739 27673 27689 27691 27697 27701 27733 27737 27739)))))) (UTree.node 27743 29153 (UTree.node 27743 28463 (UTree.node 27743 28019 (UTree.node 27743 27847 (UTree.leaf8 27743 27791 27743 27749 27751 27763 27767 27773 27779 27791) (UTree.leaf8 27793 27847 27793 27799 27803 27809 27817 27823 27827 27847)) (UTree.node 27851 28019 (UTree.leaf8 27851 27943 27851 27883 27893 27901 27917 27919 27941 27943) (UTree.leaf8 27947 28019 27947 27953 27961 27967 27983 27997 28001 28019))) (UTree.node 28027 28463 (UTree.node 28027 28183 (UTree.leaf8 28027 28097 28027 28031 28051 28057 28069 28081 28087 28097) (UTree.leaf8 28099 28183 28099 28109 28111 28123 28151 28163 28181 28183)) (UTree.node 28201 28463 (UTree.leaf8 28201 28289 28201 28211 28219 28229 28277 28279 28283 28289) (UTree.node 28297 28463 (UTree.leaf8 28297 28393 28297 28307 28309 28319 28349 28351 28387 28393) (UTree.leaf8 28403 28463 28403 28409 28411 28429 28433 28439 28447 28463))))) (UTree.node 28477 29153 (UTree.node 28477 28723 (UTree.node 28477 28603 (UTree.leaf8 28477 28547 28477 28493 28499 28513 28517 28537 28541 28547) (UTree.leaf8 28549 28603 28549 28559 28571 28573 28579 28591 28597 28603)) (UTree.node 28607 28723 (UTree.leaf8 28607 28657 28607 28619 28621 28627 28631 28643 28649 28657) (UTree.leaf8 28661 28723 28661 28663 28669 28687 28697 28703 28711 28723))) (UTree.node 28729 29153 (UTree.node 28729 28879 (UTree.leaf8 28729 28807 28729 28751 28753 28759 28771 28789 28793 28807) (UTree.leaf8 28813 28879 28813 28817 28837 28843 28859 28867 28871 28879)) (UTree.node 28901 29153 (UTree.leaf8 28901 28979 28901 28909 28921 28927 28933 28949 28961 28979) (UTree.node 29009 29153 (UTree.leaf8 29009 29063 29009 29017 29021 29023 29027 29033 29059 29063) (UTree.leaf8 29077 29153 29077 29101 29123 29129 29131 29137 29147 29153))))))) (UTree.node 29167 32233 (UTree.node 29167 30707 (UTree.node 29167 29927 (UTree.node 29167 29453 (UTree.node 29167 29311 (UTree.leaf8 29167 29221 29167 29173 29179 29191 29201 29207 29209 29221) (UTree.leaf8 29231 29311 29231 29243 29251 29269 29287 29297 29303 29311)) (UTree.node 29327 29453 (UTree.leaf8 29327 29389 29327 29333 29339 29347 29363 29383 29387 29389) (UTree.leaf8 29399 29453 29399 29401 29411 29423 29429 29437 29443 29453))) (UTree.node 29473 29927 (UTree.node 29473 29641 (UTree.leaf8 29473 29569 29473 29483 29501 29527 29531 29537 29567 29569) (UTree.leaf8 29573 29641 29573 29581 29587 29599 29611 29629 29633 29641)) (UTree.node 29663 29927 (UTree.leaf8 29663 29753 29663 29669 29671 29683 29717 29723 29741 29753) (UTree.node 29759 29927 (UTree.leaf8 29759 29851 29759 29761 29789 29803 29819 29833 29837 29851) (UTree.leaf8 29863 29927 29863 29867 29873 29879 29881 29917 29921 29927))))) (UTree.node 29947 30707 (UTree.node 29947 30269 (UTree.node 29947 30113 (UTree.leaf8 29947 30047 29947 29959 29983 29989 30011 30013 30029 30047) (UTree.leaf8 30059 30113 30059 30071 30089 30091 30097 30103 30109 30113)) (UTree.node 30119 30269 (UTree.leaf8 30119 30187 30119 30133 30137 30139 30161 30169 30181 30187) (UTree.leaf8 30197 30269 30197 30203 30211 30223 30241 30253 30259 30269))) (UTree.node 30271 30707 (UTree.node 30271 30467 (UTree.leaf8 30271 30347 30271 30293 30307 30313 30319 30323 30341 30347) (UTree.leaf8 30367 30467 30367 30389 30391 30403 30427 30431 30449 30467)) (UTree.node 30469 30707 (UTree.leaf8 30469 30539 30469 30491 30493 30497 30509 30517 30529 30539) (UTree.node 30553 30707 (UTree.leaf8 30553 30643 30553 30557 30559 30577 30593 30631 30637 30643) (UTree.leaf8 30649 30707 30649 30661 30671 30677 30689 30697 30703 30707)))))) (UTree.node 30713 32233 (UTree.node 30713 31397 (UTree.node 30713 31051 (UTree.node 30713 30869 (UTree.leaf8 30713 30809 30713 30727 30757 30763 30773 30781 30803 30809) (UTree.leaf8 30817 30869 30817 30829 30839 30841 30851 30853 30859 30869)) (UTree.node 30871 31051 (UTree.leaf8 30871 30949 30871 30881 30893 30911 30931 30937 30941 30949) (UTree.leaf8 30971 31051 30971 30977 30983 31013 31019 31033 31039 31051))) (UTree.node 31063 31397 (UTree.node 31063 31189 (UTree.leaf8 31063 31139 31063 31069 31079 31081 31091 31121 31123 31139) (UTree.leaf8 31147 31189 31147 31151 31153 31159 31177 31181 31183 31189)) (UTree.node 31193 31397 (UTree.leaf8 31193 31253 31193 31219 31223 31231 31237 31247 31249 31253) (UTree.node 31259 31397 (UTree.leaf8 31259 31327 31259 31267 31271 31277 31307 31319 31321 31327) (UTree.leaf8 31333 31397 31333 31337 31357 31379 31387 31391 31393 31397))))) (UTree.node 31469 32233 (UTree.node 31469 31771 (UTree.node 31469 31607 (UTree.leaf8 31469 31531 31469 31477 31481 31489 31511 31513 31517 31531) (UTree.leaf8 31541 31607 31541 31543 31547 31567 31573 31583 31601 31607)) (UTree.node 31627 31771 (UTree.leaf8 31627 31699 31627 31643 31649 31657 31663 31667 31687 31699) (UTree.leaf8 31721 31771 31721 31723 31727 31729 31741 31751 31769 31771))) (UTree.node 31793 32233 (UTree.node 31793 32003 (UTree.leaf8 31793 31883 31793 31799 31817 31847 31849 31859 31873 31883) (UTree.leaf8 31891 32003 31891 31907 31957 31963 31973 31981 31991 32003)) (UTree.node 32009 32233 (UTree.leaf8 32009 32069 32009 32027 32029 32051 32057 32059 32063 32069) (UTree.node 32077 32233 (UTree.leaf8 32077 32143 32077 32083 32089 32099 32117 32119 32141 32143) (UTree.leaf8 32159 32233 32159 32173 32183 32189 32191 32203 32213 32233)))))))
private def uSub6 : UTree := UTree.node 32237 38201 (UTree.node 32237 35117 (UTree.node 32237 33617 (UTree.node 32237 32933 (UTree.node 32237 32507 (UTree.node 32237 32369 (UTree.leaf8 32237 32309 32237 32251 32257 32261 32297 32299 32303 32309) (UTree.leaf8 32321 32369 32321 32323 32327 32341 32353 32359 32363 32369)) (UTree.node 32371 32507 (UTree.leaf8 32371 32429 32371 32377 32381 32401 32411 32413 32423 32429) (UTree.leaf8 32441 32507 32441 32443 32467 32479 32491 32497 32503 32507))) (UTree.node 32531 32933 (UTree.node 32531 32653 (UTree.leaf8 32531 32579 32531 32533 32537 32561 32563 32569 32573 32579) (UTree.leaf8 32587 32653 32587 32603 32609 32611 32621 32633 32647 32653)) (UTree.node 32687 32933 (UTree.leaf8 32687 32771 32687 32693 32707 32713 32717 32719 32749 32771) (UTree.node 32779 32933 (UTree.leaf8 32779 32833 32779 32783 32789 32797 32801 32803 32831 32833) (UTree.leaf8 32839 32933 32839 32843 32869 32887 32909 32911 32917 32933))))) (UTree.node 32939 33617 (UTree.node 32939 33223 (UTree.node 32939 33071 (UTree.leaf8 32939 32993 32939 32941 32957 32969 32971 32983 32987 32993) (UTree.leaf8 32999 33071 32999 33013 33023 33029 33037 33049 33053 33071)) (UTree.node 33073 33223 (UTree.leaf8 33073 33151 33073 33083 33091 33107 33113 33119 33149 33151) (UTree.leaf8 33161 33223 33161 33179 33181 33191 33199 33203 33211 33223))) (UTree.node 33247 33617 (UTree.node 33247 33403 (UTree.leaf8 33247 33331 33247 33287 33289 33301 33311 33317 33329 33331) (UTree.leaf8 33343 33403 33343 33347 33349 33353 33359 33377 33391 33403)) (UTree.node 33409 33617 (UTree.leaf8 33409 33487 33409 33413 33427 33457 33461 33469 33479 33487) (UTree.node 33493 33617 (UTree.leaf8 33493 33569 33493 33503 33521 33529 33533 33547 33563 33569) (UTree.leaf8 33577 33617 33577 33581 33587 33589 33599 33601 33613 33617)))))) (UTree.node 33619 35117 (UTree.node 33619 34367 (UTree.node 33619 33931 (UTree.node 33619 33769 (UTree.leaf8 33619 33703 33619 33623 33629 33637 33641 33647 33679 33703) (UTree.leaf8 33713 33769 33713 33721 33739 33749 33751 33757 33767 33769)) (UTree.node 33773 33931 (UTree.leaf8 33773 33851 33773 33791 33797 33809 33811 33827 33829 33851) (UTree.leaf8 33857 33931 33857 33863 33871 33889 33893 33911 33923 33931))) (UTree.node 33937 34367 (UTree.node 33937 34147 (UTree.leaf8 33937 34033 33937 33941 33961 33967 33997 34019 34031 34033) (UTree.leaf8 34039 34147 34039 34057 34061 34123 34127 34129 34141 34147)) (UTree.node 34157 34367 (UTree.leaf8 34157 34231 34157 34159 34171 34183 34211 34213 34217 34231) (UTree.node 34253 34367 (UTree.leaf8 34253 34301 34253 34259 34261 34267 34273 34283 34297 34301) (UTree.leaf8 34303 34367 34303 34313 34319 34327 34337 34351 34361 34367))))) (UTree.node 34369 35117 (UTree.node 34369 34687 (UTree.node 34369 34519 (UTree.leaf8 34369 34469 34369 34381 34403 34421 34429 34439 34457 34469) (UTree.leaf8 34471 34519 34471 34483 34487 34499 34501 34511 34513 34519)) (UTree.node 34537 34687 (UTree.leaf8 34537 34607 34537 34543 34549 34583 34589 34591 34603 34607) (UTree.leaf8 34613 34687 34613 34631 34649 34651 34667 34673 34679 34687))) (UTree.node 34693 35117 (UTree.node 34693 34849 (UTree.leaf8 34693 34759 34693 34703 34721 34729 34739 34747 34757 34759) (UTree.leaf8 34763 34849 34763 34781 34807 34819 34841 34843 34847 34849)) (UTree.node 34871 35117 (UTree.leaf8 34871 34949 34871 34877 34883 34897 34913 34919 34939 34949) (UTree.node 34961 35117 (UTree.leaf8 34961 35059 34961 34963 34981 35023 35027 35051 35053 35059) (UTree.leaf8 35069 35117 35069 35081 35083 35089 35099 35107 35111 35117))))))) (UTree.node 35129 38201 (UTree.node 35129 36683 (UTree.node 35129 35933 (UTree.node 35129 35461 (UTree.node 35129 35311 (UTree.leaf8 35129 35221 35129 35141 35149 35153 35159 35171 35201 35221) (UTree.leaf8 35227 35311 35227 35251 35257 35267 35279 35281 35291 35311)) (UTree.node 35317 35461 (UTree.leaf8 35317 35393 35317 35323 35327 35339 35353 35363 35381 35393) (UTree.leaf8 35401 35461 35401 35407 35419 35423 35437 35447 35449 35461))) (UTree.node 35491 35933 (UTree.node 35491 35617 (UTree.leaf8 35491 35537 35491 35507 35509 35521 35527 35531 35533 35537) (UTree.leaf8 35543 35617 35543 35569 35573 35591 35593 35597 35603 35617)) (UTree.node 35671 35933 (UTree.leaf8 35671 35771 35671 35677 35729 35731 35747 35753 35759 35771) (UTree.node 35797 35933 (UTree.leaf8 35797 35851 35797 35801 35803 35809 35831 35837 35839 35851) (UTree.leaf8 35863 35933 35863 35869 35879 35897 35899 35911 35923 35933))))) (UTree.node 35951 36683 (UTree.node 35951 36269 (UTree.node 35951 36083 (UTree.leaf8 35951 36007 35951 35963 35969 35977 35983 35993 35999 36007) (UTree.leaf8 36011 36083 36011 36013 36017 36037 36061 36067 36073 36083)) (UTree.node 36097 36269 (UTree.leaf8 36097 36187 36097 36107 36109 36131 36137 36151 36161 36187) (UTree.leaf8 36191 36269 36191 36209 36217 36229 36241 36251 36263 36269))) (UTree.node 36277 36683 (UTree.node 36277 36467 (UTree.leaf8 36277 36343 36277 36293 36299 36307 36313 36319 36341 36343) (UTree.leaf8 36353 36467 36353 36373 36383 36389 36433 36451 36457 36467)) (UTree.node 36469 36683 (UTree.leaf8 36469 36529 36469 36473 36479 36493 36497 36523 36527 36529) (UTree.node 36541 36683 (UTree.leaf8 36541 36599 36541 36551 36559 36563 36571 36583 36587 36599) (UTree.leaf8 36607 36683 36607 36629 36637 36643 36653 36671 36677 36683)))))) (UTree.node 36691 38201 (UTree.node 36691 37409 (UTree.node 36691 36973 (UTree.node 36691 36821 (UTree.leaf8 36691 36761 36691 36697 36709 36713 36721 36739 36749 36761) (UTree.leaf8 36767 36821 36767 36779 36781 36787 36791 36793 36809 36821)) (UTree.node 36833 36973 (UTree.leaf8 36833 36901 36833 36847 36857 36871 36877 36887 36899 36901) (UTree.leaf8 36913 36973 36913 36919 36923 36929 36931 36943 36947 36973))) (UTree.node 36979 37409 (UTree.node 36979 37159 (UTree.leaf8 36979 37049 36979 36997 37003 37013 37019 37021 37039 37049) (UTree.leaf8 37057 37159 37057 37061 37087 37097 37117 37123 37139 37159)) (UTree.node 37171 37409 (UTree.leaf8 37171 37243 37171 37181 37189 37199 37201 37217 37223 37243) (UTree.node 37253 37409 (UTree.leaf8 37253 37337 37253 37273 37277 37307 37309 37313 37321 37337) (UTree.leaf8 37339 37409 37339 37357 37361 37363 37369 37379 37397 37409))))) (UTree.node 37423 38201 (UTree.node 37423 37699 (UTree.node 37423 37561 (UTree.leaf8 37423 37501 37423 37441 37447 37463 37483 37489 37493 37501) (UTree.leaf8 37507 37561 37507 37511 37517 37529 37537 37547 37549 37561)) (UTree.node 37567 37699 (UTree.leaf8 37567 37619 37567 37571 37573 37579 37589 37591 37607 37619) (UTree.leaf8 37633 37699 37633 37643 37649 37657 37663 37691 37693 37699))) (UTree.node 37717 38201 (UTree.node 37717 37907 (UTree.leaf8 37717 37831 37717 37747 37781 37783 37799 37811 37813 37831) (UTree.leaf8 37847 37907 37847 37853 37861 37871 37879 37889 37897 37907)) (UTree.node 37951 38201 (UTree.leaf8 37951 37997 37951 37957 37963 37967 37987 37991 37993 37997) (UTree.node 38011 38201 (UTree.leaf8 38011 38119 38011 38039 38047 38053 38069 38083 38113 38119) (UTree.leaf8 38149 38201 38149 38153 38167 38177 38183 38189 38197 38201)))))))
private def uSub7 : UTree := UTree.node 38219 44273 (UTree.node 38219 41263 (UTree.node 38219 39733 (UTree.node 38219 38971 (UTree.node 38219 38593 (UTree.node 38219 38351 (UTree.leaf8 38219 38287 38219 38231 38237 38239 38261 38273 38281 38287) (UTree.leaf8 38299 38351 38299 38303 38317 38321 38327 38329 38333 38351)) (UTree.node 38371 38593 (UTree.leaf8 38371 38459 38371 38377 38393 38431 38447 38449 38453 38459) (UTree.leaf8 38461 38593 38461 38501 38543 38557 38561 38567 38569 38593))) (UTree.node 38603 38971 (UTree.node 38603 38723 (UTree.leaf8 38603 38669 38603 38609 38611 38629 38639 38651 38653 38669) (UTree.leaf8 38671 38723 38671 38677 38693 38699 38707 38711 38713 38723)) (UTree.node 38729 38971 (UTree.leaf8 38729 38803 38729 38737 38747 38749 38767 38783 38791 38803) (UTree.node 38821 38971 (UTree.leaf8 38821 38891 38821 38833 38839 38851 38861 38867 38873 38891) (UTree.leaf8 38903 38971 38903 38917 38921 38923 38933 38953 38959 38971))))) (UTree.node 38977 39733 (UTree.node 38977 39301 (UTree.node 38977 39139 (UTree.leaf8 38977 39079 38977 38993 39019 39023 39041 39043 39047 39079) (UTree.leaf8 39089 39139 39089 39097 39103 39107 39113 39119 39133 39139)) (UTree.node 39157 39301 (UTree.leaf8 39157 39217 39157 39161 39163 39181 39191 39199 39209 39217) (UTree.leaf8 39227 39301 39227 39229 39233 39239 39241 39251 39293 39301))) (UTree.node 39313 39733 (UTree.node 39313 39451 (UTree.leaf8 39313 39371 39313 39317 39323 39341 39343 39359 39367 39371) (UTree.leaf8 39373 39451 39373 39383 39397 39409 39419 39439 39443 39451)) (UTree.node 39461 39733 (UTree.leaf8 39461 39551 39461 39499 39503 39509 39511 39521 39541 39551) (UTree.node 39563 39733 (UTree.leaf8 39563 39659 39563 39569 39581 39607 39619 39623 39631 39659) (UTree.leaf8 39667 39733 39667 39671 39679 39703 39709 39719 39727 39733)))))) (UTree.node 39749 41263 (UTree.node 39749 40529 (UTree.node 39749 40063 (UTree.node 39749 39877 (UTree.leaf8 39749 39827 39749 39761 39769 39779 39791 39799 39821 39827) (UTree.leaf8 39829 39877 39829 39839 39841 39847 39857 39863 39869 39877)) (UTree.node 39883 40063 (UTree.leaf8 39883 39979 39883 39887 39901 39929 39937 39953 39971 39979) (UTree.leaf8 39983 40063 39983 39989 40009 40013 40031 40037 40039 40063))) (UTree.node 40087 40529 (UTree.node 40087 40231 (UTree.leaf8 40087 40151 40087 40093 40099 40111 40123 40127 40129 40151) (UTree.leaf8 40153 40231 40153 40163 40169 40177 40189 40193 40213 40231)) (UTree.node 40237 40529 (UTree.leaf8 40237 40351 40237 40241 40253 40277 40283 40289 40343 40351) (UTree.node 40357 40529 (UTree.leaf8 40357 40459 40357 40361 40387 40423 40427 40429 40433 40459) (UTree.leaf8 40471 40529 40471 40483 40487 40493 40499 40507 40519 40529))))) (UTree.node 40531 41263 (UTree.node 40531 40879 (UTree.node 40531 40739 (UTree.leaf8 40531 40609 40531 40543 40559 40577 40583 40591 40597 40609) (UTree.leaf8 40627 40739 40627 40637 40639 40693 40697 40699 40709 40739)) (UTree.node 40751 40879 (UTree.leaf8 40751 40819 40751 40759 40763 40771 40787 40801 40813 40819) (UTree.leaf8 40823 40879 40823 40829 40841 40847 40849 40853 40867 40879))) (UTree.node 40883 41263 (UTree.node 40883 41051 (UTree.leaf8 40883 40961 40883 40897 40903 40927 40933 40939 40949 40961) (UTree.leaf8 40973 41051 40973 40993 41011 41017 41023 41039 41047 41051)) (UTree.node 41057 41263 (UTree.leaf8 41057 41143 41057 41077 41081 41113 41117 41131 41141 41143) (UTree.node 41149 41263 (UTree.leaf8 41149 41203 41149 41161 41177 41179 41183 41189 41201 41203) (UTree.leaf8 41213 41263 41213 41221 41227 41231 41233 41243 41257 41263))))))) (UTree.node 41269 44273 (UTree.node 41269 42703 (UTree.node 41269 42013 (UTree.node 41269 41617 (UTree.node 41269 41467 (UTree.leaf8 41269 41381 41269 41281 41299 41333 41341 41351 41357 41381) (UTree.leaf8 41387 41467 41387 41389 41399 41411 41413 41443 41453 41467)) (UTree.node 41479 41617 (UTree.leaf8 41479 41543 41479 41491 41507 41513 41519 41521 41539 41543) (UTree.leaf8 41549 41617 41549 41579 41593 41597 41603 41609 41611 41617))) (UTree.node 41621 42013 (UTree.node 41621 41777 (UTree.leaf8 41621 41681 41621 41627 41641 41647 41651 41659 41669 41681) (UTree.leaf8 41687 41777 41687 41719 41729 41737 41759 41761 41771 41777)) (UTree.node 41801 42013 (UTree.leaf8 41801 41879 41801 41809 41813 41843 41849 41851 41863 41879) (UTree.node 41887 42013 (UTree.leaf8 41887 41947 41887 41893 41897 41903 41911 41927 41941 41947) (UTree.leaf8 41953 42013 41953 41957 41959 41969 41981 41983 41999 42013))))) (UTree.node 42017 42703 (UTree.node 42017 42331 (UTree.node 42017 42181 (UTree.leaf8 42017 42083 42017 42019 42023 42043 42061 42071 42073 42083) (UTree.leaf8 42089 42181 42089 42101 42131 42139 42157 42169 42179 42181)) (UTree.node 42187 42331 (UTree.leaf8 42187 42239 42187 42193 42197 42209 42221 42223 42227 42239) (UTree.leaf8 42257 42331 42257 42281 42283 42293 42299 42307 42323 42331))) (UTree.node 42337 42703 (UTree.node 42337 42461 (UTree.leaf8 42337 42403 42337 42349 42359 42373 42379 42391 42397 42403) (UTree.leaf8 42407 42461 42407 42409 42433 42437 42443 42451 42457 42461)) (UTree.node 42463 42703 (UTree.leaf8 42463 42533 42463 42467 42473 42487 42491 42499 42509 42533) (UTree.node 42557 42703 (UTree.leaf8 42557 42643 42557 42569 42571 42577 42589 42611 42641 42643) (UTree.leaf8 42649 42703 42649 42667 42677 42683 42689 42697 42701 42703)))))) (UTree.node 42709 44273 (UTree.node 42709 43543 (UTree.node 42709 43019 (UTree.node 42709 42853 (UTree.leaf8 42709 42773 42709 42719 42727 42737 42743 42751 42767 42773) (UTree.leaf8 42787 42853 42787 42793 42797 42821 42829 42839 42841 42853)) (UTree.node 42859 43019 (UTree.leaf8 42859 42943 42859 42863 42899 42901 42923 42929 42937 42943) (UTree.leaf8 42953 43019 42953 42961 42967 42979 42989 43003 43013 43019))) (UTree.node 43037 43543 (UTree.node 43037 43223 (UTree.leaf8 43037 43117 43037 43049 43051 43063 43067 43093 43103 43117) (UTree.leaf8 43133 43223 43133 43151 43159 43177 43189 43201 43207 43223)) (UTree.node 43237 43543 (UTree.leaf8 43237 43321 43237 43261 43271 43283 43291 43313 43319 43321) (UTree.node 43331 43543 (UTree.leaf8 43331 43441 43331 43391 43397 43399 43403 43411 43427 43441) (UTree.leaf8 43451 43543 43451 43457 43481 43487 43499 43517 43541 43543))))) (UTree.node 43573 44273 (UTree.node 43573 43913 (UTree.node 43573 43711 (UTree.leaf8 43573 43613 43573 43577 43579 43591 43597 43607 43609 43613) (UTree.leaf8 43627 43711 43627 43633 43649 43651 43661 43669 43691 43711)) (UTree.node 43717 43913 (UTree.leaf8 43717 43787 43717 43721 43753 43759 43777 43781 43783 43787) (UTree.leaf8 43789 43913 43789 43793 43801 43853 43867 43889 43891 43913))) (UTree.node 43933 44273 (UTree.node 43933 44053 (UTree.leaf8 43933 43987 43933 43943 43951 43961 43963 43969 43973 43987) (UTree.leaf8 43991 44053 43991 43997 44017 44021 44027 44029 44041 44053)) (UTree.node 44059 44273 (UTree.leaf8 44059 44123 44059 44071 44087 44089 44101 44111 44119 44123) (UTree.node 44129 44273 (UTree.leaf8 44129 44203 44129 44131 44159 44171 44179 44189 44201 44203) (UTree.leaf8 44207 44273 44207 44221 44249 44257 44263 44267 44269 44273)))))))
private def uSub8 : UTree := UTree.node 44279 50549 (UTree.node 44279 47507 (UTree.node 44279 45887 (UTree.node 44279 45083 (UTree.node 44279 44647 (UTree.node 44279 44501 (UTree.leaf8 44279 44383 44279 44281 44293 44351 44357 44371 44381 44383) (UTree.leaf8 44389 44501 44389 44417 44449 44453 44483 44491 44497 44501)) (UTree.node 44507 44647 (UTree.leaf8 44507 44563 44507 44519 44531 44533 44537 44543 44549 44563) (UTree.leaf8 44579 44647 44579 44587 44617 44621 44623 44633 44641 44647))) (UTree.node 44651 45083 (UTree.node 44651 44809 (UTree.leaf8 44651 44729 44651 44657 44683 44687 44699 44701 44711 44729) (UTree.leaf8 44741 44809 44741 44753 44771 44773 44777 44789 44797 44809)) (UTree.node 44819 45083 (UTree.leaf8 44819 44893 44819 44839 44843 44851 44867 44879 44887 44893) (UTree.node 44909 45083 (UTree.leaf8 44909 44971 44909 44917 44927 44939 44953 44959 44963 44971) (UTree.leaf8 44983 45083 44983 44987 45007 45013 45053 45061 45077 45083))))) (UTree.node 45119 45887 (UTree.node 45119 45433 (UTree.node 45119 45281 (UTree.leaf8 45119 45179 45119 45121 45127 45131 45137 45139 45161 45179) (UTree.leaf8 45181 45281 45181 45191 45197 45233 45247 45259 45263 45281)) (UTree.node 45289 45433 (UTree.leaf8 45289 45341 45289 45293 45307 45317 45319 45329 45337 45341) (UTree.leaf8 45343 45433 45343 45361 45377 45389 45403 45413 45427 45433))) (UTree.node 45439 45887 (UTree.node 45439 45631 (UTree.leaf8 45439 45541 45439 45481 45491 45497 45503 45523 45533 45541) (UTree.leaf8 45553 45631 45553 45557 45569 45587 45589 45599 45613 45631)) (UTree.node 45641 45887 (UTree.leaf8 45641 45707 45641 45659 45667 45673 45677 45691 45697 45707) (UTree.node 45737 45887 (UTree.leaf8 45737 45821 45737 45751 45757 45763 45767 45779 45817 45821) (UTree.leaf8 45823 45887 45823 45827 45833 45841 45853 45863 45869 45887)))))) (UTree.node 45893 47507 (UTree.node 45893 46687 (UTree.node 45893 46271 (UTree.node 45893 46093 (UTree.leaf8 45893 45989 45893 45943 45949 45953 45959 45971 45979 45989) (UTree.leaf8 46021 46093 46021 46027 46049 46051 46061 46073 46091 46093)) (UTree.node 46099 46271 (UTree.leaf8 46099 46181 46099 46103 46133 46141 46147 46153 46171 46181) (UTree.leaf8 46183 46271 46183 46187 46199 46219 46229 46237 46261 46271))) (UTree.node 46273 46687 (UTree.node 46273 46451 (UTree.leaf8 46273 46349 46273 46279 46301 46307 46309 46327 46337 46349) (UTree.leaf8 46351 46451 46351 46381 46399 46411 46439 46441 46447 46451)) (UTree.node 46457 46687 (UTree.leaf8 46457 46523 46457 46471 46477 46489 46499 46507 46511 46523) (UTree.node 46549 46687 (UTree.leaf8 46549 46619 46549 46559 46567 46573 46589 46591 46601 46619) (UTree.leaf8 46633 46687 46633 46639 46643 46649 46663 46679 46681 46687))))) (UTree.node 46691 47507 (UTree.node 46691 47087 (UTree.node 46691 46853 (UTree.leaf8 46691 46769 46691 46703 46723 46727 46747 46751 46757 46769) (UTree.leaf8 46771 46853 46771 46807 46811 46817 46819 46829 46831 46853)) (UTree.node 46861 47087 (UTree.leaf8 46861 46957 46861 46867 46877 46889 46901 46919 46933 46957) (UTree.leaf8 46993 47087 46993 46997 47017 47041 47051 47057 47059 47087))) (UTree.node 47093 47507 (UTree.node 47093 47269 (UTree.leaf8 47093 47147 47093 47111 47119 47123 47129 47137 47143 47147) (UTree.leaf8 47149 47269 47149 47161 47189 47207 47221 47237 47251 47269)) (UTree.node 47279 47507 (UTree.leaf8 47279 47339 47279 47287 47293 47297 47303 47309 47317 47339) (UTree.node 47351 47507 (UTree.leaf8 47351 47417 47351 47353 47363 47381 47387 47389 47407 47417) (UTree.leaf8 47419 47507 47419 47431 47441 47459 47491 47497 47501 47507))))))) (UTree.node 47513 50549 (UTree.node 47513 49037 (UTree.node 47513 48281 (UTree.node 47513 47809 (UTree.node 47513 47657 (UTree.leaf8 47513 47581 47513 47521 47527 47533 47543 47563 47569 47581) (UTree.leaf8 47591 47657 47591 47599 47609 47623 47629 47639 47653 47657)) (UTree.node 47659 47809 (UTree.leaf8 47659 47737 47659 47681 47699 47701 47711 47713 47717 47737) (UTree.leaf8 47741 47809 47741 47743 47777 47779 47791 47797 47807 47809))) (UTree.node 47819 48281 (UTree.node 47819 47977 (UTree.leaf8 47819 47911 47819 47837 47843 47857 47869 47881 47903 47911) (UTree.leaf8 47917 47977 47917 47933 47939 47947 47951 47963 47969 47977)) (UTree.node 47981 48281 (UTree.leaf8 47981 48091 47981 48017 48023 48029 48049 48073 48079 48091) (UTree.node 48109 48281 (UTree.leaf8 48109 48187 48109 48119 48121 48131 48157 48163 48179 48187) (UTree.leaf8 48193 48281 48193 48197 48221 48239 48247 48259 48271 48281))))) (UTree.node 48299 49037 (UTree.node 48299 48619 (UTree.node 48299 48473 (UTree.leaf8 48299 48383 48299 48311 48313 48337 48341 48353 48371 48383) (UTree.leaf8 48397 48473 48397 48407 48409 48413 48437 48449 48463 48473)) (UTree.node 48479 48619 (UTree.leaf8 48479 48533 48479 48481 48487 48491 48497 48523 48527 48533) (UTree.leaf8 48539 48619 48539 48541 48563 48571 48589 48593 48611 48619))) (UTree.node 48623 49037 (UTree.node 48623 48787 (UTree.leaf8 48623 48731 48623 48647 48649 48661 48673 48677 48679 48731) (UTree.leaf8 48733 48787 48733 48751 48757 48761 48767 48779 48781 48787)) (UTree.node 48799 49037 (UTree.leaf8 48799 48859 48799 48809 48817 48821 48823 48847 48857 48859) (UTree.node 48869 49037 (UTree.leaf8 48869 48973 48869 48871 48883 48889 48907 48947 48953 48973) (UTree.leaf8 48989 49037 48989 48991 49003 49009 49019 49031 49033 49037)))))) (UTree.node 49043 50549 (UTree.node 49043 49789 (UTree.node 49043 49369 (UTree.node 49043 49199 (UTree.leaf8 49043 49121 49043 49057 49069 49081 49103 49109 49117 49121) (UTree.leaf8 49123 49199 49123 49139 49157 49169 49171 49177 49193 49199)) (UTree.node 49201 49369 (UTree.leaf8 49201 49279 49201 49207 49211 49223 49253 49261 49277 49279) (UTree.leaf8 49297 49369 49297 49307 49331 49333 49339 49363 49367 49369))) (UTree.node 49391 49789 (UTree.node 49391 49531 (UTree.leaf8 49391 49451 49391 49393 49409 49411 49417 49429 49433 49451) (UTree.leaf8 49459 49531 49459 49463 49477 49481 49499 49523 49529 49531)) (UTree.node 49537 49789 (UTree.leaf8 49537 49627 49537 49547 49549 49559 49597 49603 49613 49627) (UTree.node 49633 49789 (UTree.leaf8 49633 49711 49633 49639 49663 49667 49669 49681 49697 49711) (UTree.leaf8 49727 49789 49727 49739 49741 49747 49757 49783 49787 49789))))) (UTree.node 49801 50549 (UTree.node 49801 50111 (UTree.node 49801 49943 (UTree.leaf8 49801 49871 49801 49807 49811 49823 49831 49843 49853 49871) (UTree.leaf8 49877 49943 49877 49891 49919 49921 49927 49937 49939 49943)) (UTree.node 49957 50111 (UTree.leaf8 49957 50047 49957 49991 49993 49999 50021 50023 50033 50047) (UTree.leaf8 50051 50111 50051 50053 50069 50077 50087 50093 50101 50111))) (UTree.node 50119 50549 (UTree.node 50119 50287 (UTree.leaf8 50119 50177 50119 50123 50129 50131 50147 50153 50159 50177) (UTree.leaf8 50207 50287 50207 50221 50227 50231 50261 50263 50273 50287)) (UTree.node 50291 50549 (UTree.leaf8 50291 50363 50291 50311 50321 50329 50333 50341 50359 50363) (UTree.node 50377 50549 (UTree.leaf8 50377 50459 50377 50383 50387 50411 50417 50423 50441 50459) (UTree.leaf8 50461 50549 50461 50497 50503 50513 50527 50539 50543 50549)))))))
private def uSub9 : UTree := UTree.node 50551 56813 (UTree.node 50551 53699 (UTree.node 50551 52121 (UTree.node 50551 51407 (UTree.node 50551 50951 (UTree.node 50551 50767 (UTree.leaf8 50551 50647 50551 50581 50587 50591 50593 50599 50627 50647) (UTree.leaf8 50651 50767 50651 50671 50683 50707 50723 50741 50753 50767)) (UTree.node 50773 50951 (UTree.leaf8 50773 50857 50773 50777 50789 50821 50833 50839 50849 50857) (UTree.leaf8 50867 50951 50867 50873 50891 50893 50909 50923 50929 50951))) (UTree.node 50957 51407 (UTree.node 50957 51137 (UTree.leaf8 50957 51043 50957 50969 50971 50989 50993 51001 51031 51043) (UTree.leaf8 51047 51137 51047 51059 51061 51071 51109 51131 51133 51137)) (UTree.node 51151 51407 (UTree.leaf8 51151 51217 51151 51157 51169 51193 51197 51199 51203 51217) (UTree.node 51229 51407 (UTree.leaf8 51229 51307 51229 51239 51241 51257 51263 51283 51287 51307) (UTree.leaf8 51329 51407 51329 51341 51343 51347 51349 51361 51383 51407))))) (UTree.node 51413 52121 (UTree.node 51413 51679 (UTree.node 51413 51517 (UTree.leaf8 51413 51449 51413 51419 51421 51427 51431 51437 51439 51449) (UTree.leaf8 51461 51517 51461 51473 51479 51481 51487 51503 51511 51517)) (UTree.node 51521 51679 (UTree.leaf8 51521 51599 51521 51539 51551 51563 51577 51581 51593 51599) (UTree.leaf8 51607 51679 51607 51613 51631 51637 51647 51659 51673 51679))) (UTree.node 51683 52121 (UTree.node 51683 51853 (UTree.leaf8 51683 51769 51683 51691 51713 51719 51721 51749 51767 51769) (UTree.leaf8 51787 51853 51787 51797 51803 51817 51827 51829 51839 51853)) (UTree.node 51859 52121 (UTree.leaf8 51859 51929 51859 51869 51871 51893 51899 51907 51913 51929) (UTree.node 51941 52121 (UTree.leaf8 51941 52021 51941 51949 51971 51973 51977 51991 52009 52021) (UTree.leaf8 52027 52121 52027 52051 52057 52067 52069 52081 52103 52121)))))) (UTree.node 52127 53699 (UTree.node 52127 52937 (UTree.node 52127 52511 (UTree.node 52127 52289 (UTree.leaf8 52127 52189 52127 52147 52153 52163 52177 52181 52183 52189) (UTree.leaf8 52201 52289 52201 52223 52237 52249 52253 52259 52267 52289)) (UTree.node 52291 52511 (UTree.leaf8 52291 52379 52291 52301 52313 52321 52361 52363 52369 52379) (UTree.leaf8 52387 52511 52387 52391 52433 52453 52457 52489 52501 52511))) (UTree.node 52517 52937 (UTree.node 52517 52673 (UTree.leaf8 52517 52571 52517 52529 52541 52543 52553 52561 52567 52571) (UTree.leaf8 52579 52673 52579 52583 52609 52627 52631 52639 52667 52673)) (UTree.node 52691 52937 (UTree.leaf8 52691 52747 52691 52697 52709 52711 52721 52727 52733 52747) (UTree.node 52757 52937 (UTree.leaf8 52757 52859 52757 52769 52783 52807 52813 52817 52837 52859) (UTree.leaf8 52861 52937 52861 52879 52883 52889 52901 52903 52919 52937))))) (UTree.node 52951 53699 (UTree.node 52951 53267 (UTree.node 52951 53093 (UTree.leaf8 52951 53003 52951 52957 52963 52967 52973 52981 52999 53003) (UTree.leaf8 53017 53093 53017 53047 53051 53069 53077 53087 53089 53093)) (UTree.node 53101 53267 (UTree.leaf8 53101 53171 53101 53113 53117 53129 53147 53149 53161 53171) (UTree.leaf8 53173 53267 53173 53189 53197 53201 53231 53233 53239 53267))) (UTree.node 53269 53699 (UTree.node 53269 53437 (UTree.leaf8 53269 53353 53269 53279 53281 53299 53309 53323 53327 53353) (UTree.leaf8 53359 53437 53359 53377 53381 53401 53407 53411 53419 53437)) (UTree.node 53441 53699 (UTree.leaf8 53441 53551 53441 53453 53479 53503 53507 53527 53549 53551) (UTree.node 53569 53699 (UTree.leaf8 53569 53623 53569 53591 53593 53597 53609 53611 53617 53623) (UTree.leaf8 53629 53699 53629 53633 53639 53653 53657 53681 53693 53699))))))) (UTree.node 53717 56813 (UTree.node 53717 55313 (UTree.node 53717 54499 (UTree.node 53717 54049 (UTree.node 53717 53887 (UTree.leaf8 53717 53791 53717 53719 53731 53759 53773 53777 53783 53791) (UTree.leaf8 53813 53887 53813 53819 53831 53849 53857 53861 53881 53887)) (UTree.node 53891 54049 (UTree.leaf8 53891 53951 53891 53897 53899 53917 53923 53927 53939 53951) (UTree.leaf8 53959 54049 53959 53987 53993 54001 54011 54013 54037 54049))) (UTree.node 54059 54499 (UTree.node 54059 54277 (UTree.leaf8 54059 54151 54059 54083 54091 54101 54121 54133 54139 54151) (UTree.leaf8 54163 54277 54163 54167 54181 54193 54217 54251 54269 54277)) (UTree.node 54287 54499 (UTree.leaf8 54287 54361 54287 54293 54311 54319 54323 54331 54347 54361) (UTree.node 54367 54499 (UTree.leaf8 54367 54419 54367 54371 54377 54401 54403 54409 54413 54419) (UTree.leaf8 54421 54499 54421 54437 54443 54449 54469 54493 54497 54499))))) (UTree.node 54503 55313 (UTree.node 54503 54833 (UTree.node 54503 54631 (UTree.leaf8 54503 54563 54503 54517 54521 54539 54541 54547 54559 54563) (UTree.leaf8 54577 54631 54577 54581 54583 54601 54617 54623 54629 54631)) (UTree.node 54647 54833 (UTree.leaf8 54647 54727 54647 54667 54673 54679 54709 54713 54721 54727) (UTree.leaf8 54751 54833 54751 54767 54773 54779 54787 54799 54829 54833))) (UTree.node 54851 55313 (UTree.node 54851 55021 (UTree.leaf8 54851 54941 54851 54869 54877 54881 54907 54917 54919 54941) (UTree.leaf8 54949 55021 54949 54959 54973 54979 54983 55001 55009 55021)) (UTree.node 55049 55313 (UTree.leaf8 55049 55109 55049 55051 55057 55061 55073 55079 55103 55109) (UTree.node 55117 55313 (UTree.leaf8 55117 55213 55117 55127 55147 55163 55171 55201 55207 55213) (UTree.leaf8 55217 55313 55217 55219 55229 55243 55249 55259 55291 55313)))))) (UTree.node 55331 56813 (UTree.node 55331 56081 (UTree.node 55331 55667 (UTree.node 55331 55501 (UTree.leaf8 55331 55381 55331 55333 55337 55339 55343 55351 55373 55381) (UTree.leaf8 55399 55501 55399 55411 55439 55441 55457 55469 55487 55501)) (UTree.node 55511 55667 (UTree.leaf8 55511 55609 55511 55529 55541 55547 55579 55589 55603 55609) (UTree.leaf8 55619 55667 55619 55621 55631 55633 55639 55661 55663 55667))) (UTree.node 55673 56081 (UTree.node 55673 55819 (UTree.leaf8 55673 55733 55673 55681 55691 55697 55711 55717 55721 55733) (UTree.leaf8 55763 55819 55763 55787 55793 55799 55807 55813 55817 55819)) (UTree.node 55823 56081 (UTree.leaf8 55823 55897 55823 55829 55837 55843 55849 55871 55889 55897) (UTree.node 55901 56081 (UTree.leaf8 55901 55967 55901 55903 55921 55927 55931 55933 55949 55967) (UTree.leaf8 55987 56081 55987 55997 56003 56009 56039 56041 56053 56081))))) (UTree.node 56087 56813 (UTree.node 56087 56437 (UTree.node 56087 56239 (UTree.leaf8 56087 56149 56087 56093 56099 56101 56113 56123 56131 56149) (UTree.leaf8 56167 56239 56167 56171 56179 56197 56207 56209 56237 56239)) (UTree.node 56249 56437 (UTree.leaf8 56249 56359 56249 56263 56267 56269 56299 56311 56333 56359) (UTree.leaf8 56369 56437 56369 56377 56383 56393 56401 56417 56431 56437))) (UTree.node 56443 56813 (UTree.node 56443 56569 (UTree.leaf8 56443 56501 56443 56453 56467 56473 56477 56479 56489 56501) (UTree.leaf8 56503 56569 56503 56509 56519 56527 56531 56533 56543 56569)) (UTree.node 56591 56813 (UTree.leaf8 56591 56663 56591 56597 56599 56611 56629 56633 56659 56663) (UTree.node 56671 56813 (UTree.leaf8 56671 56737 56671 56681 56687 56701 56711 56713 56731 56737) (UTree.leaf8 56747 56813 56747 56767 56773 56779 56783 56807 56809 56813)))))))
private def uSub10 : UTree := UTree.node 56821 63241 (UTree.node 56821 59879 (UTree.node 56821 58321 (UTree.node 56821 57571 (UTree.node 56821 57131 (UTree.node 56821 56957 (UTree.leaf8 56821 56897 56821 56827 56843 56857 56873 56891 56893 56897) (UTree.leaf8 56909 56957 56909 56911 56921 56923 56929 56941 56951 56957)) (UTree.node 56963 57131 (UTree.leaf8 56963 57047 56963 56983 56989 56993 56999 57037 57041 57047) (UTree.leaf8 57059 57131 57059 57073 57077 57089 57097 57107 57119 57131))) (UTree.node 57139 57571 (UTree.node 57139 57271 (UTree.leaf8 57139 57193 57139 57143 57149 57163 57173 57179 57191 57193) (UTree.leaf8 57203 57271 57203 57221 57223 57241 57251 57259 57269 57271)) (UTree.node 57283 57571 (UTree.leaf8 57283 57367 57283 57287 57301 57329 57331 57347 57349 57367) (UTree.node 57373 57571 (UTree.leaf8 57373 57467 57373 57383 57389 57397 57413 57427 57457 57467) (UTree.leaf8 57487 57571 57487 57493 57503 57527 57529 57557 57559 57571))))) (UTree.node 57587 58321 (UTree.node 57587 57899 (UTree.node 57587 57731 (UTree.leaf8 57587 57667 57587 57593 57601 57637 57641 57649 57653 57667) (UTree.leaf8 57679 57731 57679 57689 57697 57709 57713 57719 57727 57731)) (UTree.node 57737 57899 (UTree.leaf8 57737 57803 57737 57751 57773 57781 57787 57791 57793 57803) (UTree.leaf8 57809 57899 57809 57829 57839 57847 57853 57859 57881 57899))) (UTree.node 57901 58321 (UTree.node 57901 58067 (UTree.leaf8 57901 57991 57901 57917 57923 57943 57947 57973 57977 57991) (UTree.leaf8 58013 58067 58013 58027 58031 58043 58049 58057 58061 58067)) (UTree.node 58073 58321 (UTree.leaf8 58073 58153 58073 58099 58109 58111 58129 58147 58151 58153) (UTree.node 58169 58321 (UTree.leaf8 58169 58217 58169 58171 58189 58193 58199 58207 58211 58217) (UTree.leaf8 58229 58321 58229 58231 58237 58243 58271 58309 58313 58321)))))) (UTree.node 58337 59879 (UTree.node 58337 59113 (UTree.node 58337 58687 (UTree.node 58337 58477 (UTree.leaf8 58337 58403 58337 58363 58367 58369 58379 58391 58393 58403) (UTree.leaf8 58411 58477 58411 58417 58427 58439 58441 58451 58453 58477)) (UTree.node 58481 58687 (UTree.leaf8 58481 58579 58481 58511 58537 58543 58549 58567 58573 58579) (UTree.leaf8 58601 58687 58601 58603 58613 58631 58657 58661 58679 58687))) (UTree.node 58693 59113 (UTree.node 58693 58907 (UTree.leaf8 58693 58763 58693 58699 58711 58727 58733 58741 58757 58763) (UTree.leaf8 58771 58907 58771 58787 58789 58831 58889 58897 58901 58907)) (UTree.node 58909 59113 (UTree.leaf8 58909 58979 58909 58913 58921 58937 58943 58963 58967 58979) (UTree.node 58991 59113 (UTree.leaf8 58991 59051 58991 58997 59009 59011 59021 59023 59029 59051) (UTree.leaf8 59053 59113 59053 59063 59069 59077 59083 59093 59107 59113))))) (UTree.node 59119 59879 (UTree.node 59119 59441 (UTree.node 59119 59263 (UTree.leaf8 59119 59197 59119 59123 59141 59149 59159 59167 59183 59197) (UTree.leaf8 59207 59263 59207 59209 59219 59221 59233 59239 59243 59263)) (UTree.node 59273 59441 (UTree.leaf8 59273 59369 59273 59281 59333 59341 59351 59357 59359 59369) (UTree.leaf8 59377 59441 59377 59387 59393 59399 59407 59417 59419 59441))) (UTree.node 59443 59879 (UTree.node 59443 59617 (UTree.leaf8 59443 59509 59443 59447 59453 59467 59471 59473 59497 59509) (UTree.leaf8 59513 59617 59513 59539 59557 59561 59567 59581 59611 59617)) (UTree.node 59621 59879 (UTree.leaf8 59621 59671 59621 59627 59629 59651 59659 59663 59669 59671) (UTree.node 59693 59879 (UTree.leaf8 59693 59753 59693 59699 59707 59723 59729 59743 59747 59753) (UTree.leaf8 59771 59879 59771 59779 59791 59797 59809 59833 59863 59879))))))) (UTree.node 59887 63241 (UTree.node 59887 61559 (UTree.node 59887 60727 (UTree.node 59887 60257 (UTree.node 59887 60089 (UTree.leaf8 59887 59999 59887 59921 59929 59951 59957 59971 59981 59999) (UTree.leaf8 60013 60089 60013 60017 60029 60037 60041 60077 60083 60089)) (UTree.node 60091 60257 (UTree.leaf8 60091 60149 60091 60101 60103 60107 60127 60133 60139 60149) (UTree.leaf8 60161 60257 60161 60167 60169 60209 60217 60223 60251 60257))) (UTree.node 60259 60727 (UTree.node 60259 60449 (UTree.leaf8 60259 60343 60259 60271 60289 60293 60317 60331 60337 60343) (UTree.leaf8 60353 60449 60353 60373 60383 60397 60413 60427 60443 60449)) (UTree.node 60457 60727 (UTree.leaf8 60457 60589 60457 60493 60497 60509 60521 60527 60539 60589) (UTree.node 60601 60727 (UTree.leaf8 60601 60647 60601 60607 60611 60617 60623 60631 60637 60647) (UTree.leaf8 60649 60727 60649 60659 60661 60679 60689 60703 60719 60727))))) (UTree.node 60733 61559 (UTree.node 60733 61091 (UTree.node 60733 60901 (UTree.leaf8 60733 60793 60733 60737 60757 60761 60763 60773 60779 60793) (UTree.leaf8 60811 60901 60811 60821 60859 60869 60887 60889 60899 60901)) (UTree.node 60913 61091 (UTree.leaf8 60913 60961 60913 60917 60919 60923 60937 60943 60953 60961) (UTree.leaf8 61001 61091 61001 61007 61027 61031 61043 61051 61057 61091))) (UTree.node 61099 61559 (UTree.node 61099 61331 (UTree.leaf8 61099 61211 61099 61121 61129 61141 61151 61153 61169 61211) (UTree.leaf8 61223 61331 61223 61231 61253 61261 61283 61291 61297 61331)) (UTree.node 61333 61559 (UTree.leaf8 61333 61403 61333 61339 61343 61357 61363 61379 61381 61403) (UTree.node 61409 61559 (UTree.leaf8 61409 61487 61409 61417 61441 61463 61469 61471 61483 61487) (UTree.leaf8 61493 61559 61493 61507 61511 61519 61543 61547 61553 61559)))))) (UTree.node 61561 63241 (UTree.node 61561 62351 (UTree.node 61561 61933 (UTree.node 61561 61703 (UTree.leaf8 61561 61637 61561 61583 61603 61609 61613 61627 61631 61637) (UTree.leaf8 61643 61703 61643 61651 61657 61667 61673 61681 61687 61703)) (UTree.node 61717 61933 (UTree.leaf8 61717 61819 61717 61723 61729 61751 61757 61781 61813 61819) (UTree.leaf8 61837 61933 61837 61843 61861 61871 61879 61909 61927 61933))) (UTree.node 61949 62351 (UTree.node 61949 62081 (UTree.leaf8 61949 62003 61949 61961 61967 61979 61981 61987 61991 62003) (UTree.leaf8 62011 62081 62011 62017 62039 62047 62053 62057 62071 62081)) (UTree.node 62099 62351 (UTree.leaf8 62099 62171 62099 62119 62129 62131 62137 62141 62143 62171) (UTree.node 62189 62351 (UTree.leaf8 62189 62273 62189 62191 62201 62207 62213 62219 62233 62273) (UTree.leaf8 62297 62351 62297 62299 62303 62311 62323 62327 62347 62351))))) (UTree.node 62383 63241 (UTree.node 62383 62743 (UTree.node 62383 62563 (UTree.leaf8 62383 62477 62383 62401 62417 62423 62459 62467 62473 62477) (UTree.leaf8 62483 62563 62483 62497 62501 62507 62533 62539 62549 62563)) (UTree.node 62581 62743 (UTree.leaf8 62581 62639 62581 62591 62597 62603 62617 62627 62633 62639) (UTree.leaf8 62653 62743 62653 62659 62683 62687 62701 62723 62731 62743))) (UTree.node 62753 63241 (UTree.node 62753 62929 (UTree.leaf8 62753 62851 62753 62761 62773 62791 62801 62819 62827 62851) (UTree.leaf8 62861 62929 62861 62869 62873 62897 62903 62921 62927 62929)) (UTree.node 62939 63241 (UTree.leaf8 62939 63029 62939 62969 62971 62981 62983 62987 62989 63029) (UTree.node 63031 63241 (UTree.leaf8 63031 63113 63031 63059 63067 63073 63079 63097 63103 63113) (UTree.leaf8 63127 63241 63127 63131 63149 63179 63197 63199 63211 63241)))))))
private def uSub11 : UTree := UTree.node 63247 69737 (UTree.node 63247 66449 (UTree.node 63247 64853 (UTree.node 63247 63913 (UTree.node 63247 63541 (UTree.node 63247 63391 (UTree.leaf8 63247 63331 63247 63277 63281 63299 63311 63313 63317 63331) (UTree.leaf8 63337 63391 63337 63347 63353 63361 63367 63377 63389 63391)) (UTree.node 63397 63541 (UTree.leaf8 63397 63467 63397 63409 63419 63421 63439 63443 63463 63467) (UTree.leaf8 63473 63541 63473 63487 63493 63499 63521 63527 63533 63541))) (UTree.node 63559 63913 (UTree.node 63559 63689 (UTree.leaf8 63559 63611 63559 63577 63587 63589 63599 63601 63607 63611) (UTree.leaf8 63617 63689 63617 63629 63647 63649 63659 63667 63671 63689)) (UTree.node 63691 63913 (UTree.leaf8 63691 63743 63691 63697 63703 63709 63719 63727 63737 63743) (UTree.node 63761 63913 (UTree.leaf8 63761 63823 63761 63773 63781 63793 63799 63803 63809 63823) (UTree.leaf8 63839 63913 63839 63841 63853 63857 63863 63901 63907 63913))))) (UTree.node 63929 64853 (UTree.node 63929 64327 (UTree.node 63929 64151 (UTree.leaf8 63929 64033 63929 63949 63977 63997 64007 64013 64019 64033) (UTree.leaf8 64037 64151 64037 64063 64067 64081 64091 64109 64123 64151)) (UTree.node 64153 64327 (UTree.leaf8 64153 64231 64153 64157 64171 64187 64189 64217 64223 64231) (UTree.leaf8 64237 64327 64237 64271 64279 64283 64301 64303 64319 64327))) (UTree.node 64333 64853 (UTree.node 64333 64577 (UTree.leaf8 64333 64451 64333 64373 64381 64399 64403 64433 64439 64451) (UTree.leaf8 64453 64577 64453 64483 64489 64499 64513 64553 64567 64577)) (UTree.node 64579 64853 (UTree.leaf8 64579 64633 64579 64591 64601 64609 64613 64621 64627 64633) (UTree.node 64661 64853 (UTree.leaf8 64661 64747 64661 64663 64667 64679 64693 64709 64717 64747) (UTree.leaf8 64763 64853 64763 64781 64783 64793 64811 64817 64849 64853)))))) (UTree.node 64871 66449 (UTree.node 64871 65609 (UTree.node 64871 65173 (UTree.node 64871 65029 (UTree.leaf8 64871 64927 64871 64877 64879 64891 64901 64919 64921 64927) (UTree.leaf8 64937 65029 64937 64951 64969 64997 65003 65011 65027 65029)) (UTree.node 65033 65173 (UTree.leaf8 65033 65111 65033 65053 65063 65071 65089 65099 65101 65111) (UTree.leaf8 65119 65173 65119 65123 65129 65141 65147 65167 65171 65173))) (UTree.node 65179 65609 (UTree.node 65179 65371 (UTree.leaf8 65179 65269 65179 65183 65203 65213 65239 65257 65267 65269) (UTree.leaf8 65287 65371 65287 65293 65309 65323 65327 65353 65357 65371)) (UTree.node 65381 65609 (UTree.leaf8 65381 65447 65381 65393 65407 65413 65419 65423 65437 65447) (UTree.node 65449 65609 (UTree.leaf8 65449 65543 65449 65479 65497 65519 65521 65537 65539 65543) (UTree.leaf8 65551 65609 65551 65557 65563 65579 65581 65587 65599 65609))))) (UTree.node 65617 66449 (UTree.node 65617 65929 (UTree.node 65617 65731 (UTree.leaf8 65617 65687 65617 65629 65633 65647 65651 65657 65677 65687) (UTree.leaf8 65699 65731 65699 65701 65707 65713 65717 65719 65729 65731)) (UTree.node 65761 65929 (UTree.leaf8 65761 65839 65761 65777 65789 65809 65827 65831 65837 65839) (UTree.leaf8 65843 65929 65843 65851 65867 65881 65899 65921 65927 65929))) (UTree.node 65951 66449 (UTree.node 65951 66107 (UTree.leaf8 65951 66037 65951 65957 65963 65981 65983 65993 66029 66037) (UTree.leaf8 66041 66107 66041 66047 66067 66071 66083 66089 66103 66107)) (UTree.node 66109 66449 (UTree.leaf8 66109 66221 66109 66137 66161 66169 66173 66179 66191 66221) (UTree.node 66239 66449 (UTree.leaf8 66239 66359 66239 66271 66293 66301 66337 66343 66347 66359) (UTree.leaf8 66361 66449 66361 66373 66377 66383 66403 66413 66431 66449))))))) (UTree.node 66457 69737 (UTree.node 66457 67957 (UTree.node 66457 67213 (UTree.node 66457 66797 (UTree.node 66457 66601 (UTree.leaf8 66457 66529 66457 66463 66467 66491 66499 66509 66523 66529) (UTree.leaf8 66533 66601 66533 66541 66553 66569 66571 66587 66593 66601)) (UTree.node 66617 66797 (UTree.leaf8 66617 66713 66617 66629 66643 66653 66683 66697 66701 66713) (UTree.leaf8 66721 66797 66721 66733 66739 66749 66751 66763 66791 66797))) (UTree.node 66809 67213 (UTree.node 66809 66959 (UTree.leaf8 66809 66883 66809 66821 66841 66851 66853 66863 66877 66883) (UTree.leaf8 66889 66959 66889 66919 66923 66931 66943 66947 66949 66959)) (UTree.node 66973 67213 (UTree.leaf8 66973 67057 66973 66977 67003 67021 67033 67043 67049 67057) (UTree.node 67061 67213 (UTree.leaf8 67061 67141 67061 67073 67079 67103 67121 67129 67139 67141) (UTree.leaf8 67153 67213 67153 67157 67169 67181 67187 67189 67211 67213))))) (UTree.node 67217 67957 (UTree.node 67217 67537 (UTree.node 67217 67409 (UTree.leaf8 67217 67289 67217 67219 67231 67247 67261 67271 67273 67289) (UTree.leaf8 67307 67409 67307 67339 67343 67349 67369 67391 67399 67409)) (UTree.node 67411 67537 (UTree.leaf8 67411 67477 67411 67421 67427 67429 67433 67447 67453 67477) (UTree.leaf8 67481 67537 67481 67489 67493 67499 67511 67523 67531 67537))) (UTree.node 67547 67957 (UTree.node 67547 67733 (UTree.leaf8 67547 67607 67547 67559 67567 67577 67579 67589 67601 67607) (UTree.leaf8 67619 67733 67619 67631 67651 67679 67699 67709 67723 67733)) (UTree.node 67741 67957 (UTree.leaf8 67741 67789 67741 67751 67757 67759 67763 67777 67783 67789) (UTree.node 67801 67957 (UTree.leaf8 67801 67883 67801 67807 67819 67829 67843 67853 67867 67883) (UTree.leaf8 67891 67957 67891 67901 67927 67931 67933 67939 67943 67957)))))) (UTree.node 67961 69737 (UTree.node 67961 68821 (UTree.node 67961 68389 (UTree.node 67961 68147 (UTree.leaf8 67961 68053 67961 67967 67979 67987 67993 68023 68041 68053) (UTree.leaf8 68059 68147 68059 68071 68087 68099 68111 68113 68141 68147)) (UTree.node 68161 68389 (UTree.leaf8 68161 68239 68161 68171 68207 68209 68213 68219 68227 68239) (UTree.leaf8 68261 68389 68261 68279 68281 68311 68329 68351 68371 68389))) (UTree.node 68399 68821 (UTree.node 68399 68543 (UTree.leaf8 68399 68483 68399 68437 68443 68447 68449 68473 68477 68483) (UTree.leaf8 68489 68543 68489 68491 68501 68507 68521 68531 68539 68543)) (UTree.node 68567 68821 (UTree.leaf8 68567 68669 68567 68581 68597 68611 68633 68639 68659 68669) (UTree.node 68683 68821 (UTree.leaf8 68683 68743 68683 68687 68699 68711 68713 68729 68737 68743) (UTree.leaf8 68749 68821 68749 68767 68771 68777 68791 68813 68819 68821))))) (UTree.node 68863 69737 (UTree.node 68863 69203 (UTree.node 68863 69019 (UTree.leaf8 68863 68909 68863 68879 68881 68891 68897 68899 68903 68909) (UTree.leaf8 68917 69019 68917 68927 68947 68963 68993 69001 69011 69019)) (UTree.node 69029 69203 (UTree.leaf8 69029 69127 69029 69031 69061 69067 69073 69109 69119 69127) (UTree.leaf8 69143 69203 69143 69149 69151 69163 69191 69193 69197 69203))) (UTree.node 69221 69737 (UTree.node 69221 69401 (UTree.leaf8 69221 69313 69221 69233 69239 69247 69257 69259 69263 69313) (UTree.leaf8 69317 69401 69317 69337 69341 69371 69379 69383 69389 69401)) (UTree.node 69403 69737 (UTree.leaf8 69403 69473 69403 69427 69431 69439 69457 69463 69467 69473) (UTree.node 69481 69737 (UTree.leaf8 69481 69593 69481 69491 69493 69497 69499 69539 69557 69593) (UTree.leaf8 69623 69737 69623 69653 69661 69677 69691 69697 69709 69737)))))))
private def uSub12 : UTree := UTree.node 69739 76079 (UTree.node 69739 72859 (UTree.node 69739 71287 (UTree.node 69739 70489 (UTree.node 69739 70099 (UTree.node 69739 69911 (UTree.leaf8 69739 69827 69739 69761 69763 69767 69779 69809 69821 69827) (UTree.leaf8 69829 69911 69829 69833 69847 69857 69859 69877 69899 69911)) (UTree.node 69929 70099 (UTree.leaf8 69929 70003 69929 69931 69941 69959 69991 69997 70001 70003) (UTree.leaf8 70009 70099 70009 70019 70039 70051 70061 70067 70079 70099))) (UTree.node 70111 70489 (UTree.node 70111 70229 (UTree.leaf8 70111 70163 70111 70117 70121 70123 70139 70141 70157 70163) (UTree.leaf8 70177 70229 70177 70181 70183 70199 70201 70207 70223 70229)) (UTree.node 70237 70489 (UTree.leaf8 70237 70313 70237 70241 70249 70271 70289 70297 70309 70313) (UTree.node 70321 70489 (UTree.leaf8 70321 70423 70321 70327 70351 70373 70379 70381 70393 70423) (UTree.leaf8 70429 70489 70429 70439 70451 70457 70459 70481 70487 70489))))) (UTree.node 70501 71287 (UTree.node 70501 70877 (UTree.node 70501 70663 (UTree.leaf8 70501 70583 70501 70507 70529 70537 70549 70571 70573 70583) (UTree.leaf8 70589 70663 70589 70607 70619 70621 70627 70639 70657 70663)) (UTree.node 70667 70877 (UTree.leaf8 70667 70783 70667 70687 70709 70717 70729 70753 70769 70783) (UTree.leaf8 70793 70877 70793 70823 70841 70843 70849 70853 70867 70877))) (UTree.node 70879 71287 (UTree.node 70879 70999 (UTree.leaf8 70879 70949 70879 70891 70901 70913 70919 70921 70937 70949) (UTree.leaf8 70951 70999 70951 70957 70969 70979 70981 70991 70997 70999)) (UTree.node 71011 71287 (UTree.leaf8 71011 71119 71011 71023 71039 71059 71069 71081 71089 71119) (UTree.node 71129 71287 (UTree.leaf8 71129 71191 71129 71143 71147 71153 71161 71167 71171 71191) (UTree.leaf8 71209 71287 71209 71233 71237 71249 71257 71261 71263 71287)))))) (UTree.node 71293 72859 (UTree.node 71293 72019 (UTree.node 71293 71569 (UTree.node 71293 71413 (UTree.leaf8 71293 71347 71293 71317 71327 71329 71333 71339 71341 71347) (UTree.leaf8 71353 71413 71353 71359 71363 71387 71389 71399 71411 71413)) (UTree.node 71419 71569 (UTree.leaf8 71419 71479 71419 71429 71437 71443 71453 71471 71473 71479) (UTree.leaf8 71483 71569 71483 71503 71527 71537 71549 71551 71563 71569))) (UTree.node 71593 72019 (UTree.node 71593 71789 (UTree.leaf8 71593 71699 71593 71597 71633 71647 71663 71671 71693 71699) (UTree.leaf8 71707 71789 71707 71711 71713 71719 71741 71761 71777 71789)) (UTree.node 71807 72019 (UTree.leaf8 71807 71867 71807 71809 71821 71837 71843 71849 71861 71867) (UTree.node 71879 72019 (UTree.leaf8 71879 71941 71879 71881 71887 71899 71909 71917 71933 71941) (UTree.leaf8 71947 72019 71947 71963 71971 71983 71987 71993 71999 72019))))) (UTree.node 72031 72859 (UTree.node 72031 72353 (UTree.node 72031 72173 (UTree.leaf8 72031 72091 72031 72043 72047 72053 72073 72077 72089 72091) (UTree.leaf8 72101 72173 72101 72103 72109 72139 72161 72167 72169 72173)) (UTree.node 72211 72353 (UTree.leaf8 72211 72269 72211 72221 72223 72227 72229 72251 72253 72269) (UTree.leaf8 72271 72353 72271 72277 72287 72307 72313 72337 72341 72353))) (UTree.node 72367 72859 (UTree.node 72367 72559 (UTree.leaf8 72367 72469 72367 72379 72383 72421 72431 72461 72467 72469) (UTree.leaf8 72481 72559 72481 72493 72497 72503 72533 72547 72551 72559)) (UTree.node 72577 72859 (UTree.leaf8 72577 72661 72577 72613 72617 72623 72643 72647 72649 72661) (UTree.node 72671 72859 (UTree.leaf8 72671 72727 72671 72673 72679 72689 72701 72707 72719 72727) (UTree.leaf8 72733 72859 72733 72739 72763 72767 72797 72817 72823 72859))))))) (UTree.node 72869 76079 (UTree.node 72869 74453 (UTree.node 72869 73651 (UTree.node 72869 73181 (UTree.node 72869 72977 (UTree.leaf8 72869 72911 72869 72871 72883 72889 72893 72901 72907 72911) (UTree.leaf8 72923 72977 72923 72931 72937 72949 72953 72959 72973 72977)) (UTree.node 72997 73181 (UTree.leaf8 72997 73061 72997 73009 73013 73019 73037 73039 73043 73061) (UTree.leaf8 73063 73181 73063 73079 73091 73121 73127 73133 73141 73181))) (UTree.node 73189 73651 (UTree.node 73189 73387 (UTree.leaf8 73189 73309 73189 73237 73243 73259 73277 73291 73303 73309) (UTree.leaf8 73327 73387 73327 73331 73351 73361 73363 73369 73379 73387)) (UTree.node 73417 73651 (UTree.leaf8 73417 73483 73417 73421 73433 73453 73459 73471 73477 73483) (UTree.node 73517 73651 (UTree.leaf8 73517 73583 73517 73523 73529 73547 73553 73561 73571 73583) (UTree.leaf8 73589 73651 73589 73597 73607 73609 73613 73637 73643 73651))))) (UTree.node 73673 74453 (UTree.node 73673 74047 (UTree.node 73673 73849 (UTree.leaf8 73673 73727 73673 73679 73681 73693 73699 73709 73721 73727) (UTree.leaf8 73751 73849 73751 73757 73771 73783 73819 73823 73847 73849)) (UTree.node 73859 74047 (UTree.leaf8 73859 73943 73859 73867 73877 73883 73897 73907 73939 73943) (UTree.leaf8 73951 74047 73951 73961 73973 73999 74017 74021 74027 74047))) (UTree.node 74051 74453 (UTree.node 74051 74201 (UTree.leaf8 74051 74143 74051 74071 74077 74093 74099 74101 74131 74143) (UTree.leaf8 74149 74201 74149 74159 74161 74167 74177 74189 74197 74201)) (UTree.node 74203 74453 (UTree.leaf8 74203 74293 74203 74209 74219 74231 74257 74279 74287 74293) (UTree.node 74297 74453 (UTree.leaf8 74297 74377 74297 74311 74317 74323 74353 74357 74363 74377) (UTree.leaf8 74381 74453 74381 74383 74411 74413 74419 74441 74449 74453)))))) (UTree.node 74471 76079 (UTree.node 74471 75269 (UTree.node 74471 74821 (UTree.node 74471 74623 (UTree.leaf8 74471 74551 74471 74489 74507 74509 74521 74527 74531 74551) (UTree.leaf8 74561 74623 74561 74567 74573 74587 74597 74609 74611 74623)) (UTree.node 74653 74821 (UTree.leaf8 74653 74729 74653 74687 74699 74707 74713 74717 74719 74729) (UTree.leaf8 74731 74821 74731 74747 74759 74761 74771 74779 74797 74821))) (UTree.node 74827 75269 (UTree.node 74827 74959 (UTree.leaf8 74827 74887 74827 74831 74843 74857 74861 74869 74873 74887) (UTree.leaf8 74891 74959 74891 74897 74903 74923 74929 74933 74941 74959)) (UTree.node 75011 75269 (UTree.leaf8 75011 75083 75011 75013 75017 75029 75037 75041 75079 75083) (UTree.node 75109 75269 (UTree.leaf8 75109 75193 75109 75133 75149 75161 75167 75169 75181 75193) (UTree.leaf8 75209 75269 75209 75211 75217 75223 75227 75239 75253 75269))))) (UTree.node 75277 76079 (UTree.node 75277 75617 (UTree.node 75277 75431 (UTree.leaf8 75277 75353 75277 75289 75307 75323 75329 75337 75347 75353) (UTree.leaf8 75367 75431 75367 75377 75389 75391 75401 75403 75407 75431)) (UTree.node 75437 75617 (UTree.leaf8 75437 75539 75437 75479 75503 75511 75521 75527 75533 75539) (UTree.leaf8 75541 75617 75541 75553 75557 75571 75577 75583 75611 75617))) (UTree.node 75619 76079 (UTree.node 75619 75773 (UTree.leaf8 75619 75689 75619 75629 75641 75653 75659 75679 75683 75689) (UTree.leaf8 75703 75773 75703 75707 75709 75721 75731 75743 75767 75773)) (UTree.node 75781 76079 (UTree.leaf8 75781 75869 75781 75787 75793 75797 75821 75833 75853 75869) (UTree.node 75883 76079 (UTree.leaf8 75883 75983 75883 75913 75931 75937 75941 75967 75979 75983) (UTree.leaf8 75989 76079 75989 75991 75997 76001 76003 76031 76039 76079)))))))
private def uSub13 : UTree := UTree.node 76081 82499 (UTree.node 76081 79357 (UTree.node 76081 77681 (UTree.node 76081 76913 (UTree.node 76081 76463 (UTree.node 76081 76253 (UTree.leaf8 76081 76157 76081 76091 76099 76103 76123 76129 76147 76157) (UTree.leaf8 76159 76253 76159 76163 76207 76213 76231 76243 76249 76253)) (UTree.node 76259 76463 (UTree.leaf8 76259 76367 76259 76261 76283 76289 76303 76333 76343 76367) (UTree.leaf8 76369 76463 76369 76379 76387 76403 76421 76423 76441 76463))) (UTree.node 76471 76913 (UTree.node 76471 76631 (UTree.leaf8 76471 76537 76471 76481 76487 76493 76507 76511 76519 76537) (UTree.leaf8 76541 76631 76541 76543 76561 76579 76597 76603 76607 76631)) (UTree.node 76649 76913 (UTree.leaf8 76649 76733 76649 76651 76667 76673 76679 76697 76717 76733) (UTree.node 76753 76913 (UTree.leaf8 76753 76829 76753 76757 76771 76777 76781 76801 76819 76829) (UTree.leaf8 76831 76913 76831 76837 76847 76871 76873 76883 76907 76913))))) (UTree.node 76919 77681 (UTree.node 76919 77269 (UTree.node 76919 77101 (UTree.leaf8 76919 77017 76919 76943 76949 76961 76963 76991 77003 77017) (UTree.leaf8 77023 77101 77023 77029 77041 77047 77069 77081 77093 77101)) (UTree.node 77137 77269 (UTree.leaf8 77137 77213 77137 77141 77153 77167 77171 77191 77201 77213) (UTree.leaf8 77237 77269 77237 77239 77243 77249 77261 77263 77267 77269))) (UTree.node 77279 77681 (UTree.node 77279 77471 (UTree.leaf8 77279 77359 77279 77291 77317 77323 77339 77347 77351 77359) (UTree.leaf8 77369 77471 77369 77377 77383 77417 77419 77431 77447 77471)) (UTree.node 77477 77681 (UTree.leaf8 77477 77527 77477 77479 77489 77491 77509 77513 77521 77527) (UTree.node 77543 77681 (UTree.leaf8 77543 77587 77543 77549 77551 77557 77563 77569 77573 77587) (UTree.leaf8 77591 77681 77591 77611 77617 77621 77641 77647 77659 77681)))))) (UTree.node 77687 79357 (UTree.node 77687 78517 (UTree.node 77687 78031 (UTree.node 77687 77813 (UTree.leaf8 77687 77731 77687 77689 77699 77711 77713 77719 77723 77731) (UTree.leaf8 77743 77813 77743 77747 77761 77773 77783 77797 77801 77813)) (UTree.node 77839 78031 (UTree.leaf8 77839 77933 77839 77849 77863 77867 77893 77899 77929 77933) (UTree.leaf8 77951 78031 77951 77969 77977 77983 77999 78007 78017 78031))) (UTree.node 78041 78517 (UTree.node 78041 78203 (UTree.leaf8 78041 78139 78041 78049 78059 78079 78101 78121 78137 78139) (UTree.leaf8 78157 78203 78157 78163 78167 78173 78179 78191 78193 78203)) (UTree.node 78229 78517 (UTree.leaf8 78229 78307 78229 78233 78241 78259 78277 78283 78301 78307) (UTree.node 78311 78517 (UTree.leaf8 78311 78437 78311 78317 78341 78347 78367 78401 78427 78437) (UTree.leaf8 78439 78517 78439 78467 78479 78487 78497 78509 78511 78517))))) (UTree.node 78539 79357 (UTree.node 78539 78887 (UTree.node 78539 78707 (UTree.leaf8 78539 78593 78539 78541 78553 78569 78571 78577 78583 78593) (UTree.leaf8 78607 78707 78607 78623 78643 78649 78653 78691 78697 78707)) (UTree.node 78713 78887 (UTree.leaf8 78713 78797 78713 78721 78737 78779 78781 78787 78791 78797) (UTree.leaf8 78803 78887 78803 78809 78823 78839 78853 78857 78877 78887))) (UTree.node 78889 79357 (UTree.node 78889 79111 (UTree.leaf8 78889 78979 78889 78893 78901 78919 78929 78941 78977 78979) (UTree.leaf8 78989 79111 78989 79031 79039 79043 79063 79087 79103 79111)) (UTree.node 79133 79357 (UTree.leaf8 79133 79187 79133 79139 79147 79151 79153 79159 79181 79187) (UTree.node 79193 79357 (UTree.leaf8 79193 79279 79193 79201 79229 79231 79241 79259 79273 79279) (UTree.leaf8 79283 79357 79283 79301 79309 79319 79333 79337 79349 79357))))))) (UTree.node 79367 82499 (UTree.node 79367 80929 (UTree.node 79367 80167 (UTree.node 79367 79697 (UTree.node 79367 79559 (UTree.leaf8 79367 79427 79367 79379 79393 79397 79399 79411 79423 79427) (UTree.leaf8 79433 79559 79433 79451 79481 79493 79531 79537 79549 79559)) (UTree.node 79561 79697 (UTree.leaf8 79561 79627 79561 79579 79589 79601 79609 79613 79621 79627) (UTree.leaf8 79631 79697 79631 79633 79657 79669 79687 79691 79693 79697))) (UTree.node 79699 80167 (UTree.node 79699 79873 (UTree.leaf8 79699 79817 79699 79757 79769 79777 79801 79811 79813 79817) (UTree.leaf8 79823 79873 79823 79829 79841 79843 79847 79861 79867 79873)) (UTree.node 79889 80167 (UTree.leaf8 79889 79973 79889 79901 79903 79907 79939 79943 79967 79973) (UTree.node 79979 80167 (UTree.leaf8 79979 80071 79979 79987 79997 79999 80021 80039 80051 80071) (UTree.leaf8 80077 80167 80077 80107 80111 80141 80147 80149 80153 80167))))) (UTree.node 80173 80929 (UTree.node 80173 80527 (UTree.node 80173 80317 (UTree.leaf8 80173 80233 80173 80177 80191 80207 80209 80221 80231 80233) (UTree.leaf8 80239 80317 80239 80251 80263 80273 80279 80287 80309 80317)) (UTree.node 80329 80527 (UTree.leaf8 80329 80429 80329 80341 80347 80363 80369 80387 80407 80429) (UTree.leaf8 80447 80527 80447 80449 80471 80473 80489 80491 80513 80527))) (UTree.node 80537 80929 (UTree.node 80537 80683 (UTree.leaf8 80537 80627 80537 80557 80567 80599 80603 80611 80621 80627) (UTree.leaf8 80629 80683 80629 80651 80657 80669 80671 80677 80681 80683)) (UTree.node 80687 80929 (UTree.leaf8 80687 80777 80687 80701 80713 80737 80747 80749 80761 80777) (UTree.node 80779 80929 (UTree.leaf8 80779 80833 80779 80783 80789 80803 80809 80819 80831 80833) (UTree.leaf8 80849 80929 80849 80863 80897 80909 80911 80917 80923 80929)))))) (UTree.node 80933 82499 (UTree.node 80933 81707 (UTree.node 80933 81281 (UTree.node 80933 81077 (UTree.leaf8 80933 81019 80933 80953 80963 80989 81001 81013 81017 81019) (UTree.leaf8 81023 81077 81023 81031 81041 81043 81047 81049 81071 81077)) (UTree.node 81083 81281 (UTree.leaf8 81083 81173 81083 81097 81101 81119 81131 81157 81163 81173) (UTree.leaf8 81181 81281 81181 81197 81199 81203 81223 81233 81239 81281))) (UTree.node 81283 81707 (UTree.node 81283 81457 (UTree.leaf8 81283 81353 81283 81293 81299 81307 81331 81343 81349 81353) (UTree.leaf8 81359 81457 81359 81371 81373 81401 81409 81421 81439 81457)) (UTree.node 81463 81707 (UTree.leaf8 81463 81553 81463 81509 81517 81527 81533 81547 81551 81553) (UTree.node 81559 81707 (UTree.leaf8 81559 81647 81559 81563 81569 81611 81619 81629 81637 81647) (UTree.leaf8 81649 81707 81649 81667 81671 81677 81689 81701 81703 81707))))) (UTree.node 81727 82499 (UTree.node 81727 82039 (UTree.node 81727 81919 (UTree.leaf8 81727 81817 81727 81737 81749 81761 81769 81773 81799 81817) (UTree.leaf8 81839 81919 81839 81847 81853 81869 81883 81899 81901 81919)) (UTree.node 81929 82039 (UTree.leaf8 81929 81973 81929 81931 81937 81943 81953 81967 81971 81973) (UTree.leaf8 82003 82039 82003 82007 82009 82013 82021 82031 82037 82039))) (UTree.node 82051 82499 (UTree.node 82051 82223 (UTree.leaf8 82051 82163 82051 82067 82073 82129 82139 82141 82153 82163) (UTree.leaf8 82171 82223 82171 82183 82189 82193 82207 82217 82219 82223)) (UTree.node 82231 82499 (UTree.leaf8 82231 82307 82231 82237 82241 82261 82267 82279 82301 82307) (UTree.node 82339 82499 (UTree.leaf8 82339 82421 82339 82349 82351 82361 82373 82387 82393 82421) (UTree.leaf8 82457 82499 82457 82463 82469 82471 82483 82487 82493 82499)))))))
private def uSub14 : UTree := UTree.node 82507 89213 (UTree.node 82507 85843 (UTree.node 82507 84211 (UTree.node 82507 83357 (UTree.node 82507 82847 (UTree.node 82507 82657 (UTree.leaf8 82507 82571 82507 82529 82531 82549 82559 82561 82567 82571) (UTree.leaf8 82591 82657 82591 82601 82609 82613 82619 82633 82651 82657)) (UTree.node 82699 82847 (UTree.leaf8 82699 82763 82699 82721 82723 82727 82729 82757 82759 82763) (UTree.leaf8 82781 82847 82781 82787 82793 82799 82811 82813 82837 82847))) (UTree.node 82883 83357 (UTree.node 82883 83071 (UTree.leaf8 82883 82981 82883 82889 82891 82903 82913 82939 82963 82981) (UTree.leaf8 82997 83071 82997 83003 83009 83023 83047 83059 83063 83071)) (UTree.node 83077 83357 (UTree.leaf8 83077 83203 83077 83089 83093 83101 83117 83137 83177 83203) (UTree.node 83207 83357 (UTree.leaf8 83207 83257 83207 83219 83221 83227 83231 83233 83243 83257) (UTree.leaf8 83267 83357 83267 83269 83273 83299 83311 83339 83341 83357))))) (UTree.node 83383 84211 (UTree.node 83383 83717 (UTree.node 83383 83537 (UTree.leaf8 83383 83431 83383 83389 83399 83401 83407 83417 83423 83431) (UTree.leaf8 83437 83537 83437 83443 83449 83459 83471 83477 83497 83537)) (UTree.node 83557 83717 (UTree.leaf8 83557 83617 83557 83561 83563 83579 83591 83597 83609 83617) (UTree.leaf8 83621 83717 83621 83639 83641 83653 83663 83689 83701 83717))) (UTree.node 83719 84211 (UTree.node 83719 83921 (UTree.leaf8 83719 83833 83719 83737 83761 83773 83777 83791 83813 83833) (UTree.leaf8 83843 83921 83843 83857 83869 83873 83891 83903 83911 83921)) (UTree.node 83933 84211 (UTree.leaf8 83933 84047 83933 83939 83969 83983 83987 84011 84017 84047) (UTree.node 84053 84211 (UTree.leaf8 84053 84131 84053 84059 84061 84067 84089 84121 84127 84131) (UTree.leaf8 84137 84211 84137 84143 84163 84179 84181 84191 84199 84211)))))) (UTree.node 84221 85843 (UTree.node 84221 85037 (UTree.node 84221 84523 (UTree.node 84221 84391 (UTree.leaf8 84221 84307 84221 84223 84229 84239 84247 84263 84299 84307) (UTree.leaf8 84313 84391 84313 84317 84319 84347 84349 84377 84389 84391)) (UTree.node 84401 84523 (UTree.leaf8 84401 84457 84401 84407 84421 84431 84437 84443 84449 84457) (UTree.leaf8 84463 84523 84463 84467 84481 84499 84503 84509 84521 84523))) (UTree.node 84533 85037 (UTree.node 84533 84731 (UTree.leaf8 84533 84653 84533 84551 84559 84589 84629 84631 84649 84653) (UTree.leaf8 84659 84731 84659 84673 84691 84697 84701 84713 84719 84731)) (UTree.node 84737 85037 (UTree.leaf8 84737 84827 84737 84751 84761 84787 84793 84809 84811 84827) (UTree.node 84857 85037 (UTree.leaf8 84857 84961 84857 84859 84869 84871 84913 84919 84947 84961) (UTree.leaf8 84967 85037 84967 84977 84979 84991 85009 85021 85027 85037))))) (UTree.node 85049 85843 (UTree.node 85049 85411 (UTree.node 85049 85213 (UTree.leaf8 85049 85109 85049 85061 85081 85087 85091 85093 85103 85109) (UTree.leaf8 85121 85213 85121 85133 85147 85159 85193 85199 85201 85213)) (UTree.node 85223 85411 (UTree.leaf8 85223 85303 85223 85229 85237 85243 85247 85259 85297 85303) (UTree.leaf8 85313 85411 85313 85331 85333 85361 85363 85369 85381 85411))) (UTree.node 85427 85843 (UTree.node 85427 85597 (UTree.leaf8 85427 85487 85427 85429 85439 85447 85451 85453 85469 85487) (UTree.leaf8 85513 85597 85513 85517 85523 85531 85549 85571 85577 85597)) (UTree.node 85601 85843 (UTree.leaf8 85601 85661 85601 85607 85619 85621 85627 85639 85643 85661) (UTree.node 85667 85843 (UTree.leaf8 85667 85751 85667 85669 85691 85703 85711 85717 85733 85751) (UTree.leaf8 85781 85843 85781 85793 85817 85819 85829 85831 85837 85843))))))) (UTree.node 85847 89213 (UTree.node 85847 87539 (UTree.node 85847 86689 (UTree.node 85847 86249 (UTree.node 85847 86083 (UTree.leaf8 85847 85991 85847 85853 85889 85903 85909 85931 85933 85991) (UTree.leaf8 85999 86083 85999 86011 86017 86027 86029 86069 86077 86083)) (UTree.node 86111 86249 (UTree.leaf8 86111 86171 86111 86113 86117 86131 86137 86143 86161 86171) (UTree.leaf8 86179 86249 86179 86183 86197 86201 86209 86239 86243 86249))) (UTree.node 86257 86689 (UTree.node 86257 86381 (UTree.leaf8 86257 86311 86257 86263 86269 86287 86291 86293 86297 86311) (UTree.leaf8 86323 86381 86323 86341 86351 86353 86357 86369 86371 86381)) (UTree.node 86389 86689 (UTree.leaf8 86389 86467 86389 86399 86413 86423 86441 86453 86461 86467) (UTree.node 86477 86689 (UTree.leaf8 86477 86561 86477 86491 86501 86509 86531 86533 86539 86561) (UTree.leaf8 86573 86689 86573 86579 86587 86599 86627 86629 86677 86689))))) (UTree.node 86693 87539 (UTree.node 86693 87083 (UTree.node 86693 86869 (UTree.leaf8 86693 86771 86693 86711 86719 86729 86743 86753 86767 86771) (UTree.leaf8 86783 86869 86783 86813 86837 86843 86851 86857 86861 86869)) (UTree.node 86923 87083 (UTree.leaf8 86923 86981 86923 86927 86929 86939 86951 86959 86969 86981) (UTree.leaf8 86993 87083 86993 87011 87013 87037 87041 87049 87071 87083))) (UTree.node 87103 87539 (UTree.node 87103 87257 (UTree.leaf8 87103 87179 87103 87107 87119 87121 87133 87149 87151 87179) (UTree.leaf8 87181 87257 87181 87187 87211 87221 87223 87251 87253 87257)) (UTree.node 87277 87539 (UTree.leaf8 87277 87337 87277 87281 87293 87299 87313 87317 87323 87337) (UTree.node 87359 87539 (UTree.leaf8 87359 87443 87359 87383 87403 87407 87421 87427 87433 87443) (UTree.leaf8 87473 87539 87473 87481 87491 87509 87511 87517 87523 87539)))))) (UTree.node 87541 89213 (UTree.node 87541 88397 (UTree.node 87541 87833 (UTree.node 87541 87671 (UTree.leaf8 87541 87589 87541 87547 87553 87557 87559 87583 87587 87589) (UTree.leaf8 87613 87671 87613 87623 87629 87631 87641 87643 87649 87671)) (UTree.node 87679 87833 (UTree.leaf8 87679 87739 87679 87683 87691 87697 87701 87719 87721 87739) (UTree.leaf8 87743 87833 87743 87751 87767 87793 87797 87803 87811 87833))) (UTree.node 87853 88397 (UTree.node 87853 88003 (UTree.leaf8 87853 87931 87853 87869 87877 87881 87887 87911 87917 87931) (UTree.leaf8 87943 88003 87943 87959 87961 87973 87977 87991 88001 88003)) (UTree.node 88007 88397 (UTree.leaf8 88007 88129 88007 88019 88037 88069 88079 88093 88117 88129) (UTree.node 88169 88397 (UTree.leaf8 88169 88261 88169 88177 88211 88223 88237 88241 88259 88261) (UTree.leaf8 88289 88397 88289 88301 88321 88327 88337 88339 88379 88397))))) (UTree.node 88411 89213 (UTree.node 88411 88807 (UTree.node 88411 88643 (UTree.leaf8 88411 88499 88411 88423 88427 88463 88469 88471 88493 88499) (UTree.leaf8 88513 88643 88513 88523 88547 88589 88591 88607 88609 88643)) (UTree.node 88651 88807 (UTree.leaf8 88651 88729 88651 88657 88661 88663 88667 88681 88721 88729) (UTree.leaf8 88741 88807 88741 88747 88771 88789 88793 88799 88801 88807))) (UTree.node 88811 89213 (UTree.node 88811 88969 (UTree.leaf8 88811 88867 88811 88813 88817 88819 88843 88853 88861 88867) (UTree.leaf8 88873 88969 88873 88883 88897 88903 88919 88937 88951 88969)) (UTree.node 88993 89213 (UTree.leaf8 88993 89051 88993 88997 89003 89009 89017 89021 89041 89051) (UTree.node 89057 89213 (UTree.leaf8 89057 89113 89057 89069 89071 89083 89087 89101 89107 89113) (UTree.leaf8 89119 89213 89119 89123 89137 89153 89189 89203 89209 89213)))))))
private def uSub15 : UTree := UTree.node 89227 95429 (UTree.node 89227 92369 (UTree.node 89227 90679 (UTree.node 89227 89909 (UTree.node 89227 89563 (UTree.node 89227 89399 (UTree.leaf8 89227 89303 89227 89231 89237 89261 89269 89273 89293 89303) (UTree.leaf8 89317 89399 89317 89329 89363 89371 89381 89387 89393 89399)) (UTree.node 89413 89563 (UTree.leaf8 89413 89491 89413 89417 89431 89443 89449 89459 89477 89491) (UTree.leaf8 89501 89563 89501 89513 89519 89521 89527 89533 89561 89563))) (UTree.node 89567 89909 (UTree.node 89567 89753 (UTree.leaf8 89567 89633 89567 89591 89597 89599 89603 89611 89627 89633) (UTree.leaf8 89653 89753 89653 89657 89659 89669 89671 89681 89689 89753)) (UTree.node 89759 89909 (UTree.leaf8 89759 89821 89759 89767 89779 89783 89797 89809 89819 89821) (UTree.leaf8 89833 89909 89833 89839 89849 89867 89891 89897 89899 89909)))) (UTree.node 89917 90679 (UTree.node 89917 90203 (UTree.node 89917 90053 (UTree.leaf8 89917 89989 89917 89923 89939 89959 89963 89977 89983 89989) (UTree.leaf8 90001 90053 90001 90007 90011 90017 90019 90023 90031 90053)) (UTree.node 90059 90203 (UTree.leaf8 90059 90127 90059 90067 90071 90073 90089 90107 90121 90127) (UTree.leaf8 90149 90203 90149 90163 90173 90187 90191 90197 90199 90203))) (UTree.node 90217 90679 (UTree.node 90217 90401 (UTree.leaf8 90217 90289 90217 90227 90239 90247 90263 90271 90281 90289) (UTree.leaf8 90313 90401 90313 90353 90359 90371 90373 90379 90397 90401)) (UTree.node 90403 90679 (UTree.leaf8 90403 90499 90403 90407 90437 90439 90469 90473 90481 90499) (UTree.node 90511 90679 (UTree.leaf8 90511 90599 90511 90523 90527 90529 90533 90547 90583 90599) (UTree.leaf8 90617 90679 90617 90619 90631 90641 90647 90659 90677 90679)))))) (UTree.node 90697 92369 (UTree.node 90697 91513 (UTree.node 90697 91099 (UTree.node 90697 90901 (UTree.leaf8 90697 90803 90697 90703 90709 90731 90749 90787 90793 90803) (UTree.leaf8 90821 90901 90821 90823 90833 90841 90847 90863 90887 90901)) (UTree.node 90907 91099 (UTree.leaf8 90907 90989 90907 90911 90917 90931 90947 90971 90977 90989) (UTree.leaf8 90997 91099 90997 91009 91019 91033 91079 91081 91097 91099))) (UTree.node 91121 91513 (UTree.node 91121 91249 (UTree.leaf8 91121 91159 91121 91127 91129 91139 91141 91151 91153 91159) (UTree.leaf8 91163 91249 91163 91183 91193 91199 91229 91237 91243 91249)) (UTree.node 91253 91513 (UTree.leaf8 91253 91367 91253 91283 91291 91297 91303 91309 91331 91367) (UTree.node 91369 91513 (UTree.leaf8 91369 91423 91369 91373 91381 91387 91393 91397 91411 91423) (UTree.leaf8 91433 91513 91433 91453 91457 91459 91463 91493 91499 91513))))) (UTree.node 91529 92369 (UTree.node 91529 91943 (UTree.node 91529 91753 (UTree.leaf8 91529 91621 91529 91541 91571 91573 91577 91583 91591 91621) (UTree.leaf8 91631 91753 91631 91639 91673 91691 91703 91711 91733 91753)) (UTree.node 91757 91943 (UTree.leaf8 91757 91823 91757 91771 91781 91801 91807 91811 91813 91823) (UTree.leaf8 91837 91943 91837 91841 91867 91873 91909 91921 91939 91943))) (UTree.node 91951 92369 (UTree.node 91951 92119 (UTree.leaf8 91951 92009 91951 91957 91961 91967 91969 91997 92003 92009) (UTree.leaf8 92033 92119 92033 92041 92051 92077 92083 92107 92111 92119)) (UTree.node 92143 92369 (UTree.leaf8 92143 92219 92143 92153 92173 92177 92179 92189 92203 92219) (UTree.node 92221 92369 (UTree.leaf8 92221 92297 92221 92227 92233 92237 92243 92251 92269 92297) (UTree.leaf8 92311 92369 92311 92317 92333 92347 92353 92357 92363 92369))))))) (UTree.node 92377 95429 (UTree.node 92377 93889 (UTree.node 92377 93001 (UTree.node 92377 92683 (UTree.node 92377 92507 (UTree.leaf8 92377 92419 92377 92381 92383 92387 92399 92401 92413 92419) (UTree.leaf8 92431 92507 92431 92459 92461 92467 92479 92489 92503 92507)) (UTree.node 92551 92683 (UTree.leaf8 92551 92627 92551 92557 92567 92569 92581 92593 92623 92627) (UTree.leaf8 92639 92683 92639 92641 92647 92657 92669 92671 92681 92683))) (UTree.node 92693 93001 (UTree.node 92693 92831 (UTree.leaf8 92693 92761 92693 92699 92707 92717 92723 92737 92753 92761) (UTree.leaf8 92767 92831 92767 92779 92789 92791 92801 92809 92821 92831)) (UTree.node 92849 93001 (UTree.leaf8 92849 92921 92849 92857 92861 92863 92867 92893 92899 92921) (UTree.leaf8 92927 93001 92927 92941 92951 92957 92959 92987 92993 93001)))) (UTree.node 93047 93889 (UTree.node 93047 93337 (UTree.node 93047 93187 (UTree.leaf8 93047 93103 93047 93053 93059 93077 93083 93089 93097 93103) (UTree.leaf8 93113 93187 93113 93131 93133 93139 93151 93169 93179 93187)) (UTree.node 93199 93337 (UTree.leaf8 93199 93263 93199 93229 93239 93241 93251 93253 93257 93263) (UTree.leaf8 93281 93337 93281 93283 93287 93307 93319 93323 93329 93337))) (UTree.node 93371 93889 (UTree.node 93371 93529 (UTree.leaf8 93371 93479 93371 93377 93383 93407 93419 93427 93463 93479) (UTree.leaf8 93481 93529 93481 93487 93491 93493 93497 93503 93523 93529)) (UTree.node 93553 93889 (UTree.leaf8 93553 93629 93553 93557 93559 93563 93581 93601 93607 93629) (UTree.node 93637 93889 (UTree.leaf8 93637 93763 93637 93683 93701 93703 93719 93739 93761 93763) (UTree.leaf8 93787 93889 93787 93809 93811 93827 93851 93871 93887 93889)))))) (UTree.node 93893 95429 (UTree.node 93893 94651 (UTree.node 93893 94229 (UTree.node 93893 94033 (UTree.leaf8 93893 93949 93893 93901 93911 93913 93923 93937 93941 93949) (UTree.leaf8 93967 94033 93967 93971 93979 93983 93997 94007 94009 94033)) (UTree.node 94049 94229 (UTree.leaf8 94049 94117 94049 94057 94063 94079 94099 94109 94111 94117) (UTree.leaf8 94121 94229 94121 94151 94153 94169 94201 94207 94219 94229))) (UTree.node 94253 94651 (UTree.node 94253 94421 (UTree.leaf8 94253 94327 94253 94261 94273 94291 94307 94309 94321 94327) (UTree.leaf8 94331 94421 94331 94343 94349 94351 94379 94397 94399 94421)) (UTree.node 94427 94651 (UTree.leaf8 94427 94483 94427 94433 94439 94441 94447 94463 94477 94483) (UTree.node 94513 94651 (UTree.leaf8 94513 94561 94513 94529 94531 94541 94543 94547 94559 94561) (UTree.leaf8 94573 94651 94573 94583 94597 94603 94613 94621 94649 94651))))) (UTree.node 94687 95429 (UTree.node 94687 95027 (UTree.node 94687 94841 (UTree.leaf8 94687 94777 94687 94693 94709 94723 94727 94747 94771 94777) (UTree.leaf8 94781 94841 94781 94789 94793 94811 94819 94823 94837 94841)) (UTree.node 94847 95027 (UTree.leaf8 94847 94949 94847 94849 94873 94889 94903 94907 94933 94949) (UTree.leaf8 94951 95027 94951 94961 94993 94999 95003 95009 95021 95027))) (UTree.node 95063 95429 (UTree.node 95063 95203 (UTree.leaf8 95063 95107 95063 95071 95083 95087 95089 95093 95101 95107) (UTree.leaf8 95111 95203 95111 95131 95143 95153 95177 95189 95191 95203)) (UTree.node 95213 95429 (UTree.leaf8 95213 95267 95213 95219 95231 95233 95239 95257 95261 95267) (UTree.node 95273 95429 (UTree.leaf8 95273 95369 95273 95279 95287 95311 95317 95327 95339 95369) (UTree.leafL 95383 95429 [95383, 95393, 95401, 95413, 95419, 95429])))))))
private def uTree95430 : UTree := UTree.node 3 95429 (UTree.node 3 44273 (UTree.node 3 20399 (UTree.node 3 9319 (uSub0) (uSub1)) (UTree.node 9323 20399 (uSub2) (uSub3))) (UTree.node 20407 44273 (UTree.node 20407 32233 (uSub4) (uSub5)) (UTree.node 32237 44273 (uSub6) (uSub7)))) (UTree.node 44279 95429 (UTree.node 44279 69737 (UTree.node 44279 56813 (uSub8) (uSub9)) (UTree.node 56821 69737 (uSub10) (uSub11))) (UTree.node 69739 95429 (UTree.node 69739 82499 (uSub12) (uSub13)) (UTree.node 82507 95429 (uSub14) (uSub15))))

private theorem uTree95430_ok : checkUTree 1 uTree95430 95429 = true := rfl

private theorem uTree95430_spec :
    (∀ x ∈ uTree95430.toList, 3 ≤ x ∧ x ≤ 95429 ∧ x % 2 = 1 ∧ x.Prime) ∧
    uTree95430.toList.Nodup ∧
    (∀ m, 3 ≤ m → m ≤ 95430 → m % 2 = 1 → m.Prime → m ∈ uTree95430.toList) ∧
    TreeBounded uTree95430 := by
  obtain ⟨_, _, _, _, hall, hnd, hcov, hbd⟩ :=
    checkUTree_sound uTree95430 1 95429 (by decide) (by decide) uTree95430_ok
  refine ⟨?_, hnd, ?_, hbd⟩
  · intro x hx
    obtain ⟨h1, _, h2, h3, h4⟩ := hall x hx
    exact ⟨by omega, h2, h3, h4⟩
  · intro m hm1 hm2 hmodd hmpr
    have hmle : m ≤ 95429 := by omega
    exact hcov m (by omega) hmle hmodd hmpr

/-! ### Counting engine (`countLe` for `k ≥ 435` and `countLeSmall` for `k < 435`) -/

private def addHit (k2 p acc : Nat) : Nat :=
  let q := Nat.sub k2 p
  if Nat.beq (Nat.gcd q P433) 1 then
    let r := Nat.mod (Nat.mul p q) k2
    if isPrimeOdd r then Nat.add acc 1 else acc
  else acc

private def addHitLe (k k2 p acc : Nat) : Nat :=
  if Nat.ble p k then addHit k2 p acc else acc

private def countListAll (k2 : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => countListAll k2 ps (addHit k2 p acc)

private def countListLe (k k2 : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => countListLe k k2 ps (addHitLe k k2 p acc)

private def countAll (k2 : Nat) : UTree → Nat
  | UTree.leaf8 _ _ p0 p1 p2 p3 p4 p5 p6 p7 =>
    addHit k2 p7 (addHit k2 p6 (addHit k2 p5 (addHit k2 p4
      (addHit k2 p3 (addHit k2 p2 (addHit k2 p1 (addHit k2 p0 0)))))))
  | UTree.leafL _ _ ps => countListAll k2 ps 0
  | UTree.node _ _ l r => Nat.add (countAll k2 l) (countAll k2 r)

private def countLe (k k2 : Nat) : UTree → Nat
  | UTree.leaf8 mn mx p0 p1 p2 p3 p4 p5 p6 p7 =>
    if Nat.ble mx k then
      addHit k2 p7 (addHit k2 p6 (addHit k2 p5 (addHit k2 p4
        (addHit k2 p3 (addHit k2 p2 (addHit k2 p1 (addHit k2 p0 0)))))))
    else if Nat.ble mn k then
      addHitLe k k2 p7 (addHitLe k k2 p6 (addHitLe k k2 p5 (addHitLe k k2 p4
        (addHitLe k k2 p3 (addHitLe k k2 p2 (addHitLe k k2 p1 (addHitLe k k2 p0 0)))))))
    else 0
  | UTree.leafL mn mx ps =>
    if Nat.ble mx k then countListAll k2 ps 0
    else if Nat.ble mn k then countListLe k k2 ps 0
    else 0
  | UTree.node mn mx l r =>
    if Nat.ble mx k then Nat.add (countAll k2 l) (countAll k2 r)
    else if Nat.ble mn k then Nat.add (countLe k k2 l) (countLe k k2 r)
    else 0

-- Small-k version (uses `isPrimeOdd q` for `q` as well as `r`, used only for the 31 rows with `k < 435`)
private def addHitSmall (k k2 p acc : Nat) : Nat :=
  if Nat.ble p k then
    let q := Nat.sub k2 p
    if isPrimeOdd q then
      let r := Nat.mod (Nat.mul p q) k2
      if isPrimeOdd r then Nat.add acc 1 else acc
    else acc
  else acc

private def countListSmall (k k2 : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => countListSmall k k2 ps (addHitSmall k k2 p acc)

private def countLeSmall (k k2 : Nat) : UTree → Nat
  | UTree.leaf8 mn _ p0 p1 p2 p3 p4 p5 p6 p7 =>
    if Nat.ble mn k then
      addHitSmall k k2 p7 (addHitSmall k k2 p6 (addHitSmall k k2 p5 (addHitSmall k k2 p4
        (addHitSmall k k2 p3 (addHitSmall k k2 p2 (addHitSmall k k2 p1 (addHitSmall k k2 p0 0)))))))
    else 0
  | UTree.leafL mn _ ps =>
    if Nat.ble mn k then countListSmall k k2 ps 0 else 0
  | UTree.node mn _ l r =>
    if Nat.ble mn k then Nat.add (countLeSmall k k2 l) (countLeSmall k k2 r) else 0

/-! ### Exact equivalence between `countLe`/`countLeSmall` and `OMA.S_oeis_a350400.b k` -/

private def matchPred (k p : Nat) : Prop :=
  p.Prime ∧ (2 * k - p).Prime ∧ (p * (2 * k - p) % (2 * k)).Prime

private lemma not_matchPred_of_even (k p : Nat) (heven : p % 2 = 0) : ¬ matchPred k p := by
  intro ⟨hp, hq, hr⟩
  have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero heven
  have hp2 : p = 2 := (hp.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by decide) |>.symm
  subst hp2
  have hqeven : 2 ∣ (2 * k - 2) := by
    have : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [this]; exact dvd_mul_right 2 _
  have hq2 : 2 * k - 2 = 2 := (hq.eq_one_or_self_of_dvd 2 hqeven).resolve_left (by decide) |>.symm
  have hk2 : k = 2 := by omega
  subst hk2
  norm_num at hr

private lemma qr_odd_and_bound (k p : Nat) (hk : k ≤ 95430) (hpk : p ≤ k) (hpodd : p % 2 = 1) :
    (2 * k - p) % 2 = 1 ∧ 2 * k - p ≤ 190860 ∧
    (p * (2 * k - p) % (2 * k)) % 2 = 1 ∧ p * (2 * k - p) % (2 * k) ≤ 190860 := by
  have hqodd : (2 * k - p) % 2 = 1 := by omega
  have hqhi : 2 * k - p ≤ 190860 := by omega
  have hprod_odd : (p * (2 * k - p)) % 2 = 1 := by
    rw [Nat.mul_mod, hpodd, hqodd]
  have hdiv := Nat.div_add_mod (p * (2 * k - p)) (2 * k)
  have hev : (2 * k * (p * (2 * k - p) / (2 * k))) % 2 = 0 := by
    rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
  have hrodd : (p * (2 * k - p) % (2 * k)) % 2 = 1 := by omega
  have hrhi : p * (2 * k - p) % (2 * k) ≤ 190860 := by
    have hkpos : 0 < 2 * k := by omega
    have := Nat.mod_lt (p * (2 * k - p)) hkpos
    omega
  exact ⟨hqodd, hqhi, hrodd, hrhi⟩

private lemma addHit_eq (k p acc : Nat) (hk435 : 435 ≤ k) (hkhi : k ≤ 95430)
    (hpk : p ≤ k) (hpodd : p % 2 = 1) (hppr : p.Prime) :
    addHit (2 * k) p acc = acc + if matchPred k p then 1 else 0 := by
  obtain ⟨hqodd, hqhi, hrodd, hrhi⟩ := qr_odd_and_bound k p hkhi hpk hpodd
  have hqlo : 435 ≤ 2 * k - p := by omega
  have hq_iff := P433_prime_iff (2 * k - p) hqlo hqhi hqodd
  have hr_iff := isPrimeOdd_iff (p * (2 * k - p) % (2 * k)) hrhi hrodd
  unfold addHit
  simp only [nat_sub_eq, nat_mul_eq, nat_mod_eq, nat_add_eq]
  by_cases hq : (2 * k - p).Prime
  · have hq' : Nat.beq (Nat.gcd (2 * k - p) P433) 1 = true := hq_iff.mpr hq
    rw [hq', if_pos rfl]
    by_cases hr : (p * (2 * k - p) % (2 * k)).Prime
    · have hr' : isPrimeOdd (p * (2 * k - p) % (2 * k)) = true := hr_iff.mpr hr
      rw [hr', if_pos rfl, if_pos ⟨hppr, hq, hr⟩]
    · have hr' : isPrimeOdd (p * (2 * k - p) % (2 * k)) = false :=
        Bool.eq_false_iff.mpr (fun h => hr (hr_iff.mp h))
      rw [hr', if_neg Bool.false_ne_true, if_neg (fun h => hr h.2.2), Nat.add_zero]
  · have hq' : Nat.beq (Nat.gcd (2 * k - p) P433) 1 = false :=
      Bool.eq_false_iff.mpr (fun h => hq (hq_iff.mp h))
    rw [hq', if_neg Bool.false_ne_true, if_neg (fun h => hq h.2.1), Nat.add_zero]

private lemma addHitLe_eq (k p acc : Nat) (hk435 : 435 ≤ k) (hkhi : k ≤ 95430)
    (hpodd : p % 2 = 1) (hppr : p.Prime) :
    addHitLe k (2 * k) p acc = acc + if p ≤ k ∧ matchPred k p then 1 else 0 := by
  unfold addHitLe
  by_cases hpk : p ≤ k
  · rw [if_pos ((nat_ble_true p k).mpr hpk), addHit_eq k p acc hk435 hkhi hpk hpodd hppr]
    by_cases hm : matchPred k p
    · simp [hpk, hm]
    · simp [hpk, hm]
  · rw [if_neg (fun h => hpk ((nat_ble_true p k).mp h))]
    simp [hpk]

private lemma addHitSmall_eq (k p acc : Nat) (hkhi : k ≤ 95430)
    (hpodd : p % 2 = 1) (hppr : p.Prime) :
    addHitSmall k (2 * k) p acc = acc + if p ≤ k ∧ matchPred k p then 1 else 0 := by
  unfold addHitSmall
  by_cases hpk : p ≤ k
  · rw [if_pos ((nat_ble_true p k).mpr hpk)]
    obtain ⟨hqodd, hqhi, hrodd, hrhi⟩ := qr_odd_and_bound k p hkhi hpk hpodd
    have hq_iff := isPrimeOdd_iff (2 * k - p) hqhi hqodd
    have hr_iff := isPrimeOdd_iff (p * (2 * k - p) % (2 * k)) hrhi hrodd
    simp only [nat_sub_eq, nat_mul_eq, nat_mod_eq, nat_add_eq]
    by_cases hq : (2 * k - p).Prime
    · rw [hq_iff.mpr hq, if_pos rfl]
      by_cases hr : (p * (2 * k - p) % (2 * k)).Prime
      · rw [hr_iff.mpr hr, if_pos rfl, if_pos ⟨hpk, hppr, hq, hr⟩]
      · have hr' : isPrimeOdd (p * (2 * k - p) % (2 * k)) = false :=
          Bool.eq_false_iff.mpr (fun h => hr (hr_iff.mp h))
        rw [hr', if_neg Bool.false_ne_true, if_neg (fun h => hr h.2.2.2), Nat.add_zero]
    · have hq' : isPrimeOdd (2 * k - p) = false :=
        Bool.eq_false_iff.mpr (fun h => hq (hq_iff.mp h))
      rw [hq', if_neg Bool.false_ne_true, if_neg (fun h => hq h.2.2.1), Nat.add_zero]
  · rw [if_neg (fun h => hpk ((nat_ble_true p k).mp h))]
    simp [hpk]

private noncomputable def listCount (P : Nat → Prop) [DecidablePred P] (ps : List Nat) : Nat :=
  (ps.filter (fun p => decide (P p))).length

private lemma listCount_cons (P : Nat → Prop) [DecidablePred P] (p : Nat) (ps : List Nat) :
    listCount P (p :: ps) = (if P p then 1 else 0) + listCount P ps := by
  unfold listCount
  by_cases h : P p
  · simp [h, Nat.add_comm]
  · simp [h]

private lemma listCount_append (P : Nat → Prop) [DecidablePred P] (l r : List Nat) :
    listCount P (l ++ r) = listCount P l + listCount P r := by
  unfold listCount
  rw [List.filter_append, List.length_append]

private lemma listCount_eq_zero (P : Nat → Prop) [DecidablePred P] (ps : List Nat)
    (h : ∀ p ∈ ps, ¬ P p) : listCount P ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p tl ih =>
    rw [listCount_cons, if_neg (h p List.mem_cons_self), Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem p hx))

private lemma countListAll_eq (k : Nat) (ps : List Nat) (acc : Nat)
    (hk435 : 435 ≤ k) (hkhi : k ≤ 95430)
    (hodd : ∀ p ∈ ps, p ≤ k ∧ p % 2 = 1 ∧ p.Prime) :
    countListAll (2 * k) ps acc = acc + listCount (fun p => p ≤ k ∧ matchPred k p) ps := by
  classical
  induction ps generalizing acc with
  | nil => simp [countListAll, listCount]
  | cons p tl ih =>
    obtain ⟨hpk, hpodd, hppr⟩ := hodd p List.mem_cons_self
    unfold countListAll
    rw [addHit_eq k p acc hk435 hkhi hpk hpodd hppr]
    rw [ih (acc + if matchPred k p then 1 else 0) (fun x hx => hodd x (List.mem_cons_of_mem p hx))]
    rw [listCount_cons]
    by_cases hm : matchPred k p
    · simp [hpk, hm, Nat.add_assoc]
    · simp [hpk, hm]

private lemma countListLe_eq (k : Nat) (ps : List Nat) (acc : Nat)
    (hk435 : 435 ≤ k) (hkhi : k ≤ 95430)
    (hodd : ∀ p ∈ ps, p % 2 = 1 ∧ p.Prime) :
    countListLe k (2 * k) ps acc = acc + listCount (fun p => p ≤ k ∧ matchPred k p) ps := by
  classical
  induction ps generalizing acc with
  | nil => simp [countListLe, listCount]
  | cons p tl ih =>
    obtain ⟨hpodd, hppr⟩ := hodd p List.mem_cons_self
    unfold countListLe
    rw [addHitLe_eq k p acc hk435 hkhi hpodd hppr]
    rw [ih _ (fun x hx => hodd x (List.mem_cons_of_mem p hx))]
    rw [listCount_cons]
    omega

private lemma countListSmall_eq (k : Nat) (ps : List Nat) (acc : Nat)
    (hkhi : k ≤ 95430)
    (hodd : ∀ p ∈ ps, p % 2 = 1 ∧ p.Prime) :
    countListSmall k (2 * k) ps acc = acc + listCount (fun p => p ≤ k ∧ matchPred k p) ps := by
  classical
  induction ps generalizing acc with
  | nil => simp [countListSmall, listCount]
  | cons p tl ih =>
    obtain ⟨hpodd, hppr⟩ := hodd p List.mem_cons_self
    unfold countListSmall
    rw [addHitSmall_eq k p acc hkhi hpodd hppr]
    rw [ih _ (fun x hx => hodd x (List.mem_cons_of_mem p hx))]
    rw [listCount_cons]
    omega

private lemma countAll_eq (k : Nat) (t : UTree) (hk435 : 435 ≤ k) (hkhi : k ≤ 95430)
    (hall : ∀ p ∈ t.toList, p ≤ k ∧ p % 2 = 1 ∧ p.Prime) :
    countAll (2 * k) t = listCount (fun p => p ≤ k ∧ matchPred k p) t.toList := by
  classical
  induction t with
  | leaf8 mn mx p0 p1 p2 p3 p4 p5 p6 p7 =>
    unfold countAll UTree.toList
    have h0 := hall p0 (by simp [UTree.toList])
    have h1 := hall p1 (by simp [UTree.toList])
    have h2 := hall p2 (by simp [UTree.toList])
    have h3 := hall p3 (by simp [UTree.toList])
    have h4 := hall p4 (by simp [UTree.toList])
    have h5 := hall p5 (by simp [UTree.toList])
    have h6 := hall p6 (by simp [UTree.toList])
    have h7 := hall p7 (by simp [UTree.toList])
    rw [addHit_eq k p0 0 hk435 hkhi h0.1 h0.2.1 h0.2.2,
        addHit_eq k p1 _ hk435 hkhi h1.1 h1.2.1 h1.2.2,
        addHit_eq k p2 _ hk435 hkhi h2.1 h2.2.1 h2.2.2,
        addHit_eq k p3 _ hk435 hkhi h3.1 h3.2.1 h3.2.2,
        addHit_eq k p4 _ hk435 hkhi h4.1 h4.2.1 h4.2.2,
        addHit_eq k p5 _ hk435 hkhi h5.1 h5.2.1 h5.2.2,
        addHit_eq k p6 _ hk435 hkhi h6.1 h6.2.1 h6.2.2,
        addHit_eq k p7 _ hk435 hkhi h7.1 h7.2.1 h7.2.2]
    simp only [listCount_cons, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, true_and]
    simp only [listCount, List.filter_nil, List.length_nil]
    omega
  | leafL mn mx ps =>
    unfold countAll UTree.toList
    rw [countListAll_eq k ps 0 hk435 hkhi hall, Nat.zero_add]
  | node mn mx l r ihl ihr =>
    unfold countAll UTree.toList
    rw [nat_add_eq, listCount_append,
        ihl (fun x hx => hall x (List.mem_append_left _ hx)),
        ihr (fun x hx => hall x (List.mem_append_right _ hx))]

private lemma countLe_eq (k : Nat) (t : UTree) (hk435 : 435 ≤ k) (hkhi : k ≤ 95430)
    (hbd : TreeBounded t) (hall : ∀ p ∈ t.toList, p % 2 = 1 ∧ p.Prime) :
    countLe k (2 * k) t = listCount (fun p => p ≤ k ∧ matchPred k p) t.toList := by
  classical
  induction t with
  | leaf8 mn mx p0 p1 p2 p3 p4 p5 p6 p7 =>
    unfold countLe
    by_cases hmx : mx ≤ k
    · rw [if_pos ((nat_ble_true mx k).mpr hmx)]
      have hle : ∀ x ∈ [p0, p1, p2, p3, p4, p5, p6, p7], x ≤ k :=
        fun x hx => le_trans (hbd x hx).2 hmx
      exact countAll_eq k (UTree.leaf8 mn mx p0 p1 p2 p3 p4 p5 p6 p7) hk435 hkhi
        (fun x hx => ⟨hle x hx, hall x hx⟩)
    · rw [if_neg (fun h => hmx ((nat_ble_true mx k).mp h))]
      by_cases hmn : mn ≤ k
      · rw [if_pos ((nat_ble_true mn k).mpr hmn)]
        have h0 := hall p0 (by simp [UTree.toList])
        have h1 := hall p1 (by simp [UTree.toList])
        have h2 := hall p2 (by simp [UTree.toList])
        have h3 := hall p3 (by simp [UTree.toList])
        have h4 := hall p4 (by simp [UTree.toList])
        have h5 := hall p5 (by simp [UTree.toList])
        have h6 := hall p6 (by simp [UTree.toList])
        have h7 := hall p7 (by simp [UTree.toList])
        rw [addHitLe_eq k p0 0 hk435 hkhi h0.1 h0.2,
            addHitLe_eq k p1 _ hk435 hkhi h1.1 h1.2,
            addHitLe_eq k p2 _ hk435 hkhi h2.1 h2.2,
            addHitLe_eq k p3 _ hk435 hkhi h3.1 h3.2,
            addHitLe_eq k p4 _ hk435 hkhi h4.1 h4.2,
            addHitLe_eq k p5 _ hk435 hkhi h5.1 h5.2,
            addHitLe_eq k p6 _ hk435 hkhi h6.1 h6.2,
            addHitLe_eq k p7 _ hk435 hkhi h7.1 h7.2]
        simp only [UTree.toList, listCount_cons]
        simp only [listCount, List.filter_nil, List.length_nil]
        omega
      · rw [if_neg (fun h => hmn ((nat_ble_true mn k).mp h))]
        symm
        exact listCount_eq_zero _ _ (fun x hx h => hmn (le_trans (hbd x hx).1 h.1))
  | leafL mn mx ps =>
    unfold countLe UTree.toList
    by_cases hmx : mx ≤ k
    · rw [if_pos ((nat_ble_true mx k).mpr hmx)]
      rw [countListAll_eq k ps 0 hk435 hkhi (fun x hx => ⟨le_trans (hbd x hx).2 hmx, hall x hx⟩), Nat.zero_add]
    · rw [if_neg (fun h => hmx ((nat_ble_true mx k).mp h))]
      by_cases hmn : mn ≤ k
      · rw [if_pos ((nat_ble_true mn k).mpr hmn), countListLe_eq k ps 0 hk435 hkhi hall, Nat.zero_add]
      · rw [if_neg (fun h => hmn ((nat_ble_true mn k).mp h))]
        symm
        exact listCount_eq_zero _ _ (fun x hx h => hmn (le_trans (hbd x hx).1 h.1))
  | node mn mx l r ihl ihr =>
    obtain ⟨hbd_self, hbd_l, hbd_r⟩ := hbd
    unfold countLe UTree.toList
    by_cases hmx : mx ≤ k
    · rw [if_pos ((nat_ble_true mx k).mpr hmx), nat_add_eq, listCount_append]
      rw [countAll_eq k l hk435 hkhi (fun x hx => ⟨le_trans (hbd_self x (List.mem_append_left _ hx)).2 hmx, hall x (List.mem_append_left _ hx)⟩),
          countAll_eq k r hk435 hkhi (fun x hx => ⟨le_trans (hbd_self x (List.mem_append_right _ hx)).2 hmx, hall x (List.mem_append_right _ hx)⟩)]
    · rw [if_neg (fun h => hmx ((nat_ble_true mx k).mp h))]
      by_cases hmn : mn ≤ k
      · rw [if_pos ((nat_ble_true mn k).mpr hmn), nat_add_eq, listCount_append,
            ihl hbd_l (fun x hx => hall x (List.mem_append_left _ hx)),
            ihr hbd_r (fun x hx => hall x (List.mem_append_right _ hx))]
      · rw [if_neg (fun h => hmn ((nat_ble_true mn k).mp h))]
        symm
        exact listCount_eq_zero _ _ (fun x hx h => hmn (le_trans (hbd_self x hx).1 h.1))

private lemma countLeSmall_eq (k : Nat) (t : UTree) (hkhi : k ≤ 95430)
    (hbd : TreeBounded t) (hall : ∀ p ∈ t.toList, p % 2 = 1 ∧ p.Prime) :
    countLeSmall k (2 * k) t = listCount (fun p => p ≤ k ∧ matchPred k p) t.toList := by
  classical
  induction t with
  | leaf8 mn mx p0 p1 p2 p3 p4 p5 p6 p7 =>
    unfold countLeSmall
    by_cases hmn : mn ≤ k
    · rw [if_pos ((nat_ble_true mn k).mpr hmn)]
      have h0 := hall p0 (by simp [UTree.toList])
      have h1 := hall p1 (by simp [UTree.toList])
      have h2 := hall p2 (by simp [UTree.toList])
      have h3 := hall p3 (by simp [UTree.toList])
      have h4 := hall p4 (by simp [UTree.toList])
      have h5 := hall p5 (by simp [UTree.toList])
      have h6 := hall p6 (by simp [UTree.toList])
      have h7 := hall p7 (by simp [UTree.toList])
      rw [addHitSmall_eq k p0 0 hkhi h0.1 h0.2,
          addHitSmall_eq k p1 _ hkhi h1.1 h1.2,
          addHitSmall_eq k p2 _ hkhi h2.1 h2.2,
          addHitSmall_eq k p3 _ hkhi h3.1 h3.2,
          addHitSmall_eq k p4 _ hkhi h4.1 h4.2,
          addHitSmall_eq k p5 _ hkhi h5.1 h5.2,
          addHitSmall_eq k p6 _ hkhi h6.1 h6.2,
          addHitSmall_eq k p7 _ hkhi h7.1 h7.2]
      simp only [UTree.toList, listCount_cons]
      simp only [listCount, List.filter_nil, List.length_nil]
      omega
    · rw [if_neg (fun h => hmn ((nat_ble_true mn k).mp h))]
      symm
      exact listCount_eq_zero _ _ (fun x hx h => hmn (le_trans (hbd x hx).1 h.1))
  | leafL mn mx ps =>
    unfold countLeSmall UTree.toList
    by_cases hmn : mn ≤ k
    · rw [if_pos ((nat_ble_true mn k).mpr hmn), countListSmall_eq k ps 0 hkhi hall, Nat.zero_add]
    · rw [if_neg (fun h => hmn ((nat_ble_true mn k).mp h))]
      symm
      exact listCount_eq_zero _ _ (fun x hx h => hmn (le_trans (hbd x hx).1 h.1))
  | node mn mx l r ihl ihr =>
    obtain ⟨hbd_self, hbd_l, hbd_r⟩ := hbd
    unfold countLeSmall UTree.toList
    by_cases hmn : mn ≤ k
    · rw [if_pos ((nat_ble_true mn k).mpr hmn), nat_add_eq, listCount_append,
          ihl hbd_l (fun x hx => hall x (List.mem_append_left _ hx)),
          ihr hbd_r (fun x hx => hall x (List.mem_append_right _ hx))]
    · rw [if_neg (fun h => hmn ((nat_ble_true mn k).mp h))]
      symm
      exact listCount_eq_zero _ _ (fun x hx h => hmn (le_trans (hbd_self x hx).1 h.1))

private lemma b_eq_listCount (k : Nat) (hkhi : k ≤ 95430) :
    b k = listCount (fun p => p ≤ k ∧ matchPred k p) uTree95430.toList := by
  classical
  obtain ⟨hall, hnd, hcov, _⟩ := uTree95430_spec
  unfold b listCount
  have hnd_filt : (uTree95430.toList.filter (fun p => decide (p ≤ k ∧ matchPred k p))).Nodup :=
    hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd_filt]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter]
  constructor
  · intro ⟨hplt, hpr, hq, hr⟩
    have hple : p ≤ k := by omega
    have hodd : p % 2 = 1 := by
      by_contra hne
      exact not_matchPred_of_even k p (by omega) ⟨hpr, hq, hr⟩
    have hp3 : 3 ≤ p := by
      have := hpr.two_le; omega
    exact ⟨hcov p hp3 (by omega) hodd hpr, decide_eq_true ⟨hple, hpr, hq, hr⟩⟩
  · intro ⟨_, hdec⟩
    obtain ⟨hple, hpr, hq, hr⟩ := of_decide_eq_true hdec
    exact ⟨by omega, hpr, hq, hr⟩

private lemma countLe_eq_b (k : Nat) (hk435 : 435 ≤ k) (hkhi : k ≤ 95430) :
    countLe k (2 * k) uTree95430 = b k := by
  classical
  obtain ⟨hall, _, _, hbd⟩ := uTree95430_spec
  rw [b_eq_listCount k hkhi]
  exact countLe_eq k uTree95430 hk435 hkhi hbd (fun x hx => ⟨(hall x hx).2.2.1, (hall x hx).2.2.2⟩)

private lemma countLeSmall_eq_b (k : Nat) (hkhi : k ≤ 95430) :
    countLeSmall k (2 * k) uTree95430 = b k := by
  classical
  obtain ⟨hall, _, _, hbd⟩ := uTree95430_spec
  rw [b_eq_listCount k hkhi]
  exact countLeSmall_eq k uTree95430 hkhi hbd (fun x hx => ⟨(hall x hx).2.2.1, (hall x hx).2.2.2⟩)

/-! ### Slice verifier -/

private def checkSlice (n : Nat) : List Nat → Bool
  | [] => true
  | k :: ks =>
    if Nat.ble 1 k then
      if Nat.ble k 95430 then
        let c := if Nat.ble 435 k then countLe k (Nat.mul 2 k) uTree95430
                 else countLeSmall k (Nat.mul 2 k) uTree95430
        if Nat.beq c n then checkSlice (Nat.add n 1) ks else false
      else false
    else false

private lemma checkSlice_sound (n0 : Nat) (ks : List Nat) (h : checkSlice n0 ks = true) :
    ∀ n, n0 ≤ n → n < n0 + ks.length → ∃ k : ℕ, 0 < k ∧ b k = n := by
  induction ks generalizing n0 with
  | nil => intro n h1 h2; simp at h2; omega
  | cons k ks ih =>
    intro n h1 h2
    unfold checkSlice at h
    split at h
    · rename_i hk1
      split at h
      · rename_i hkhi
        dsimp only at h
        have hk1' : 1 ≤ k := (nat_ble_true 1 k).mp hk1
        have hkhi' : k ≤ 95430 := (nat_ble_true k 95430).mp hkhi
        by_cases h435 : 435 ≤ k
        · rw [if_pos ((nat_ble_true 435 k).mpr h435)] at h
          split at h
          · rename_i hceq
            have hbk : b k = n0 := by
              rw [← countLe_eq_b k h435 hkhi']
              simpa [nat_mul_eq] using (nat_beq_true _ n0).mp hceq
            by_cases hnn : n = n0
            · subst hnn; exact ⟨k, by omega, hbk⟩
            · exact ih (n0 + 1) (by simpa [nat_add_eq] using h) n (by omega) (by simp at h2; omega)
          · exact absurd h Bool.false_ne_true
        · rw [if_neg (fun hm => h435 ((nat_ble_true 435 k).mp hm))] at h
          split at h
          · rename_i hceq
            have hbk : b k = n0 := by
              rw [← countLeSmall_eq_b k hkhi']
              simpa [nat_mul_eq] using (nat_beq_true _ n0).mp hceq
            by_cases hnn : n = n0
            · subst hnn; exact ⟨k, by omega, hbk⟩
            · exact ih (n0 + 1) (by simpa [nat_add_eq] using h) n (by omega) (by simp at h2; omega)
          · exact absurd h Bool.false_ne_true
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true

/-! ### Certified witness slices (280 contiguous slices covering `n = 0..1000`) -/

private theorem slice_0 : ∀ n, 0 ≤ n → n < 20 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 0 [1, 3, 7, 11, 21, 24, 30, 60, 42, 45, 63, 75, 90, 135, 147, 198, 165, 105, 252, 264] rfl

private theorem slice_1 : ∀ n, 20 ≤ n → n < 40 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 20 [180, 399, 513, 375, 270, 210, 330, 405, 654, 255, 315, 345, 465, 480, 570, 555, 390, 1020, 675, 798] rfl

private theorem slice_2 : ∀ n, 40 ≤ n → n < 60 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 40 [777, 1110, 900, 660, 585, 525, 855, 825, 960, 630, 924, 735, 1419, 1305, 840, 975, 780, 1350, 945, 1050] rfl

private theorem slice_3 : ∀ n, 60 ≤ n → n < 80 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 60 [1500, 1260, 1845, 1665, 2451, 2016, 2226, 1320, 2010, 2220, 1710, 1560, 1830, 2055, 1770, 1470, 1650, 1848, 1155, 2190] rfl

private theorem slice_4 : ∀ n, 80 ≤ n → n < 100 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 80 [2070, 1575, 1785, 2505, 2370, 2490, 1980, 2685, 3345, 1365, 2955, 2100, 2880, 2745, 2475, 3654, 1890, 2772, 2640, 3105] rfl

private theorem slice_5 : ∀ n, 100 ≤ n → n < 120 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 100 [2850, 3405, 3240, 1995, 2820, 2205, 4158, 3549, 3195, 2415, 3855, 2520, 4260, 2145, 3420, 2970, 4440, 4605, 3300, 4140] rfl

private theorem slice_6 : ∀ n, 120 ≤ n → n < 140 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 120 [2805, 4800, 2835, 4380, 3003, 5295, 3630, 2625, 5082, 5430, 3540, 5955, 2310, 2730, 5175, 3705, 3780, 5025, 4290, 5070] rfl

private theorem slice_7 : ∀ n, 140 ≤ n → n < 160 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 140 [4875, 3795, 5310, 5820, 7182, 6180, 3885, 6150, 3255, 3045, 3360, 6135, 4845, 3570, 6660, 5865, 4410, 5655, 6900, 3990] rfl

private theorem slice_8 : ∀ n, 160 ≤ n → n < 177 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 160 [4485, 3675, 7050, 6960, 4200, 5940, 4095, 6975, 7170, 4515, 8145, 6783, 7260, 6375, 5145, 6195, 6885] rfl

private theorem slice_9 : ∀ n, 177 ≤ n → n < 192 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 177 [7215, 4935, 8100, 3465, 7920, 6630, 8685, 9585, 5040, 7845, 8130, 4620, 5565, 9360, 5670] rfl

private theorem slice_10 : ∀ n, 192 ≤ n → n < 207 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 192 [7695, 7425, 5355, 7905, 7995, 7095, 6555, 6405, 4830, 6300, 7410, 6435, 10374, 5460, 6090] rfl

private theorem slice_11 : ∀ n, 207 ≤ n → n < 219 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 207 [9780, 6615, 7875, 9315, 8250, 11070, 9735, 10695, 7590, 7035, 9165, 10410] rfl

private theorem slice_12 : ∀ n, 219 ≤ n → n < 230 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 219 [7854, 10005, 10200, 12030, 12195, 7350, 8970, 10545, 7455, 10335, 10755] rfl

private theorem slice_13 : ∀ n, 230 ≤ n → n < 242 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 230 [7560, 11400, 7770, 11850, 11571, 9900, 5775, 8505, 6825, 8580, 10455, 6510] rfl

private theorem slice_14 : ∀ n, 242 ≤ n → n < 253 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 242 [7245, 8820, 8415, 14448, 11790, 10230, 8190, 10620, 10080, 9690, 13275] rfl

private theorem slice_15 : ∀ n, 253 ≤ n → n < 263 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 253 [10890, 8400, 10500, 7980, 13560, 16560, 9450, 11685, 9660, 8715] rfl

private theorem slice_16 : ∀ n, 263 ≤ n → n < 272 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 263 [13365, 16107, 12255, 11220, 12090, 16395, 12210, 9135, 8610] rfl

private theorem slice_17 : ∀ n, 272 ≤ n → n < 281 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 272 [7140, 13923, 11130, 13260, 15477, 16926, 14325, 11655, 6930] rfl

private theorem slice_18 : ∀ n, 281 ≤ n → n < 290 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 281 [14460, 10725, 13200, 12825, 13065, 15870, 10185, 13515, 13110] rfl

private theorem slice_19 : ∀ n, 290 ≤ n → n < 299 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 290 [9870, 18540, 14520, 14625, 11340, 14820, 10815, 8925, 11760] rfl

private theorem slice_20 : ∀ n, 299 ≤ n → n < 306 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 299 [18960, 16470, 12870, 16500, 16320, 19035, 16935] rfl

private theorem slice_21 : ∀ n, 306 ≤ n → n < 315 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 306 [14685, 16653, 15834, 9555, 12810, 12390, 13230, 11865, 8085] rfl

private theorem slice_22 : ∀ n, 315 ≤ n → n < 322 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 315 [15345, 13455, 17355, 12600, 14430, 13440, 20340] rfl

private theorem slice_23 : ∀ n, 322 ≤ n → n < 329 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 322 [17820, 10710, 12180, 18942, 19350, 12075, 14790] rfl

private theorem slice_24 : ∀ n, 329 ≤ n → n < 336 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 329 [20328, 14595, 17940, 9240, 13125, 21015, 15435] rfl

private theorem slice_25 : ∀ n, 336 ≤ n → n < 343 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 336 [20880, 13020, 18018, 18660, 18315, 13755, 16665] rfl

private theorem slice_26 : ∀ n, 343 ≤ n → n < 350 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 343 [12915, 18105, 15675, 20145, 15855, 14385, 19470] rfl

private theorem slice_27 : ∀ n, 350 ≤ n → n < 357 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 350 [11550, 17160, 19695, 17595, 15330, 14175, 18915] rfl

private theorem slice_28 : ∀ n, 357 ≤ n → n < 364 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 357 [23025, 10395, 12285, 20010, 21714, 13545, 12495] rfl

private theorem slice_29 : ∀ n, 364 ≤ n → n < 370 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 364 [20130, 16590, 20805, 22638, 13860, 21255] rfl

private theorem slice_30 : ∀ n, 370 ≤ n → n < 376 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 370 [11970, 14490, 22080, 20670, 24420, 17010] rfl

private theorem slice_31 : ∀ n, 376 ≤ n → n < 383 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 376 [24330, 15645, 16695, 19665, 15750, 13650, 15225] rfl

private theorem slice_32 : ∀ n, 383 ≤ n → n < 390 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 383 [16485, 12705, 13965, 25125, 17535, 14070, 20265] rfl

private theorem slice_33 : ∀ n, 390 ≤ n → n < 396 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 390 [20955, 19380, 19305, 25215, 16380, 18690] rfl

private theorem slice_34 : ∀ n, 396 ≤ n → n < 401 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 396 [18375, 24840, 25485, 27531, 27480] rfl

private theorem slice_35 : ∀ n, 401 ≤ n → n < 407 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 401 [23985, 16905, 19965, 20625, 24765, 17430] rfl

private theorem slice_36 : ∀ n, 407 ≤ n → n < 412 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 407 [17640, 22185, 18165, 27330, 19215] rfl

private theorem slice_37 : ∀ n, 412 ≤ n → n < 418 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 412 [21285, 22275, 20685, 19530, 18900, 16065] rfl

private theorem slice_38 : ∀ n, 418 ≤ n → n < 423 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 418 [25500, 18585, 23805, 15960, 26790] rfl

private theorem slice_39 : ∀ n, 423 ≤ n → n < 428 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 423 [19425, 24375, 14280, 20370, 22050] rfl

private theorem slice_40 : ∀ n, 428 ≤ n → n < 433 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 428 [23970, 18795, 28830, 24795, 22605] rfl

private theorem slice_41 : ∀ n, 433 ≤ n → n < 439 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 433 [22935, 18810, 17220, 20895, 17325, 17955] rfl

private theorem slice_42 : ∀ n, 439 ≤ n → n < 443 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 439 [29220, 23460, 22770, 27540] rfl

private theorem slice_43 : ∀ n, 443 ≤ n → n < 447 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 443 [31995, 16170, 17850, 36057] rfl

private theorem slice_44 : ∀ n, 447 ≤ n → n < 451 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 447 [31410, 20160, 26130, 29055] rfl

private theorem slice_45 : ∀ n, 451 ≤ n → n < 456 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 451 [20580, 22440, 25545, 29355, 26235] rfl

private theorem slice_46 : ∀ n, 456 ≤ n → n < 460 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 456 [26715, 22890, 33525, 21630] rfl

private theorem slice_47 : ∀ n, 460 ≤ n → n < 464 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 460 [25905, 35370, 26400, 31122] rfl

private theorem slice_48 : ∀ n, 464 ≤ n → n < 469 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 464 [19110, 26265, 22365, 27495, 21210] rfl

private theorem slice_49 : ∀ n, 469 ≤ n → n < 473 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 469 [29370, 28545, 18060, 31755] rfl

private theorem slice_50 : ∀ n, 473 ≤ n → n < 478 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 473 [22470, 24360, 17745, 24885, 25725] rfl

private theorem slice_51 : ∀ n, 478 ≤ n → n < 483 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 478 [19950, 19320, 21525, 31200, 29670] rfl

private theorem slice_52 : ∀ n, 483 ≤ n → n < 488 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 483 [21105, 23520, 23835, 21735, 25740] rfl

private theorem slice_53 : ∀ n, 488 ≤ n → n < 492 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 488 [28470, 23310, 31785, 22785] rfl

private theorem slice_54 : ∀ n, 492 ≤ n → n < 497 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 492 [22260, 24045, 21315, 29040, 30090] rfl

private theorem slice_55 : ∀ n, 497 ≤ n → n < 501 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 497 [31416, 37935, 22680, 32640] rfl

private theorem slice_56 : ∀ n, 501 ≤ n → n < 505 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 501 [32085, 35445, 18480, 20475] rfl

private theorem slice_57 : ∀ n, 505 ≤ n → n < 510 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 505 [29250, 28275, 23100, 15015, 28710] rfl

private theorem slice_58 : ∀ n, 510 ≤ n → n < 514 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 510 [37860, 29325, 33405, 26670] rfl

private theorem slice_59 : ∀ n, 514 ≤ n → n < 518 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 514 [23625, 31005, 27885, 37515] rfl

private theorem slice_60 : ∀ n, 518 ≤ n → n < 522 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 518 [25200, 32505, 28140, 24780] rfl

private theorem slice_61 : ∀ n, 522 ≤ n → n < 526 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 522 [25305, 37653, 40695, 20790] rfl

private theorem slice_62 : ∀ n, 526 ≤ n → n < 530 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 526 [31020, 24675, 34515, 28035] rfl

private theorem slice_63 : ∀ n, 530 ≤ n → n < 534 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 530 [25095, 27825, 25830, 40875] rfl

private theorem slice_64 : ∀ n, 534 ≤ n → n < 538 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 534 [24150, 26250, 34815, 29070] rfl

private theorem slice_65 : ∀ n, 538 ≤ n → n < 541 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 538 [43440, 40035, 30360] rfl

private theorem slice_66 : ∀ n, 541 ≤ n → n < 545 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 541 [27615, 39150, 28455, 29085] rfl

private theorem slice_67 : ∀ n, 545 ≤ n → n < 548 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 545 [44085, 27195, 39300] rfl

private theorem slice_68 : ∀ n, 548 ≤ n → n < 551 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 548 [43500, 29835, 53298] rfl

private theorem slice_69 : ∀ n, 551 ≤ n → n < 555 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 551 [23940, 26460, 28770, 28050] rfl

private theorem slice_70 : ∀ n, 555 ≤ n → n < 558 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 555 [28245, 24255, 42720] rfl

private theorem slice_71 : ∀ n, 558 ≤ n → n < 561 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 558 [41769, 39000, 36765] rfl

private theorem slice_72 : ∀ n, 561 ≤ n → n < 565 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 561 [39405, 42300, 21420, 19635] rfl

private theorem slice_73 : ∀ n, 565 ≤ n → n < 568 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 565 [46080, 33345, 31350] rfl

private theorem slice_74 : ∀ n, 568 ≤ n → n < 571 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 568 [35190, 36915, 24570] rfl

private theorem slice_75 : ∀ n, 571 ≤ n → n < 574 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 571 [43215, 33150, 35640] rfl

private theorem slice_76 : ∀ n, 574 ≤ n → n < 578 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 574 [26985, 30870, 40560, 30555] rfl

private theorem slice_77 : ∀ n, 578 ≤ n → n < 582 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 578 [27090, 30975, 36075, 26040] rfl

private theorem slice_78 : ∀ n, 582 ≤ n → n < 585 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 582 [25410, 36660, 39039] rfl

private theorem slice_79 : ∀ n, 585 ≤ n → n < 589 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 585 [30240, 27510, 31710, 31815] rfl

private theorem slice_80 : ∀ n, 589 ≤ n → n < 592 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 589 [49785, 40710, 36270] rfl

private theorem slice_81 : ∀ n, 592 ≤ n → n < 596 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 592 [34860, 30660, 26775, 23205] rfl

private theorem slice_82 : ∀ n, 596 ≤ n → n < 599 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 596 [42120, 33705, 21945] rfl

private theorem slice_83 : ∀ n, 599 ≤ n → n < 602 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 599 [32970, 42504, 30135] rfl

private theorem slice_84 : ∀ n, 602 ≤ n → n < 606 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 602 [27930, 37740, 30450, 29715] rfl

private theorem slice_85 : ∀ n, 606 ≤ n → n < 609 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 606 [48465, 31290, 39975] rfl

private theorem slice_86 : ∀ n, 609 ≤ n → n < 612 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 609 [48741, 33075, 41535] rfl

private theorem slice_87 : ∀ n, 612 ≤ n → n < 615 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 612 [42435, 41250, 42780] rfl

private theorem slice_88 : ∀ n, 615 ≤ n → n < 618 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 615 [34335, 32655, 32175] rfl

private theorem slice_89 : ∀ n, 618 ≤ n → n < 621 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 618 [35385, 30855, 43320] rfl

private theorem slice_90 : ∀ n, 621 ≤ n → n < 624 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 621 [42405, 35070, 47595] rfl

private theorem slice_91 : ∀ n, 624 ≤ n → n < 627 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 624 [38325, 32865, 40365] rfl

private theorem slice_92 : ∀ n, 627 ≤ n → n < 630 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 627 [29295, 44370, 33600] rfl

private theorem slice_93 : ∀ n, 630 ≤ n → n < 633 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 630 [38940, 41910, 52125] rfl

private theorem slice_94 : ∀ n, 633 ≤ n → n < 636 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 633 [55065, 34020, 40530] rfl

private theorem slice_95 : ∀ n, 636 ≤ n → n < 639 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 636 [43395, 31605, 41085] rfl

private theorem slice_96 : ∀ n, 639 ≤ n → n < 642 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 639 [47175, 45825, 36015] rfl

private theorem slice_97 : ∀ n, 642 ≤ n → n < 645 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 642 [42510, 33180, 27300] rfl

private theorem slice_98 : ∀ n, 645 ≤ n → n < 648 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 645 [28875, 36330, 38775] rfl

private theorem slice_99 : ∀ n, 648 ≤ n → n < 650 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 648 [55455, 37065] rfl

private theorem slice_100 : ∀ n, 650 ≤ n → n < 653 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 650 [50655, 28665, 37950] rfl

private theorem slice_101 : ∀ n, 653 ≤ n → n < 656 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 653 [38535, 45630, 36750] rfl

private theorem slice_102 : ∀ n, 656 ≤ n → n < 659 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 656 [37590, 43095, 34320] rfl

private theorem slice_103 : ∀ n, 659 ≤ n → n < 662 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 659 [34230, 29925, 35595] rfl

private theorem slice_104 : ∀ n, 662 ≤ n → n < 665 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 662 [34755, 32340, 47385] rfl

private theorem slice_105 : ∀ n, 665 ≤ n → n < 667 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 665 [34965, 39795] rfl

private theorem slice_106 : ∀ n, 667 ≤ n → n < 669 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 667 [63060, 54720] rfl

private theorem slice_107 : ∀ n, 669 ≤ n → n < 672 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 669 [38430, 34545, 39165] rfl

private theorem slice_108 : ∀ n, 672 ≤ n → n < 674 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 672 [48555, 49005] rfl

private theorem slice_109 : ∀ n, 674 ≤ n → n < 676 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 674 [54510, 43230] rfl

private theorem slice_110 : ∀ n, 676 ≤ n → n < 679 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 676 [44655, 44715, 28560] rfl

private theorem slice_111 : ∀ n, 679 ≤ n → n < 682 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 679 [25935, 46800, 38955] rfl

private theorem slice_112 : ∀ n, 682 ≤ n → n < 684 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 682 [51585, 45705] rfl

private theorem slice_113 : ∀ n, 684 ≤ n → n < 687 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 684 [56145, 30345, 46035] rfl

private theorem slice_114 : ∀ n, 687 ≤ n → n < 690 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 687 [38610, 34440, 55245] rfl

private theorem slice_115 : ∀ n, 690 ≤ n → n < 693 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 690 [37170, 41370, 51300] rfl

private theorem slice_116 : ∀ n, 693 ≤ n → n < 696 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 693 [33810, 28980, 40320] rfl

private theorem slice_117 : ∀ n, 696 ≤ n → n < 699 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 696 [41790, 49500, 40005] rfl

private theorem slice_118 : ∀ n, 699 ≤ n → n < 701 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 699 [57615, 42570] rfl

private theorem slice_119 : ∀ n, 701 ≤ n → n < 704 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 701 [37695, 35910, 55005] rfl

private theorem slice_120 : ∀ n, 704 ≤ n → n < 707 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 704 [40215, 40845, 32760] rfl

private theorem slice_121 : ∀ n, 707 ≤ n → n < 710 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 707 [48675, 32130, 46530] rfl

private theorem slice_122 : ∀ n, 710 ≤ n → n < 712 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 710 [39375, 55185] rfl

private theorem slice_123 : ∀ n, 712 ≤ n → n < 714 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 712 [47970, 45870] rfl

private theorem slice_124 : ∀ n, 714 ≤ n → n < 717 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 714 [51675, 26565, 47520] rfl

private theorem slice_125 : ∀ n, 717 ≤ n → n < 719 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 717 [44310, 42210] rfl

private theorem slice_126 : ∀ n, 719 ≤ n → n < 722 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 719 [55080, 38850, 36225] rfl

private theorem slice_127 : ∀ n, 722 ≤ n → n < 724 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 722 [68160, 44730] rfl

private theorem slice_128 : ∀ n, 724 ≤ n → n < 726 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 724 [44460, 54570] rfl

private theorem slice_129 : ∀ n, 726 ≤ n → n < 729 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 726 [36120, 43785, 52305] rfl

private theorem slice_130 : ∀ n, 729 ≤ n → n < 731 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 729 [34650, 60291] rfl

private theorem slice_131 : ∀ n, 731 ≤ n → n < 733 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 731 [54780, 52140] rfl

private theorem slice_132 : ∀ n, 733 ≤ n → n < 736 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 733 [36465, 43575, 42000] rfl

private theorem slice_133 : ∀ n, 736 ≤ n → n < 738 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 736 [65610, 41265] rfl

private theorem slice_134 : ∀ n, 738 ≤ n → n < 740 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 738 [31185, 53040] rfl

private theorem slice_135 : ∀ n, 740 ≤ n → n < 742 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 740 [60135, 48180] rfl

private theorem slice_136 : ∀ n, 742 ≤ n → n < 744 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 742 [61965, 30030] rfl

private theorem slice_137 : ∀ n, 744 ≤ n → n < 746 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 744 [57270, 46095] rfl

private theorem slice_138 : ∀ n, 746 ≤ n → n < 748 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 746 [37485, 66180] rfl

private theorem slice_139 : ∀ n, 748 ≤ n → n < 750 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 748 [38745, 60420] rfl

private theorem slice_140 : ∀ n, 750 ≤ n → n < 752 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 750 [52785, 44100] rfl

private theorem slice_141 : ∀ n, 752 ≤ n → n < 755 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 752 [44520, 35490, 31395] rfl

private theorem slice_142 : ∀ n, 755 ≤ n → n < 758 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 755 [43995, 50895, 36855] rfl

private theorem slice_143 : ∀ n, 758 ≤ n → n < 760 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 758 [53820, 46305] rfl

private theorem slice_144 : ∀ n, 760 ≤ n → n < 762 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 760 [43365, 46620] rfl

private theorem slice_145 : ∀ n, 762 ≤ n → n < 765 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 762 [45465, 42900, 43050] rfl

private theorem slice_146 : ∀ n, 765 ≤ n → n < 767 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 765 [56760, 48165] rfl

private theorem slice_147 : ∀ n, 767 ≤ n → n < 769 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 767 [69015, 44205] rfl

private theorem slice_148 : ∀ n, 769 ≤ n → n < 772 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 769 [33915, 53460, 39060] rfl

private theorem slice_149 : ∀ n, 772 ≤ n → n < 774 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 772 [52800, 60180] rfl

private theorem slice_150 : ∀ n, 774 ≤ n → n < 776 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 774 [40635, 59070] rfl

private theorem slice_151 : ∀ n, 776 ≤ n → n < 778 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 776 [51051, 58110] rfl

private theorem slice_152 : ∀ n, 778 ≤ n → n < 780 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 778 [62220, 36960] rfl

private theorem slice_153 : ∀ n, 780 ≤ n → n < 782 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 780 [57090, 46515] rfl

private theorem slice_154 : ∀ n, 782 ≤ n → n < 784 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 782 [46725, 44835] rfl

private theorem slice_155 : ∀ n, 784 ≤ n → n < 786 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 784 [47250, 35700] rfl

private theorem slice_156 : ∀ n, 786 ≤ n → n < 788 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 786 [56940, 39480] rfl

private theorem slice_157 : ∀ n, 788 ≤ n → n < 790 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 788 [57525, 38220] rfl

private theorem slice_158 : ∀ n, 790 ≤ n → n < 792 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 790 [52635, 47190] rfl

private theorem slice_159 : ∀ n, 792 ≤ n → n < 795 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 792 [48405, 38640, 39900] rfl

private theorem slice_160 : ∀ n, 795 ≤ n → n < 797 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 795 [58890, 55575] rfl

private theorem slice_161 : ∀ n, 797 ≤ n → n < 799 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 797 [66585, 48930] rfl

private theorem slice_162 : ∀ n, 799 ≤ n → n < 801 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 799 [49770, 54405] rfl

private theorem slice_163 : ∀ n, 801 ≤ n → n < 803 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 801 [45570, 61065] rfl

private theorem slice_164 : ∀ n, 803 ≤ n → n < 804 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 803 [69915] rfl

private theorem slice_165 : ∀ n, 804 ≤ n → n < 806 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 804 [72534, 51240] rfl

private theorem slice_166 : ∀ n, 806 ≤ n → n < 808 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 806 [52920, 63495] rfl

private theorem slice_167 : ∀ n, 808 ≤ n → n < 810 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 808 [38115, 52290] rfl

private theorem slice_168 : ∀ n, 810 ≤ n → n < 812 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 810 [52185, 54945] rfl

private theorem slice_169 : ∀ n, 812 ≤ n → n < 814 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 812 [66930, 47985] rfl

private theorem slice_170 : ∀ n, 814 ≤ n → n < 816 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 814 [48090, 63063] rfl

private theorem slice_171 : ∀ n, 816 ≤ n → n < 818 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 816 [49035, 79845] rfl

private theorem slice_172 : ∀ n, 818 ≤ n → n < 821 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 818 [40950, 41895, 47040] rfl

private theorem slice_173 : ∀ n, 821 ≤ n → n < 823 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 821 [50085, 49245] rfl

private theorem slice_174 : ∀ n, 823 ≤ n → n < 825 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 823 [57255, 50400] rfl

private theorem slice_175 : ∀ n, 825 ≤ n → n < 827 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 825 [51450, 51030] rfl

private theorem slice_176 : ∀ n, 827 ≤ n → n < 829 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 827 [45675, 55230] rfl

private theorem slice_177 : ∀ n, 829 ≤ n → n < 831 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 829 [51480, 67485] rfl

private theorem slice_178 : ∀ n, 831 ≤ n → n < 833 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 831 [40755, 48720] rfl

private theorem slice_179 : ∀ n, 833 ≤ n → n < 835 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 833 [58140, 76275] rfl

private theorem slice_180 : ∀ n, 835 ≤ n → n < 837 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 835 [42840, 56490] rfl

private theorem slice_181 : ∀ n, 837 ≤ n → n < 839 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 837 [43680, 51555] rfl

private theorem slice_182 : ∀ n, 839 ≤ n → n < 841 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 839 [56070, 65715] rfl

private theorem slice_183 : ∀ n, 841 ≤ n → n < 843 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 841 [41580, 49350] rfl

private theorem slice_184 : ∀ n, 843 ≤ n → n < 845 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 843 [51135, 59235] rfl

private theorem slice_185 : ∀ n, 845 ≤ n → n < 847 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 845 [53445, 63195] rfl

private theorem slice_186 : ∀ n, 847 ≤ n → n < 849 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 847 [33495, 63375] rfl

private theorem slice_187 : ∀ n, 849 ≤ n → n < 851 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 849 [66825, 56355] rfl

private theorem slice_188 : ∀ n, 851 ≤ n → n < 852 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 851 [65325] rfl

private theorem slice_189 : ∀ n, 852 ≤ n → n < 854 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 852 [82230, 52815] rfl

private theorem slice_190 : ∀ n, 854 ≤ n → n < 856 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 854 [77040, 50925] rfl

private theorem slice_191 : ∀ n, 856 ≤ n → n < 858 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 856 [48825, 65010] rfl

private theorem slice_192 : ∀ n, 858 ≤ n → n < 860 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 858 [56280, 46200] rfl

private theorem slice_193 : ∀ n, 860 ≤ n → n < 862 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 860 [56925, 55650] rfl

private theorem slice_194 : ∀ n, 862 ≤ n → n < 864 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 862 [40425, 61050] rfl

private theorem slice_195 : ∀ n, 864 ≤ n → n < 866 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 864 [59280, 42315] rfl

private theorem slice_196 : ∀ n, 866 ≤ n → n < 868 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 866 [54075, 52500] rfl

private theorem slice_197 : ∀ n, 868 ≤ n → n < 869 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 868 [60390] rfl

private theorem slice_198 : ∀ n, 869 ≤ n → n < 870 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 869 [82890] rfl

private theorem slice_199 : ∀ n, 870 ≤ n → n < 872 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 870 [66975, 59565] rfl

private theorem slice_200 : ∀ n, 872 ≤ n → n < 874 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 872 [53025, 70686] rfl

private theorem slice_201 : ∀ n, 874 ≤ n → n < 876 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 874 [54390, 65550] rfl

private theorem slice_202 : ∀ n, 876 ≤ n → n < 877 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 876 [67815] rfl

private theorem slice_203 : ∀ n, 877 ≤ n → n < 878 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 877 [73695] rfl

private theorem slice_204 : ∀ n, 878 ≤ n → n < 879 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 878 [68820] rfl

private theorem slice_205 : ∀ n, 879 ≤ n → n < 880 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 879 [84795] rfl

private theorem slice_206 : ∀ n, 880 ≤ n → n < 882 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 880 [58170, 59115] rfl

private theorem slice_207 : ∀ n, 882 ≤ n → n < 884 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 882 [52080, 61380] rfl

private theorem slice_208 : ∀ n, 884 ≤ n → n < 886 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 884 [45885, 86610] rfl

private theorem slice_209 : ∀ n, 886 ≤ n → n < 888 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 886 [54180, 53655] rfl

private theorem slice_210 : ∀ n, 888 ≤ n → n < 890 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 888 [54705, 79665] rfl

private theorem slice_211 : ∀ n, 890 ≤ n → n < 892 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 890 [48300, 71340] rfl

private theorem slice_212 : ∀ n, 892 ≤ n → n < 894 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 892 [75030, 39270] rfl

private theorem slice_213 : ∀ n, 894 ≤ n → n < 896 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 894 [56385, 57015] rfl

private theorem slice_214 : ∀ n, 896 ≤ n → n < 898 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 896 [50715, 51660] rfl

private theorem slice_215 : ∀ n, 898 ≤ n → n < 900 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 898 [69135, 55125] rfl

private theorem slice_216 : ∀ n, 900 ≤ n → n < 902 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 900 [39585, 49140] rfl

private theorem slice_217 : ∀ n, 902 ≤ n → n < 904 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 902 [56175, 53625] rfl

private theorem slice_218 : ∀ n, 904 ≤ n → n < 906 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 904 [54810, 47775] rfl

private theorem slice_219 : ∀ n, 906 ≤ n → n < 907 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 906 [77265] rfl

private theorem slice_220 : ∀ n, 907 ≤ n → n < 909 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 907 [64935, 41055] rfl

private theorem slice_221 : ∀ n, 909 ≤ n → n < 910 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 909 [80085] rfl

private theorem slice_222 : ∀ n, 910 ≤ n → n < 911 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 910 [86040] rfl

private theorem slice_223 : ∀ n, 911 ≤ n → n < 913 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 911 [76050, 62895] rfl

private theorem slice_224 : ∀ n, 913 ≤ n → n < 915 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 913 [55770, 69795] rfl

private theorem slice_225 : ∀ n, 915 ≤ n → n < 917 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 915 [74295, 66810] rfl

private theorem slice_226 : ∀ n, 917 ≤ n → n < 919 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 917 [49875, 59640] rfl

private theorem slice_227 : ∀ n, 919 ≤ n → n < 921 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 919 [70005, 62685] rfl

private theorem slice_228 : ∀ n, 921 ≤ n → n < 923 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 921 [58380, 42735] rfl

private theorem slice_229 : ∀ n, 923 ≤ n → n < 925 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 923 [51765, 84600] rfl

private theorem slice_230 : ∀ n, 925 ≤ n → n < 927 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 925 [48195, 55020] rfl

private theorem slice_231 : ∀ n, 927 ≤ n → n < 928 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 927 [71760] rfl

private theorem slice_232 : ∀ n, 928 ≤ n → n < 929 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 928 [71175] rfl

private theorem slice_233 : ∀ n, 929 ≤ n → n < 931 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 929 [70620, 69030] rfl

private theorem slice_234 : ∀ n, 931 ≤ n → n < 933 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 931 [58065, 48510] rfl

private theorem slice_235 : ∀ n, 933 ≤ n → n < 935 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 933 [59325, 50820] rfl

private theorem slice_236 : ∀ n, 935 ≤ n → n < 937 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 935 [55860, 49335] rfl

private theorem slice_237 : ∀ n, 937 ≤ n → n < 939 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 937 [60585, 60165] rfl

private theorem slice_238 : ∀ n, 939 ≤ n → n < 941 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 939 [75660, 61320] rfl

private theorem slice_239 : ∀ n, 941 ≤ n → n < 943 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 941 [61635, 61110] rfl

private theorem slice_240 : ∀ n, 943 ≤ n → n < 944 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 943 [86565] rfl

private theorem slice_241 : ∀ n, 944 ≤ n → n < 945 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 944 [66690] rfl

private theorem slice_242 : ∀ n, 945 ≤ n → n < 946 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 945 [81600] rfl

private theorem slice_243 : ∀ n, 946 ≤ n → n < 948 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 946 [63735, 66150] rfl

private theorem slice_244 : ∀ n, 948 ≤ n → n < 949 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 948 [89790] rfl

private theorem slice_245 : ∀ n, 949 ≤ n → n < 951 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 949 [63315, 64365] rfl

private theorem slice_246 : ∀ n, 951 ≤ n → n < 953 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 951 [59955, 43890] rfl

private theorem slice_247 : ∀ n, 953 ≤ n → n < 955 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 953 [61005, 50505] rfl

private theorem slice_248 : ∀ n, 955 ≤ n → n < 957 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 955 [82290, 58275] rfl

private theorem slice_249 : ∀ n, 957 ≤ n → n < 958 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 957 [95430] rfl

private theorem slice_250 : ∀ n, 958 ≤ n → n < 960 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 958 [71955, 57915] rfl

private theorem slice_251 : ∀ n, 960 ≤ n → n < 961 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 960 [61710] rfl

private theorem slice_252 : ∀ n, 961 ≤ n → n < 963 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 961 [90465, 49980] rfl

private theorem slice_253 : ∀ n, 963 ≤ n → n < 965 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 963 [60900, 73515] rfl

private theorem slice_254 : ∀ n, 965 ≤ n → n < 966 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 965 [77610] rfl

private theorem slice_255 : ∀ n, 966 ≤ n → n < 967 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 966 [87435] rfl

private theorem slice_256 : ∀ n, 967 ≤ n → n < 968 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 967 [79035] rfl

private theorem slice_257 : ∀ n, 968 ≤ n → n < 969 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 968 [80340] rfl

private theorem slice_258 : ∀ n, 969 ≤ n → n < 971 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 969 [86505, 53550] rfl

private theorem slice_259 : ∀ n, 971 ≤ n → n < 972 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 971 [82620] rfl

private theorem slice_260 : ∀ n, 972 ≤ n → n < 974 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 972 [66675, 57960] rfl

private theorem slice_261 : ∀ n, 974 ≤ n → n < 976 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 974 [64995, 74613] rfl

private theorem slice_262 : ∀ n, 976 ≤ n → n < 977 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 976 [72150] rfl

private theorem slice_263 : ∀ n, 977 ≤ n → n < 978 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 977 [77715] rfl

private theorem slice_264 : ∀ n, 978 ≤ n → n < 979 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 978 [84360] rfl

private theorem slice_265 : ∀ n, 979 ≤ n → n < 981 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 979 [70950, 64785] rfl

private theorem slice_266 : ∀ n, 981 ≤ n → n < 983 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 981 [53865, 62580] rfl

private theorem slice_267 : ∀ n, 983 ≤ n → n < 984 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 983 [60270] rfl

private theorem slice_268 : ∀ n, 984 ≤ n → n < 985 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 984 [86925] rfl

private theorem slice_269 : ∀ n, 985 ≤ n → n < 987 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 985 [74415, 63630] rfl

private theorem slice_270 : ∀ n, 987 ≤ n → n < 989 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 987 [57120, 76725] rfl

private theorem slice_271 : ∀ n, 989 ≤ n → n < 991 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 989 [73590, 65940] rfl

private theorem slice_272 : ∀ n, 991 ≤ n → n < 992 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 991 [93195] rfl

private theorem slice_273 : ∀ n, 992 ≤ n → n < 994 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 992 [65310, 63210] rfl

private theorem slice_274 : ∀ n, 994 ≤ n → n < 996 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 994 [59220, 67515] rfl

private theorem slice_275 : ∀ n, 996 ≤ n → n < 997 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 996 [65415] rfl

private theorem slice_276 : ∀ n, 997 ≤ n → n < 998 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 997 [83985] rfl

private theorem slice_277 : ∀ n, 998 ≤ n → n < 999 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 998 [89175] rfl

private theorem slice_278 : ∀ n, 999 ≤ n → n < 1000 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 999 [84435] rfl

private theorem slice_279 : ∀ n, 1000 ≤ n → n < 1001 → ∃ k : ℕ, 0 < k ∧ b k = n :=
  checkSlice_sound 1000 [65730] rfl

private theorem comb_0_0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 40) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 20 then slice_0 n h1 h else slice_1 n (by omega) h2

private theorem comb_0_1 (n : ℕ) (h1 : 40 ≤ n) (h2 : n < 80) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 60 then slice_2 n h1 h else slice_3 n (by omega) h2

private theorem comb_0_2 (n : ℕ) (h1 : 80 ≤ n) (h2 : n < 120) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 100 then slice_4 n h1 h else slice_5 n (by omega) h2

private theorem comb_0_3 (n : ℕ) (h1 : 120 ≤ n) (h2 : n < 160) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 140 then slice_6 n h1 h else slice_7 n (by omega) h2

private theorem comb_0_4 (n : ℕ) (h1 : 160 ≤ n) (h2 : n < 192) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 177 then slice_8 n h1 h else slice_9 n (by omega) h2

private theorem comb_0_5 (n : ℕ) (h1 : 192 ≤ n) (h2 : n < 219) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 207 then slice_10 n h1 h else slice_11 n (by omega) h2

private theorem comb_0_6 (n : ℕ) (h1 : 219 ≤ n) (h2 : n < 242) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 230 then slice_12 n h1 h else slice_13 n (by omega) h2

private theorem comb_0_7 (n : ℕ) (h1 : 242 ≤ n) (h2 : n < 263) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 253 then slice_14 n h1 h else slice_15 n (by omega) h2

private theorem comb_0_8 (n : ℕ) (h1 : 263 ≤ n) (h2 : n < 281) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 272 then slice_16 n h1 h else slice_17 n (by omega) h2

private theorem comb_0_9 (n : ℕ) (h1 : 281 ≤ n) (h2 : n < 299) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 290 then slice_18 n h1 h else slice_19 n (by omega) h2

private theorem comb_0_10 (n : ℕ) (h1 : 299 ≤ n) (h2 : n < 315) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 306 then slice_20 n h1 h else slice_21 n (by omega) h2

private theorem comb_0_11 (n : ℕ) (h1 : 315 ≤ n) (h2 : n < 329) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 322 then slice_22 n h1 h else slice_23 n (by omega) h2

private theorem comb_0_12 (n : ℕ) (h1 : 329 ≤ n) (h2 : n < 343) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 336 then slice_24 n h1 h else slice_25 n (by omega) h2

private theorem comb_0_13 (n : ℕ) (h1 : 343 ≤ n) (h2 : n < 357) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 350 then slice_26 n h1 h else slice_27 n (by omega) h2

private theorem comb_0_14 (n : ℕ) (h1 : 357 ≤ n) (h2 : n < 370) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 364 then slice_28 n h1 h else slice_29 n (by omega) h2

private theorem comb_0_15 (n : ℕ) (h1 : 370 ≤ n) (h2 : n < 383) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 376 then slice_30 n h1 h else slice_31 n (by omega) h2

private theorem comb_0_16 (n : ℕ) (h1 : 383 ≤ n) (h2 : n < 396) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 390 then slice_32 n h1 h else slice_33 n (by omega) h2

private theorem comb_0_17 (n : ℕ) (h1 : 396 ≤ n) (h2 : n < 407) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 401 then slice_34 n h1 h else slice_35 n (by omega) h2

private theorem comb_0_18 (n : ℕ) (h1 : 407 ≤ n) (h2 : n < 418) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 412 then slice_36 n h1 h else slice_37 n (by omega) h2

private theorem comb_0_19 (n : ℕ) (h1 : 418 ≤ n) (h2 : n < 428) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 423 then slice_38 n h1 h else slice_39 n (by omega) h2

private theorem comb_0_20 (n : ℕ) (h1 : 428 ≤ n) (h2 : n < 439) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 433 then slice_40 n h1 h else slice_41 n (by omega) h2

private theorem comb_0_21 (n : ℕ) (h1 : 439 ≤ n) (h2 : n < 447) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 443 then slice_42 n h1 h else slice_43 n (by omega) h2

private theorem comb_0_22 (n : ℕ) (h1 : 447 ≤ n) (h2 : n < 456) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 451 then slice_44 n h1 h else slice_45 n (by omega) h2

private theorem comb_0_23 (n : ℕ) (h1 : 456 ≤ n) (h2 : n < 464) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 460 then slice_46 n h1 h else slice_47 n (by omega) h2

private theorem comb_0_24 (n : ℕ) (h1 : 464 ≤ n) (h2 : n < 473) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 469 then slice_48 n h1 h else slice_49 n (by omega) h2

private theorem comb_0_25 (n : ℕ) (h1 : 473 ≤ n) (h2 : n < 483) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 478 then slice_50 n h1 h else slice_51 n (by omega) h2

private theorem comb_0_26 (n : ℕ) (h1 : 483 ≤ n) (h2 : n < 492) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 488 then slice_52 n h1 h else slice_53 n (by omega) h2

private theorem comb_0_27 (n : ℕ) (h1 : 492 ≤ n) (h2 : n < 501) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 497 then slice_54 n h1 h else slice_55 n (by omega) h2

private theorem comb_0_28 (n : ℕ) (h1 : 501 ≤ n) (h2 : n < 510) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 505 then slice_56 n h1 h else slice_57 n (by omega) h2

private theorem comb_0_29 (n : ℕ) (h1 : 510 ≤ n) (h2 : n < 518) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 514 then slice_58 n h1 h else slice_59 n (by omega) h2

private theorem comb_0_30 (n : ℕ) (h1 : 518 ≤ n) (h2 : n < 526) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 522 then slice_60 n h1 h else slice_61 n (by omega) h2

private theorem comb_0_31 (n : ℕ) (h1 : 526 ≤ n) (h2 : n < 534) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 530 then slice_62 n h1 h else slice_63 n (by omega) h2

private theorem comb_0_32 (n : ℕ) (h1 : 534 ≤ n) (h2 : n < 541) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 538 then slice_64 n h1 h else slice_65 n (by omega) h2

private theorem comb_0_33 (n : ℕ) (h1 : 541 ≤ n) (h2 : n < 548) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 545 then slice_66 n h1 h else slice_67 n (by omega) h2

private theorem comb_0_34 (n : ℕ) (h1 : 548 ≤ n) (h2 : n < 555) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 551 then slice_68 n h1 h else slice_69 n (by omega) h2

private theorem comb_0_35 (n : ℕ) (h1 : 555 ≤ n) (h2 : n < 561) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 558 then slice_70 n h1 h else slice_71 n (by omega) h2

private theorem comb_0_36 (n : ℕ) (h1 : 561 ≤ n) (h2 : n < 568) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 565 then slice_72 n h1 h else slice_73 n (by omega) h2

private theorem comb_0_37 (n : ℕ) (h1 : 568 ≤ n) (h2 : n < 574) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 571 then slice_74 n h1 h else slice_75 n (by omega) h2

private theorem comb_0_38 (n : ℕ) (h1 : 574 ≤ n) (h2 : n < 582) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 578 then slice_76 n h1 h else slice_77 n (by omega) h2

private theorem comb_0_39 (n : ℕ) (h1 : 582 ≤ n) (h2 : n < 589) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 585 then slice_78 n h1 h else slice_79 n (by omega) h2

private theorem comb_0_40 (n : ℕ) (h1 : 589 ≤ n) (h2 : n < 596) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 592 then slice_80 n h1 h else slice_81 n (by omega) h2

private theorem comb_0_41 (n : ℕ) (h1 : 596 ≤ n) (h2 : n < 602) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 599 then slice_82 n h1 h else slice_83 n (by omega) h2

private theorem comb_0_42 (n : ℕ) (h1 : 602 ≤ n) (h2 : n < 609) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 606 then slice_84 n h1 h else slice_85 n (by omega) h2

private theorem comb_0_43 (n : ℕ) (h1 : 609 ≤ n) (h2 : n < 615) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 612 then slice_86 n h1 h else slice_87 n (by omega) h2

private theorem comb_0_44 (n : ℕ) (h1 : 615 ≤ n) (h2 : n < 621) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 618 then slice_88 n h1 h else slice_89 n (by omega) h2

private theorem comb_0_45 (n : ℕ) (h1 : 621 ≤ n) (h2 : n < 627) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 624 then slice_90 n h1 h else slice_91 n (by omega) h2

private theorem comb_0_46 (n : ℕ) (h1 : 627 ≤ n) (h2 : n < 633) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 630 then slice_92 n h1 h else slice_93 n (by omega) h2

private theorem comb_0_47 (n : ℕ) (h1 : 633 ≤ n) (h2 : n < 639) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 636 then slice_94 n h1 h else slice_95 n (by omega) h2

private theorem comb_0_48 (n : ℕ) (h1 : 639 ≤ n) (h2 : n < 645) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 642 then slice_96 n h1 h else slice_97 n (by omega) h2

private theorem comb_0_49 (n : ℕ) (h1 : 645 ≤ n) (h2 : n < 650) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 648 then slice_98 n h1 h else slice_99 n (by omega) h2

private theorem comb_0_50 (n : ℕ) (h1 : 650 ≤ n) (h2 : n < 656) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 653 then slice_100 n h1 h else slice_101 n (by omega) h2

private theorem comb_0_51 (n : ℕ) (h1 : 656 ≤ n) (h2 : n < 662) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 659 then slice_102 n h1 h else slice_103 n (by omega) h2

private theorem comb_0_52 (n : ℕ) (h1 : 662 ≤ n) (h2 : n < 667) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 665 then slice_104 n h1 h else slice_105 n (by omega) h2

private theorem comb_0_53 (n : ℕ) (h1 : 667 ≤ n) (h2 : n < 672) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 669 then slice_106 n h1 h else slice_107 n (by omega) h2

private theorem comb_0_54 (n : ℕ) (h1 : 672 ≤ n) (h2 : n < 676) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 674 then slice_108 n h1 h else slice_109 n (by omega) h2

private theorem comb_0_55 (n : ℕ) (h1 : 676 ≤ n) (h2 : n < 682) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 679 then slice_110 n h1 h else slice_111 n (by omega) h2

private theorem comb_0_56 (n : ℕ) (h1 : 682 ≤ n) (h2 : n < 687) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 684 then slice_112 n h1 h else slice_113 n (by omega) h2

private theorem comb_0_57 (n : ℕ) (h1 : 687 ≤ n) (h2 : n < 693) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 690 then slice_114 n h1 h else slice_115 n (by omega) h2

private theorem comb_0_58 (n : ℕ) (h1 : 693 ≤ n) (h2 : n < 699) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 696 then slice_116 n h1 h else slice_117 n (by omega) h2

private theorem comb_0_59 (n : ℕ) (h1 : 699 ≤ n) (h2 : n < 704) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 701 then slice_118 n h1 h else slice_119 n (by omega) h2

private theorem comb_0_60 (n : ℕ) (h1 : 704 ≤ n) (h2 : n < 710) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 707 then slice_120 n h1 h else slice_121 n (by omega) h2

private theorem comb_0_61 (n : ℕ) (h1 : 710 ≤ n) (h2 : n < 714) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 712 then slice_122 n h1 h else slice_123 n (by omega) h2

private theorem comb_0_62 (n : ℕ) (h1 : 714 ≤ n) (h2 : n < 719) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 717 then slice_124 n h1 h else slice_125 n (by omega) h2

private theorem comb_0_63 (n : ℕ) (h1 : 719 ≤ n) (h2 : n < 724) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 722 then slice_126 n h1 h else slice_127 n (by omega) h2

private theorem comb_0_64 (n : ℕ) (h1 : 724 ≤ n) (h2 : n < 729) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 726 then slice_128 n h1 h else slice_129 n (by omega) h2

private theorem comb_0_65 (n : ℕ) (h1 : 729 ≤ n) (h2 : n < 733) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 731 then slice_130 n h1 h else slice_131 n (by omega) h2

private theorem comb_0_66 (n : ℕ) (h1 : 733 ≤ n) (h2 : n < 738) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 736 then slice_132 n h1 h else slice_133 n (by omega) h2

private theorem comb_0_67 (n : ℕ) (h1 : 738 ≤ n) (h2 : n < 742) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 740 then slice_134 n h1 h else slice_135 n (by omega) h2

private theorem comb_0_68 (n : ℕ) (h1 : 742 ≤ n) (h2 : n < 746) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 744 then slice_136 n h1 h else slice_137 n (by omega) h2

private theorem comb_0_69 (n : ℕ) (h1 : 746 ≤ n) (h2 : n < 750) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 748 then slice_138 n h1 h else slice_139 n (by omega) h2

private theorem comb_0_70 (n : ℕ) (h1 : 750 ≤ n) (h2 : n < 755) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 752 then slice_140 n h1 h else slice_141 n (by omega) h2

private theorem comb_0_71 (n : ℕ) (h1 : 755 ≤ n) (h2 : n < 760) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 758 then slice_142 n h1 h else slice_143 n (by omega) h2

private theorem comb_0_72 (n : ℕ) (h1 : 760 ≤ n) (h2 : n < 765) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 762 then slice_144 n h1 h else slice_145 n (by omega) h2

private theorem comb_0_73 (n : ℕ) (h1 : 765 ≤ n) (h2 : n < 769) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 767 then slice_146 n h1 h else slice_147 n (by omega) h2

private theorem comb_0_74 (n : ℕ) (h1 : 769 ≤ n) (h2 : n < 774) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 772 then slice_148 n h1 h else slice_149 n (by omega) h2

private theorem comb_0_75 (n : ℕ) (h1 : 774 ≤ n) (h2 : n < 778) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 776 then slice_150 n h1 h else slice_151 n (by omega) h2

private theorem comb_0_76 (n : ℕ) (h1 : 778 ≤ n) (h2 : n < 782) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 780 then slice_152 n h1 h else slice_153 n (by omega) h2

private theorem comb_0_77 (n : ℕ) (h1 : 782 ≤ n) (h2 : n < 786) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 784 then slice_154 n h1 h else slice_155 n (by omega) h2

private theorem comb_0_78 (n : ℕ) (h1 : 786 ≤ n) (h2 : n < 790) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 788 then slice_156 n h1 h else slice_157 n (by omega) h2

private theorem comb_0_79 (n : ℕ) (h1 : 790 ≤ n) (h2 : n < 795) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 792 then slice_158 n h1 h else slice_159 n (by omega) h2

private theorem comb_0_80 (n : ℕ) (h1 : 795 ≤ n) (h2 : n < 799) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 797 then slice_160 n h1 h else slice_161 n (by omega) h2

private theorem comb_0_81 (n : ℕ) (h1 : 799 ≤ n) (h2 : n < 803) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 801 then slice_162 n h1 h else slice_163 n (by omega) h2

private theorem comb_0_82 (n : ℕ) (h1 : 803 ≤ n) (h2 : n < 806) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 804 then slice_164 n h1 h else slice_165 n (by omega) h2

private theorem comb_0_83 (n : ℕ) (h1 : 806 ≤ n) (h2 : n < 810) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 808 then slice_166 n h1 h else slice_167 n (by omega) h2

private theorem comb_0_84 (n : ℕ) (h1 : 810 ≤ n) (h2 : n < 814) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 812 then slice_168 n h1 h else slice_169 n (by omega) h2

private theorem comb_0_85 (n : ℕ) (h1 : 814 ≤ n) (h2 : n < 818) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 816 then slice_170 n h1 h else slice_171 n (by omega) h2

private theorem comb_0_86 (n : ℕ) (h1 : 818 ≤ n) (h2 : n < 823) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 821 then slice_172 n h1 h else slice_173 n (by omega) h2

private theorem comb_0_87 (n : ℕ) (h1 : 823 ≤ n) (h2 : n < 827) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 825 then slice_174 n h1 h else slice_175 n (by omega) h2

private theorem comb_0_88 (n : ℕ) (h1 : 827 ≤ n) (h2 : n < 831) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 829 then slice_176 n h1 h else slice_177 n (by omega) h2

private theorem comb_0_89 (n : ℕ) (h1 : 831 ≤ n) (h2 : n < 835) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 833 then slice_178 n h1 h else slice_179 n (by omega) h2

private theorem comb_0_90 (n : ℕ) (h1 : 835 ≤ n) (h2 : n < 839) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 837 then slice_180 n h1 h else slice_181 n (by omega) h2

private theorem comb_0_91 (n : ℕ) (h1 : 839 ≤ n) (h2 : n < 843) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 841 then slice_182 n h1 h else slice_183 n (by omega) h2

private theorem comb_0_92 (n : ℕ) (h1 : 843 ≤ n) (h2 : n < 847) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 845 then slice_184 n h1 h else slice_185 n (by omega) h2

private theorem comb_0_93 (n : ℕ) (h1 : 847 ≤ n) (h2 : n < 851) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 849 then slice_186 n h1 h else slice_187 n (by omega) h2

private theorem comb_0_94 (n : ℕ) (h1 : 851 ≤ n) (h2 : n < 854) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 852 then slice_188 n h1 h else slice_189 n (by omega) h2

private theorem comb_0_95 (n : ℕ) (h1 : 854 ≤ n) (h2 : n < 858) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 856 then slice_190 n h1 h else slice_191 n (by omega) h2

private theorem comb_0_96 (n : ℕ) (h1 : 858 ≤ n) (h2 : n < 862) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 860 then slice_192 n h1 h else slice_193 n (by omega) h2

private theorem comb_0_97 (n : ℕ) (h1 : 862 ≤ n) (h2 : n < 866) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 864 then slice_194 n h1 h else slice_195 n (by omega) h2

private theorem comb_0_98 (n : ℕ) (h1 : 866 ≤ n) (h2 : n < 869) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 868 then slice_196 n h1 h else slice_197 n (by omega) h2

private theorem comb_0_99 (n : ℕ) (h1 : 869 ≤ n) (h2 : n < 872) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 870 then slice_198 n h1 h else slice_199 n (by omega) h2

private theorem comb_0_100 (n : ℕ) (h1 : 872 ≤ n) (h2 : n < 876) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 874 then slice_200 n h1 h else slice_201 n (by omega) h2

private theorem comb_0_101 (n : ℕ) (h1 : 876 ≤ n) (h2 : n < 878) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 877 then slice_202 n h1 h else slice_203 n (by omega) h2

private theorem comb_0_102 (n : ℕ) (h1 : 878 ≤ n) (h2 : n < 880) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 879 then slice_204 n h1 h else slice_205 n (by omega) h2

private theorem comb_0_103 (n : ℕ) (h1 : 880 ≤ n) (h2 : n < 884) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 882 then slice_206 n h1 h else slice_207 n (by omega) h2

private theorem comb_0_104 (n : ℕ) (h1 : 884 ≤ n) (h2 : n < 888) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 886 then slice_208 n h1 h else slice_209 n (by omega) h2

private theorem comb_0_105 (n : ℕ) (h1 : 888 ≤ n) (h2 : n < 892) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 890 then slice_210 n h1 h else slice_211 n (by omega) h2

private theorem comb_0_106 (n : ℕ) (h1 : 892 ≤ n) (h2 : n < 896) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 894 then slice_212 n h1 h else slice_213 n (by omega) h2

private theorem comb_0_107 (n : ℕ) (h1 : 896 ≤ n) (h2 : n < 900) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 898 then slice_214 n h1 h else slice_215 n (by omega) h2

private theorem comb_0_108 (n : ℕ) (h1 : 900 ≤ n) (h2 : n < 904) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 902 then slice_216 n h1 h else slice_217 n (by omega) h2

private theorem comb_0_109 (n : ℕ) (h1 : 904 ≤ n) (h2 : n < 907) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 906 then slice_218 n h1 h else slice_219 n (by omega) h2

private theorem comb_0_110 (n : ℕ) (h1 : 907 ≤ n) (h2 : n < 910) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 909 then slice_220 n h1 h else slice_221 n (by omega) h2

private theorem comb_0_111 (n : ℕ) (h1 : 910 ≤ n) (h2 : n < 913) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 911 then slice_222 n h1 h else slice_223 n (by omega) h2

private theorem comb_0_112 (n : ℕ) (h1 : 913 ≤ n) (h2 : n < 917) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 915 then slice_224 n h1 h else slice_225 n (by omega) h2

private theorem comb_0_113 (n : ℕ) (h1 : 917 ≤ n) (h2 : n < 921) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 919 then slice_226 n h1 h else slice_227 n (by omega) h2

private theorem comb_0_114 (n : ℕ) (h1 : 921 ≤ n) (h2 : n < 925) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 923 then slice_228 n h1 h else slice_229 n (by omega) h2

private theorem comb_0_115 (n : ℕ) (h1 : 925 ≤ n) (h2 : n < 928) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 927 then slice_230 n h1 h else slice_231 n (by omega) h2

private theorem comb_0_116 (n : ℕ) (h1 : 928 ≤ n) (h2 : n < 931) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 929 then slice_232 n h1 h else slice_233 n (by omega) h2

private theorem comb_0_117 (n : ℕ) (h1 : 931 ≤ n) (h2 : n < 935) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 933 then slice_234 n h1 h else slice_235 n (by omega) h2

private theorem comb_0_118 (n : ℕ) (h1 : 935 ≤ n) (h2 : n < 939) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 937 then slice_236 n h1 h else slice_237 n (by omega) h2

private theorem comb_0_119 (n : ℕ) (h1 : 939 ≤ n) (h2 : n < 943) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 941 then slice_238 n h1 h else slice_239 n (by omega) h2

private theorem comb_0_120 (n : ℕ) (h1 : 943 ≤ n) (h2 : n < 945) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 944 then slice_240 n h1 h else slice_241 n (by omega) h2

private theorem comb_0_121 (n : ℕ) (h1 : 945 ≤ n) (h2 : n < 948) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 946 then slice_242 n h1 h else slice_243 n (by omega) h2

private theorem comb_0_122 (n : ℕ) (h1 : 948 ≤ n) (h2 : n < 951) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 949 then slice_244 n h1 h else slice_245 n (by omega) h2

private theorem comb_0_123 (n : ℕ) (h1 : 951 ≤ n) (h2 : n < 955) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 953 then slice_246 n h1 h else slice_247 n (by omega) h2

private theorem comb_0_124 (n : ℕ) (h1 : 955 ≤ n) (h2 : n < 958) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 957 then slice_248 n h1 h else slice_249 n (by omega) h2

private theorem comb_0_125 (n : ℕ) (h1 : 958 ≤ n) (h2 : n < 961) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 960 then slice_250 n h1 h else slice_251 n (by omega) h2

private theorem comb_0_126 (n : ℕ) (h1 : 961 ≤ n) (h2 : n < 965) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 963 then slice_252 n h1 h else slice_253 n (by omega) h2

private theorem comb_0_127 (n : ℕ) (h1 : 965 ≤ n) (h2 : n < 967) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 966 then slice_254 n h1 h else slice_255 n (by omega) h2

private theorem comb_0_128 (n : ℕ) (h1 : 967 ≤ n) (h2 : n < 969) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 968 then slice_256 n h1 h else slice_257 n (by omega) h2

private theorem comb_0_129 (n : ℕ) (h1 : 969 ≤ n) (h2 : n < 972) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 971 then slice_258 n h1 h else slice_259 n (by omega) h2

private theorem comb_0_130 (n : ℕ) (h1 : 972 ≤ n) (h2 : n < 976) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 974 then slice_260 n h1 h else slice_261 n (by omega) h2

private theorem comb_0_131 (n : ℕ) (h1 : 976 ≤ n) (h2 : n < 978) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 977 then slice_262 n h1 h else slice_263 n (by omega) h2

private theorem comb_0_132 (n : ℕ) (h1 : 978 ≤ n) (h2 : n < 981) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 979 then slice_264 n h1 h else slice_265 n (by omega) h2

private theorem comb_0_133 (n : ℕ) (h1 : 981 ≤ n) (h2 : n < 984) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 983 then slice_266 n h1 h else slice_267 n (by omega) h2

private theorem comb_0_134 (n : ℕ) (h1 : 984 ≤ n) (h2 : n < 987) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 985 then slice_268 n h1 h else slice_269 n (by omega) h2

private theorem comb_0_135 (n : ℕ) (h1 : 987 ≤ n) (h2 : n < 991) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 989 then slice_270 n h1 h else slice_271 n (by omega) h2

private theorem comb_0_136 (n : ℕ) (h1 : 991 ≤ n) (h2 : n < 994) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 992 then slice_272 n h1 h else slice_273 n (by omega) h2

private theorem comb_0_137 (n : ℕ) (h1 : 994 ≤ n) (h2 : n < 997) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 996 then slice_274 n h1 h else slice_275 n (by omega) h2

private theorem comb_0_138 (n : ℕ) (h1 : 997 ≤ n) (h2 : n < 999) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 998 then slice_276 n h1 h else slice_277 n (by omega) h2

private theorem comb_0_139 (n : ℕ) (h1 : 999 ≤ n) (h2 : n < 1001) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 1000 then slice_278 n h1 h else slice_279 n (by omega) h2

private theorem comb_1_0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 80) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 40 then comb_0_0 n h1 h else comb_0_1 n (by omega) h2

private theorem comb_1_1 (n : ℕ) (h1 : 80 ≤ n) (h2 : n < 160) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 120 then comb_0_2 n h1 h else comb_0_3 n (by omega) h2

private theorem comb_1_2 (n : ℕ) (h1 : 160 ≤ n) (h2 : n < 219) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 192 then comb_0_4 n h1 h else comb_0_5 n (by omega) h2

private theorem comb_1_3 (n : ℕ) (h1 : 219 ≤ n) (h2 : n < 263) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 242 then comb_0_6 n h1 h else comb_0_7 n (by omega) h2

private theorem comb_1_4 (n : ℕ) (h1 : 263 ≤ n) (h2 : n < 299) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 281 then comb_0_8 n h1 h else comb_0_9 n (by omega) h2

private theorem comb_1_5 (n : ℕ) (h1 : 299 ≤ n) (h2 : n < 329) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 315 then comb_0_10 n h1 h else comb_0_11 n (by omega) h2

private theorem comb_1_6 (n : ℕ) (h1 : 329 ≤ n) (h2 : n < 357) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 343 then comb_0_12 n h1 h else comb_0_13 n (by omega) h2

private theorem comb_1_7 (n : ℕ) (h1 : 357 ≤ n) (h2 : n < 383) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 370 then comb_0_14 n h1 h else comb_0_15 n (by omega) h2

private theorem comb_1_8 (n : ℕ) (h1 : 383 ≤ n) (h2 : n < 407) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 396 then comb_0_16 n h1 h else comb_0_17 n (by omega) h2

private theorem comb_1_9 (n : ℕ) (h1 : 407 ≤ n) (h2 : n < 428) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 418 then comb_0_18 n h1 h else comb_0_19 n (by omega) h2

private theorem comb_1_10 (n : ℕ) (h1 : 428 ≤ n) (h2 : n < 447) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 439 then comb_0_20 n h1 h else comb_0_21 n (by omega) h2

private theorem comb_1_11 (n : ℕ) (h1 : 447 ≤ n) (h2 : n < 464) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 456 then comb_0_22 n h1 h else comb_0_23 n (by omega) h2

private theorem comb_1_12 (n : ℕ) (h1 : 464 ≤ n) (h2 : n < 483) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 473 then comb_0_24 n h1 h else comb_0_25 n (by omega) h2

private theorem comb_1_13 (n : ℕ) (h1 : 483 ≤ n) (h2 : n < 501) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 492 then comb_0_26 n h1 h else comb_0_27 n (by omega) h2

private theorem comb_1_14 (n : ℕ) (h1 : 501 ≤ n) (h2 : n < 518) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 510 then comb_0_28 n h1 h else comb_0_29 n (by omega) h2

private theorem comb_1_15 (n : ℕ) (h1 : 518 ≤ n) (h2 : n < 534) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 526 then comb_0_30 n h1 h else comb_0_31 n (by omega) h2

private theorem comb_1_16 (n : ℕ) (h1 : 534 ≤ n) (h2 : n < 548) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 541 then comb_0_32 n h1 h else comb_0_33 n (by omega) h2

private theorem comb_1_17 (n : ℕ) (h1 : 548 ≤ n) (h2 : n < 561) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 555 then comb_0_34 n h1 h else comb_0_35 n (by omega) h2

private theorem comb_1_18 (n : ℕ) (h1 : 561 ≤ n) (h2 : n < 574) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 568 then comb_0_36 n h1 h else comb_0_37 n (by omega) h2

private theorem comb_1_19 (n : ℕ) (h1 : 574 ≤ n) (h2 : n < 589) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 582 then comb_0_38 n h1 h else comb_0_39 n (by omega) h2

private theorem comb_1_20 (n : ℕ) (h1 : 589 ≤ n) (h2 : n < 602) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 596 then comb_0_40 n h1 h else comb_0_41 n (by omega) h2

private theorem comb_1_21 (n : ℕ) (h1 : 602 ≤ n) (h2 : n < 615) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 609 then comb_0_42 n h1 h else comb_0_43 n (by omega) h2

private theorem comb_1_22 (n : ℕ) (h1 : 615 ≤ n) (h2 : n < 627) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 621 then comb_0_44 n h1 h else comb_0_45 n (by omega) h2

private theorem comb_1_23 (n : ℕ) (h1 : 627 ≤ n) (h2 : n < 639) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 633 then comb_0_46 n h1 h else comb_0_47 n (by omega) h2

private theorem comb_1_24 (n : ℕ) (h1 : 639 ≤ n) (h2 : n < 650) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 645 then comb_0_48 n h1 h else comb_0_49 n (by omega) h2

private theorem comb_1_25 (n : ℕ) (h1 : 650 ≤ n) (h2 : n < 662) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 656 then comb_0_50 n h1 h else comb_0_51 n (by omega) h2

private theorem comb_1_26 (n : ℕ) (h1 : 662 ≤ n) (h2 : n < 672) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 667 then comb_0_52 n h1 h else comb_0_53 n (by omega) h2

private theorem comb_1_27 (n : ℕ) (h1 : 672 ≤ n) (h2 : n < 682) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 676 then comb_0_54 n h1 h else comb_0_55 n (by omega) h2

private theorem comb_1_28 (n : ℕ) (h1 : 682 ≤ n) (h2 : n < 693) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 687 then comb_0_56 n h1 h else comb_0_57 n (by omega) h2

private theorem comb_1_29 (n : ℕ) (h1 : 693 ≤ n) (h2 : n < 704) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 699 then comb_0_58 n h1 h else comb_0_59 n (by omega) h2

private theorem comb_1_30 (n : ℕ) (h1 : 704 ≤ n) (h2 : n < 714) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 710 then comb_0_60 n h1 h else comb_0_61 n (by omega) h2

private theorem comb_1_31 (n : ℕ) (h1 : 714 ≤ n) (h2 : n < 724) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 719 then comb_0_62 n h1 h else comb_0_63 n (by omega) h2

private theorem comb_1_32 (n : ℕ) (h1 : 724 ≤ n) (h2 : n < 733) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 729 then comb_0_64 n h1 h else comb_0_65 n (by omega) h2

private theorem comb_1_33 (n : ℕ) (h1 : 733 ≤ n) (h2 : n < 742) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 738 then comb_0_66 n h1 h else comb_0_67 n (by omega) h2

private theorem comb_1_34 (n : ℕ) (h1 : 742 ≤ n) (h2 : n < 750) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 746 then comb_0_68 n h1 h else comb_0_69 n (by omega) h2

private theorem comb_1_35 (n : ℕ) (h1 : 750 ≤ n) (h2 : n < 760) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 755 then comb_0_70 n h1 h else comb_0_71 n (by omega) h2

private theorem comb_1_36 (n : ℕ) (h1 : 760 ≤ n) (h2 : n < 769) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 765 then comb_0_72 n h1 h else comb_0_73 n (by omega) h2

private theorem comb_1_37 (n : ℕ) (h1 : 769 ≤ n) (h2 : n < 778) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 774 then comb_0_74 n h1 h else comb_0_75 n (by omega) h2

private theorem comb_1_38 (n : ℕ) (h1 : 778 ≤ n) (h2 : n < 786) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 782 then comb_0_76 n h1 h else comb_0_77 n (by omega) h2

private theorem comb_1_39 (n : ℕ) (h1 : 786 ≤ n) (h2 : n < 795) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 790 then comb_0_78 n h1 h else comb_0_79 n (by omega) h2

private theorem comb_1_40 (n : ℕ) (h1 : 795 ≤ n) (h2 : n < 803) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 799 then comb_0_80 n h1 h else comb_0_81 n (by omega) h2

private theorem comb_1_41 (n : ℕ) (h1 : 803 ≤ n) (h2 : n < 810) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 806 then comb_0_82 n h1 h else comb_0_83 n (by omega) h2

private theorem comb_1_42 (n : ℕ) (h1 : 810 ≤ n) (h2 : n < 818) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 814 then comb_0_84 n h1 h else comb_0_85 n (by omega) h2

private theorem comb_1_43 (n : ℕ) (h1 : 818 ≤ n) (h2 : n < 827) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 823 then comb_0_86 n h1 h else comb_0_87 n (by omega) h2

private theorem comb_1_44 (n : ℕ) (h1 : 827 ≤ n) (h2 : n < 835) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 831 then comb_0_88 n h1 h else comb_0_89 n (by omega) h2

private theorem comb_1_45 (n : ℕ) (h1 : 835 ≤ n) (h2 : n < 843) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 839 then comb_0_90 n h1 h else comb_0_91 n (by omega) h2

private theorem comb_1_46 (n : ℕ) (h1 : 843 ≤ n) (h2 : n < 851) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 847 then comb_0_92 n h1 h else comb_0_93 n (by omega) h2

private theorem comb_1_47 (n : ℕ) (h1 : 851 ≤ n) (h2 : n < 858) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 854 then comb_0_94 n h1 h else comb_0_95 n (by omega) h2

private theorem comb_1_48 (n : ℕ) (h1 : 858 ≤ n) (h2 : n < 866) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 862 then comb_0_96 n h1 h else comb_0_97 n (by omega) h2

private theorem comb_1_49 (n : ℕ) (h1 : 866 ≤ n) (h2 : n < 872) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 869 then comb_0_98 n h1 h else comb_0_99 n (by omega) h2

private theorem comb_1_50 (n : ℕ) (h1 : 872 ≤ n) (h2 : n < 878) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 876 then comb_0_100 n h1 h else comb_0_101 n (by omega) h2

private theorem comb_1_51 (n : ℕ) (h1 : 878 ≤ n) (h2 : n < 884) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 880 then comb_0_102 n h1 h else comb_0_103 n (by omega) h2

private theorem comb_1_52 (n : ℕ) (h1 : 884 ≤ n) (h2 : n < 892) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 888 then comb_0_104 n h1 h else comb_0_105 n (by omega) h2

private theorem comb_1_53 (n : ℕ) (h1 : 892 ≤ n) (h2 : n < 900) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 896 then comb_0_106 n h1 h else comb_0_107 n (by omega) h2

private theorem comb_1_54 (n : ℕ) (h1 : 900 ≤ n) (h2 : n < 907) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 904 then comb_0_108 n h1 h else comb_0_109 n (by omega) h2

private theorem comb_1_55 (n : ℕ) (h1 : 907 ≤ n) (h2 : n < 913) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 910 then comb_0_110 n h1 h else comb_0_111 n (by omega) h2

private theorem comb_1_56 (n : ℕ) (h1 : 913 ≤ n) (h2 : n < 921) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 917 then comb_0_112 n h1 h else comb_0_113 n (by omega) h2

private theorem comb_1_57 (n : ℕ) (h1 : 921 ≤ n) (h2 : n < 928) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 925 then comb_0_114 n h1 h else comb_0_115 n (by omega) h2

private theorem comb_1_58 (n : ℕ) (h1 : 928 ≤ n) (h2 : n < 935) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 931 then comb_0_116 n h1 h else comb_0_117 n (by omega) h2

private theorem comb_1_59 (n : ℕ) (h1 : 935 ≤ n) (h2 : n < 943) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 939 then comb_0_118 n h1 h else comb_0_119 n (by omega) h2

private theorem comb_1_60 (n : ℕ) (h1 : 943 ≤ n) (h2 : n < 948) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 945 then comb_0_120 n h1 h else comb_0_121 n (by omega) h2

private theorem comb_1_61 (n : ℕ) (h1 : 948 ≤ n) (h2 : n < 955) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 951 then comb_0_122 n h1 h else comb_0_123 n (by omega) h2

private theorem comb_1_62 (n : ℕ) (h1 : 955 ≤ n) (h2 : n < 961) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 958 then comb_0_124 n h1 h else comb_0_125 n (by omega) h2

private theorem comb_1_63 (n : ℕ) (h1 : 961 ≤ n) (h2 : n < 967) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 965 then comb_0_126 n h1 h else comb_0_127 n (by omega) h2

private theorem comb_1_64 (n : ℕ) (h1 : 967 ≤ n) (h2 : n < 972) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 969 then comb_0_128 n h1 h else comb_0_129 n (by omega) h2

private theorem comb_1_65 (n : ℕ) (h1 : 972 ≤ n) (h2 : n < 978) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 976 then comb_0_130 n h1 h else comb_0_131 n (by omega) h2

private theorem comb_1_66 (n : ℕ) (h1 : 978 ≤ n) (h2 : n < 984) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 981 then comb_0_132 n h1 h else comb_0_133 n (by omega) h2

private theorem comb_1_67 (n : ℕ) (h1 : 984 ≤ n) (h2 : n < 991) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 987 then comb_0_134 n h1 h else comb_0_135 n (by omega) h2

private theorem comb_1_68 (n : ℕ) (h1 : 991 ≤ n) (h2 : n < 997) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 994 then comb_0_136 n h1 h else comb_0_137 n (by omega) h2

private theorem comb_1_69 (n : ℕ) (h1 : 997 ≤ n) (h2 : n < 1001) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 999 then comb_0_138 n h1 h else comb_0_139 n (by omega) h2

private theorem comb_2_0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 160) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 80 then comb_1_0 n h1 h else comb_1_1 n (by omega) h2

private theorem comb_2_1 (n : ℕ) (h1 : 160 ≤ n) (h2 : n < 263) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 219 then comb_1_2 n h1 h else comb_1_3 n (by omega) h2

private theorem comb_2_2 (n : ℕ) (h1 : 263 ≤ n) (h2 : n < 329) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 299 then comb_1_4 n h1 h else comb_1_5 n (by omega) h2

private theorem comb_2_3 (n : ℕ) (h1 : 329 ≤ n) (h2 : n < 383) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 357 then comb_1_6 n h1 h else comb_1_7 n (by omega) h2

private theorem comb_2_4 (n : ℕ) (h1 : 383 ≤ n) (h2 : n < 428) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 407 then comb_1_8 n h1 h else comb_1_9 n (by omega) h2

private theorem comb_2_5 (n : ℕ) (h1 : 428 ≤ n) (h2 : n < 464) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 447 then comb_1_10 n h1 h else comb_1_11 n (by omega) h2

private theorem comb_2_6 (n : ℕ) (h1 : 464 ≤ n) (h2 : n < 501) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 483 then comb_1_12 n h1 h else comb_1_13 n (by omega) h2

private theorem comb_2_7 (n : ℕ) (h1 : 501 ≤ n) (h2 : n < 534) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 518 then comb_1_14 n h1 h else comb_1_15 n (by omega) h2

private theorem comb_2_8 (n : ℕ) (h1 : 534 ≤ n) (h2 : n < 561) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 548 then comb_1_16 n h1 h else comb_1_17 n (by omega) h2

private theorem comb_2_9 (n : ℕ) (h1 : 561 ≤ n) (h2 : n < 589) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 574 then comb_1_18 n h1 h else comb_1_19 n (by omega) h2

private theorem comb_2_10 (n : ℕ) (h1 : 589 ≤ n) (h2 : n < 615) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 602 then comb_1_20 n h1 h else comb_1_21 n (by omega) h2

private theorem comb_2_11 (n : ℕ) (h1 : 615 ≤ n) (h2 : n < 639) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 627 then comb_1_22 n h1 h else comb_1_23 n (by omega) h2

private theorem comb_2_12 (n : ℕ) (h1 : 639 ≤ n) (h2 : n < 662) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 650 then comb_1_24 n h1 h else comb_1_25 n (by omega) h2

private theorem comb_2_13 (n : ℕ) (h1 : 662 ≤ n) (h2 : n < 682) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 672 then comb_1_26 n h1 h else comb_1_27 n (by omega) h2

private theorem comb_2_14 (n : ℕ) (h1 : 682 ≤ n) (h2 : n < 704) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 693 then comb_1_28 n h1 h else comb_1_29 n (by omega) h2

private theorem comb_2_15 (n : ℕ) (h1 : 704 ≤ n) (h2 : n < 724) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 714 then comb_1_30 n h1 h else comb_1_31 n (by omega) h2

private theorem comb_2_16 (n : ℕ) (h1 : 724 ≤ n) (h2 : n < 742) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 733 then comb_1_32 n h1 h else comb_1_33 n (by omega) h2

private theorem comb_2_17 (n : ℕ) (h1 : 742 ≤ n) (h2 : n < 760) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 750 then comb_1_34 n h1 h else comb_1_35 n (by omega) h2

private theorem comb_2_18 (n : ℕ) (h1 : 760 ≤ n) (h2 : n < 778) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 769 then comb_1_36 n h1 h else comb_1_37 n (by omega) h2

private theorem comb_2_19 (n : ℕ) (h1 : 778 ≤ n) (h2 : n < 795) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 786 then comb_1_38 n h1 h else comb_1_39 n (by omega) h2

private theorem comb_2_20 (n : ℕ) (h1 : 795 ≤ n) (h2 : n < 810) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 803 then comb_1_40 n h1 h else comb_1_41 n (by omega) h2

private theorem comb_2_21 (n : ℕ) (h1 : 810 ≤ n) (h2 : n < 827) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 818 then comb_1_42 n h1 h else comb_1_43 n (by omega) h2

private theorem comb_2_22 (n : ℕ) (h1 : 827 ≤ n) (h2 : n < 843) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 835 then comb_1_44 n h1 h else comb_1_45 n (by omega) h2

private theorem comb_2_23 (n : ℕ) (h1 : 843 ≤ n) (h2 : n < 858) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 851 then comb_1_46 n h1 h else comb_1_47 n (by omega) h2

private theorem comb_2_24 (n : ℕ) (h1 : 858 ≤ n) (h2 : n < 872) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 866 then comb_1_48 n h1 h else comb_1_49 n (by omega) h2

private theorem comb_2_25 (n : ℕ) (h1 : 872 ≤ n) (h2 : n < 884) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 878 then comb_1_50 n h1 h else comb_1_51 n (by omega) h2

private theorem comb_2_26 (n : ℕ) (h1 : 884 ≤ n) (h2 : n < 900) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 892 then comb_1_52 n h1 h else comb_1_53 n (by omega) h2

private theorem comb_2_27 (n : ℕ) (h1 : 900 ≤ n) (h2 : n < 913) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 907 then comb_1_54 n h1 h else comb_1_55 n (by omega) h2

private theorem comb_2_28 (n : ℕ) (h1 : 913 ≤ n) (h2 : n < 928) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 921 then comb_1_56 n h1 h else comb_1_57 n (by omega) h2

private theorem comb_2_29 (n : ℕ) (h1 : 928 ≤ n) (h2 : n < 943) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 935 then comb_1_58 n h1 h else comb_1_59 n (by omega) h2

private theorem comb_2_30 (n : ℕ) (h1 : 943 ≤ n) (h2 : n < 955) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 948 then comb_1_60 n h1 h else comb_1_61 n (by omega) h2

private theorem comb_2_31 (n : ℕ) (h1 : 955 ≤ n) (h2 : n < 967) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 961 then comb_1_62 n h1 h else comb_1_63 n (by omega) h2

private theorem comb_2_32 (n : ℕ) (h1 : 967 ≤ n) (h2 : n < 978) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 972 then comb_1_64 n h1 h else comb_1_65 n (by omega) h2

private theorem comb_2_33 (n : ℕ) (h1 : 978 ≤ n) (h2 : n < 991) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 984 then comb_1_66 n h1 h else comb_1_67 n (by omega) h2

private theorem comb_2_34 (n : ℕ) (h1 : 991 ≤ n) (h2 : n < 1001) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 997 then comb_1_68 n h1 h else comb_1_69 n (by omega) h2

private theorem comb_3_0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 263) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 160 then comb_2_0 n h1 h else comb_2_1 n (by omega) h2

private theorem comb_3_1 (n : ℕ) (h1 : 263 ≤ n) (h2 : n < 383) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 329 then comb_2_2 n h1 h else comb_2_3 n (by omega) h2

private theorem comb_3_2 (n : ℕ) (h1 : 383 ≤ n) (h2 : n < 464) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 428 then comb_2_4 n h1 h else comb_2_5 n (by omega) h2

private theorem comb_3_3 (n : ℕ) (h1 : 464 ≤ n) (h2 : n < 534) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 501 then comb_2_6 n h1 h else comb_2_7 n (by omega) h2

private theorem comb_3_4 (n : ℕ) (h1 : 534 ≤ n) (h2 : n < 589) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 561 then comb_2_8 n h1 h else comb_2_9 n (by omega) h2

private theorem comb_3_5 (n : ℕ) (h1 : 589 ≤ n) (h2 : n < 639) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 615 then comb_2_10 n h1 h else comb_2_11 n (by omega) h2

private theorem comb_3_6 (n : ℕ) (h1 : 639 ≤ n) (h2 : n < 682) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 662 then comb_2_12 n h1 h else comb_2_13 n (by omega) h2

private theorem comb_3_7 (n : ℕ) (h1 : 682 ≤ n) (h2 : n < 724) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 704 then comb_2_14 n h1 h else comb_2_15 n (by omega) h2

private theorem comb_3_8 (n : ℕ) (h1 : 724 ≤ n) (h2 : n < 760) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 742 then comb_2_16 n h1 h else comb_2_17 n (by omega) h2

private theorem comb_3_9 (n : ℕ) (h1 : 760 ≤ n) (h2 : n < 795) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 778 then comb_2_18 n h1 h else comb_2_19 n (by omega) h2

private theorem comb_3_10 (n : ℕ) (h1 : 795 ≤ n) (h2 : n < 827) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 810 then comb_2_20 n h1 h else comb_2_21 n (by omega) h2

private theorem comb_3_11 (n : ℕ) (h1 : 827 ≤ n) (h2 : n < 858) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 843 then comb_2_22 n h1 h else comb_2_23 n (by omega) h2

private theorem comb_3_12 (n : ℕ) (h1 : 858 ≤ n) (h2 : n < 884) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 872 then comb_2_24 n h1 h else comb_2_25 n (by omega) h2

private theorem comb_3_13 (n : ℕ) (h1 : 884 ≤ n) (h2 : n < 913) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 900 then comb_2_26 n h1 h else comb_2_27 n (by omega) h2

private theorem comb_3_14 (n : ℕ) (h1 : 913 ≤ n) (h2 : n < 943) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 928 then comb_2_28 n h1 h else comb_2_29 n (by omega) h2

private theorem comb_3_15 (n : ℕ) (h1 : 943 ≤ n) (h2 : n < 967) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 955 then comb_2_30 n h1 h else comb_2_31 n (by omega) h2

private theorem comb_3_16 (n : ℕ) (h1 : 967 ≤ n) (h2 : n < 991) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 978 then comb_2_32 n h1 h else comb_2_33 n (by omega) h2

private theorem comb_4_0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 383) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 263 then comb_3_0 n h1 h else comb_3_1 n (by omega) h2

private theorem comb_4_1 (n : ℕ) (h1 : 383 ≤ n) (h2 : n < 534) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 464 then comb_3_2 n h1 h else comb_3_3 n (by omega) h2

private theorem comb_4_2 (n : ℕ) (h1 : 534 ≤ n) (h2 : n < 639) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 589 then comb_3_4 n h1 h else comb_3_5 n (by omega) h2

private theorem comb_4_3 (n : ℕ) (h1 : 639 ≤ n) (h2 : n < 724) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 682 then comb_3_6 n h1 h else comb_3_7 n (by omega) h2

private theorem comb_4_4 (n : ℕ) (h1 : 724 ≤ n) (h2 : n < 795) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 760 then comb_3_8 n h1 h else comb_3_9 n (by omega) h2

private theorem comb_4_5 (n : ℕ) (h1 : 795 ≤ n) (h2 : n < 858) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 827 then comb_3_10 n h1 h else comb_3_11 n (by omega) h2

private theorem comb_4_6 (n : ℕ) (h1 : 858 ≤ n) (h2 : n < 913) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 884 then comb_3_12 n h1 h else comb_3_13 n (by omega) h2

private theorem comb_4_7 (n : ℕ) (h1 : 913 ≤ n) (h2 : n < 967) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 943 then comb_3_14 n h1 h else comb_3_15 n (by omega) h2

private theorem comb_4_8 (n : ℕ) (h1 : 967 ≤ n) (h2 : n < 1001) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 991 then comb_3_16 n h1 h else comb_2_34 n (by omega) h2

private theorem comb_5_0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 534) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 383 then comb_4_0 n h1 h else comb_4_1 n (by omega) h2

private theorem comb_5_1 (n : ℕ) (h1 : 534 ≤ n) (h2 : n < 724) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 639 then comb_4_2 n h1 h else comb_4_3 n (by omega) h2

private theorem comb_5_2 (n : ℕ) (h1 : 724 ≤ n) (h2 : n < 858) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 795 then comb_4_4 n h1 h else comb_4_5 n (by omega) h2

private theorem comb_5_3 (n : ℕ) (h1 : 858 ≤ n) (h2 : n < 967) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 913 then comb_4_6 n h1 h else comb_4_7 n (by omega) h2

private theorem comb_6_0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 724) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 534 then comb_5_0 n h1 h else comb_5_1 n (by omega) h2

private theorem comb_6_1 (n : ℕ) (h1 : 724 ≤ n) (h2 : n < 967) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 858 then comb_5_2 n h1 h else comb_5_3 n (by omega) h2

private theorem comb_7_0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 967) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 724 then comb_6_0 n h1 h else comb_6_1 n (by omega) h2

private theorem comb_8_0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 1001) :
    ∃ k : ℕ, 0 < k ∧ b k = n :=
  if h : n < 967 then comb_7_0 n h1 h else comb_4_8 n (by omega) h2

private theorem all_le_1000 : OMA.R_oeis_a350400_R1.H1 := by
  intro n hn
  exact comb_8_0 n (Nat.zero_le n) (Nat.lt_succ_of_le hn)

end OMA.Proof_oeis_a350400_R1_H1

theorem OMA.solution : OMA.R_oeis_a350400_R1.H1 :=
  OMA.Proof_oeis_a350400_R1_H1.all_le_1000
