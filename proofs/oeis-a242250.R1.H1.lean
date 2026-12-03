import OMAReductions.R_oeis_a242250_R1

-- Step oeis-a242250.R1.H1: hypothesis H1 of reduction oeis-a242250.R1
-- Credit: @bdolan02
-- Reduction oeis-a242250.R1 by @goldjoshua81-dev (PR #140251).
-- Root statement statements/oeis-a242250.lean by @JeremyDevs (OEIS A242250; Zhi-Wei Sun).
-- Adapts the rank-certified bitmask sieve from oeis-a246781.R1.H1 and witness table from campaign screening.
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 1000 → ∃ g : ℕ, 0 < g ∧ g < pr n ∧ IsPR n g ∧ IsPR n (2 ^ g - 1) ∧ IsPR n (Nat.factorial (g - 1))

namespace OMA.P_oeis_a242250_R1_H1

open OMA.S_oeis_a242250

/-! ### 1. Bitmask sieve, modular arithmetic, and primitive-root checker -/

private def primes83 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

private def repMask (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let r := repMask q k
    r ||| (r <<< (q * 2 ^ k))

private def multMask (q : ℕ) : ℕ :=
  repMask q 12 <<< (2 * q)

private def compositeMask : ℕ :=
  primes83.foldl (fun acc q => acc ||| multMask q) 3

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

private theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private def modPowGo (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % p else acc
      let base' := (base * base) % p
      let exp' := exp / 2
      forceNat acc' fun a1 =>
      forceNat base' fun b1 =>
      forceNat exp' fun e1 =>
        modPowGo p fuel b1 e1 a1

private def modPow (p base exp : ℕ) : ℕ :=
  forceNat (base % p) fun b0 =>
  forceNat (1 % p) fun a0 =>
    modPowGo p 14 b0 exp a0

private def factModTree (p hi : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if lo < hi then lo % p else 1 % p
  | d + 1, lo =>
    if lo ≥ hi then 1 % p
    else
      let half := 1 <<< d
      let a := factModTree p hi d lo
      forceNat a fun a' =>
      forceNat (lo + half) fun lo' =>
        let b := factModTree p hi d lo'
        forceNat b fun b' =>
          (a' * b') % p

private def stripDiv (r : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m =>
    if m % r == 0 then
      forceNat (m / r) (stripDiv r fuel)
    else m

private def checkFactorsLoop (p pm1 v1 v2 v3 : ℕ) : List ℕ → ℕ → Bool
  | [], rem =>
    if rem > 1 then
      let e := pm1 / rem
      forceNat e fun e' =>
        modPow p v1 e' != 1 && modPow p v2 e' != 1 && modPow p v3 e' != 1
    else true
  | r :: rs, rem =>
    if rem % r == 0 then
      let e := pm1 / r
      forceNat e fun e' =>
        if modPow p v1 e' != 1 && modPow p v2 e' != 1 && modPow p v3 e' != 1 then
          forceNat (stripDiv r 13 rem) fun rem' =>
            checkFactorsLoop p pm1 v1 v2 v3 rs rem'
        else false
    else checkFactorsLoop p pm1 v1 v2 v3 rs rem

private def checkWitness (p g : ℕ) : Bool :=
  0 < g && g < p && g ≤ 512 &&
  let v1 := g % p
  let v2 := (modPow p 2 g + p - 1) % p
  let v3 := factModTree p g 9 1
  forceNat v1 fun r1 =>
  forceNat v2 fun r2 =>
  forceNat v3 fun r3 =>
    r1 != 0 && r2 != 0 && r3 != 0 &&
    checkFactorsLoop p (p - 1) r1 r2 r3 primes83 (p - 1)

private structure ScanState where
  cnt : ℕ
  gs : List ℕ
  deriving DecidableEq

private def stepOdd (m w : ℕ) (st : ScanState) : Option ScanState :=
  if st.cnt ≥ 1000 then some st
  else if m > 7919 then none
  else if w % 2 == 1 then some st
  else
    let k := st.cnt + 1
    forceNat k fun k' =>
      match st.gs with
      | [] => none
      | g :: rest =>
        if checkWitness m g then some ⟨k', rest⟩
        else none

private def scanOdd64 : ℕ → ℕ → ℕ → ScanState → Option ScanState
  | 0, start, w, st => stepOdd start w st
  | k + 1, start, w, st =>
    if st.cnt ≥ 1000 then some st
    else
      let half := 2 <<< k
      match scanOdd64 k start w st with
      | none => none
      | some st1 =>
        forceNat (start + half) fun s' =>
        forceNat (w >>> half) fun w' =>
          scanOdd64 k s' w' st1

private def scanOddChunks : ℕ → ℕ → ℕ → ScanState → Option ScanState
  | 0, start, w, st =>
    forceNat (w % 18446744073709551616) fun w64 =>
      scanOdd64 5 start w64 st
  | d + 1, start, w, st =>
    if st.cnt ≥ 1000 then some st
    else
      let span := 64 <<< d
      match scanOddChunks d start w st with
      | none => none
      | some st1 =>
        forceNat (start + span) fun s' =>
        forceNat (w >>> span) fun w' =>
          scanOddChunks d s' w' st1

/-! ### 2. Soundness of the bitmask sieve up to 7919 -/

private theorem dvd_sub_iff_of_dvd {q a n : ℕ} (h : a ≤ n) (hqa : q ∣ a) :
    q ∣ n - a ↔ q ∣ n := by
  constructor
  · intro hd
    have hsum : n - a + a = n := Nat.sub_add_cancel h
    rw [← hsum]
    exact dvd_add hd hqa
  · intro hd
    exact Nat.dvd_sub hd hqa

private theorem testBit_repMask (q : ℕ) (hq : 0 < q) :
    ∀ k n : ℕ, (repMask q k).testBit n = decide (n < q * 2 ^ k ∧ q ∣ n)
  | 0, n => by
    cases n with
    | zero => simp [repMask, hq]
    | succ m =>
      have hne : ¬ (m + 1 < q * 2 ^ 0 ∧ q ∣ m + 1) := by
        rintro ⟨hlt, hd⟩
        have hle := Nat.le_of_dvd (Nat.succ_pos m) hd
        omega
      rw [decide_eq_false hne]
      simp [repMask, Nat.testBit_succ]
  | k + 1, n => by
    have ih := testBit_repMask q hq k
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le, ih]
    by_cases h : q * 2 ^ k ≤ n
    · have hnot : ¬ (n < q * 2 ^ k ∧ q ∣ n) := by omega
      have hpow : q * 2 ^ (k + 1) = q * 2 ^ k + q * 2 ^ k := by ring
      have heq : (n - q * 2 ^ k < q * 2 ^ k ∧ q ∣ n - q * 2 ^ k) ↔
          (n < q * 2 ^ (k + 1) ∧ q ∣ n) := by
        rw [dvd_sub_iff_of_dvd h (dvd_mul_right q (2 ^ k))]
        omega
      simp [h, hnot, heq]
    · have hlt : n < q * 2 ^ k := by omega
      have hlt2 : n < q * 2 ^ (k + 1) := by
        have : q * 2 ^ k ≤ q * 2 ^ (k + 1) := by
          have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
          exact Nat.mul_le_mul_left q this
        omega
      simp [h, hlt, hlt2]

private theorem testBit_multMask {q n : ℕ} (hq : 2 ≤ q) (hn : n ≤ 7919) :
    (multMask q).testBit n = true ↔ 2 * q ≤ n ∧ q ∣ n := by
  simp only [multMask, Nat.testBit_shiftLeft, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq,
    testBit_repMask q (by omega : 0 < q)]
  constructor
  · rintro ⟨hle, _, hd⟩
    exact ⟨hle, (dvd_sub_iff_of_dvd hle (dvd_mul_left q 2)).mp hd⟩
  · rintro ⟨hle, hd⟩
    refine ⟨hle, ?_, (dvd_sub_iff_of_dvd hle (dvd_mul_left q 2)).mpr hd⟩
    have : 2 * 2 ^ 12 ≤ q * 2 ^ 12 := Nat.mul_le_mul_right (2 ^ 12) hq
    omega

private theorem testBit_foldl_multMask (L : List ℕ) (hL : ∀ q ∈ L, 2 ≤ q)
    (acc n : ℕ) (hn : n ≤ 7919) :
    (L.foldl (fun a q => a ||| multMask q) acc).testBit n = true ↔
      acc.testBit n = true ∨ ∃ q ∈ L, 2 * q ≤ n ∧ q ∣ n := by
  induction L generalizing acc with
  | nil => simp
  | cons q qs ih =>
    have hq : 2 ≤ q := hL q (by simp)
    have hqs : ∀ r ∈ qs, 2 ≤ r := fun r hr => hL r (by simp [hr])
    simp only [List.foldl_cons, ih hqs, Nat.testBit_or, Bool.or_eq_true,
      testBit_multMask hq hn]
    constructor
    · rintro ((hacc | hqdiv) | ⟨r, hr, h2r, hrdiv⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨q, by simp, hqdiv⟩
      · exact Or.inr ⟨r, by simp [hr], h2r, hrdiv⟩
    · rintro (hacc | ⟨r, hr, h2r, hrdiv⟩)
      · exact Or.inl (Or.inl hacc)
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact Or.inl (Or.inr ⟨h2r, hrdiv⟩)
        · exact Or.inr ⟨r, hr', h2r, hrdiv⟩

private theorem testBit_three (n : ℕ) : (3 : ℕ).testBit n = true ↔ n ≤ 1 := by
  match n with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    have h : (3 : ℕ).testBit (m + 2) = false := by
      rw [Nat.testBit_succ, Nat.testBit_succ]
      simp
    simp [h]

private theorem primes83_prime : ∀ q ∈ primes83, q.Prime := by
  intro q hq
  simp only [primes83, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem primes83_ge_two : ∀ q ∈ primes83, 2 ≤ q := fun q hq =>
  (primes83_prime q hq).two_le

private def checkSmallCover (q : ℕ) : Bool :=
  q ≤ 1 || 89 ≤ q ||
  (2 < q && q % 2 == 0) || (3 < q && q % 3 == 0) ||
  (5 < q && q % 5 == 0) || (7 < q && q % 7 == 0) ||
  primes83.contains q

private def coverTree : ℕ → ℕ → Bool
  | 0, q => checkSmallCover q
  | k + 1, q =>
    let half := 1 <<< k
    coverTree k q && forceNat (q + half) (coverTree k)

private theorem coverTree_sound :
    ∀ k start, coverTree k start = true → ∀ q, start ≤ q → q < start + 2 ^ k → checkSmallCover q = true
  | 0, start, h, q, h1, h2 => by
    have : q = start := by omega
    subst this
    exact h
  | k + 1, start, h, q, h1, h2 => by
    simp only [coverTree, forceNat_eq, Bool.and_eq_true] at h
    have hhalf : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hhalf] at h
    by_cases hlt : q < start + 2 ^ k
    · exact coverTree_sound k start h.1 q h1 hlt
    · have hpow : start + 2 ^ k + 2 ^ k = start + 2 ^ (k + 1) := by ring
      exact coverTree_sound k (start + 2 ^ k) h.2 q (by omega) (by omega)

private theorem coverTree_7 : coverTree 7 0 = true := by
  rfl

private theorem not_prime_of_mod_zero {q d : ℕ} (hq : q.Prime) (hd2 : 2 ≤ d)
    (hdlt : d < q) (hmod : q % d = 0) : False := by
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private theorem mem_primes83_of_prime {q : ℕ} (hq : q.Prime) (hle : q ≤ 88) :
    q ∈ primes83 := by
  have hc : checkSmallCover q = true := coverTree_sound 7 0 coverTree_7 q (by omega) (by omega)
  simp only [checkSmallCover, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hc
  rcases hc with ((((((hle1 | hge) | ⟨h2, m2⟩) | ⟨h3, m3⟩) | ⟨h5, m5⟩) | ⟨h7, m7⟩) | hmem)
  · have := hq.two_le; omega
  · omega
  · exact (not_prime_of_mod_zero hq (by omega) h2 m2).elim
  · exact (not_prime_of_mod_zero hq (by omega) h3 m3).elim
  · exact (not_prime_of_mod_zero hq (by omega) h5 m5).elim
  · exact (not_prime_of_mod_zero hq (by omega) h7 m7).elim
  · exact List.contains_iff_mem.mp hmem

private theorem compositeMask_testBit_true_iff {n : ℕ} (hn : n ≤ 7919) :
    compositeMask.testBit n = true ↔ n ≤ 1 ∨ ∃ q ∈ primes83, 2 * q ≤ n ∧ q ∣ n := by
  unfold compositeMask
  rw [testBit_foldl_multMask primes83 primes83_ge_two 3 n hn, testBit_three]

private theorem compositeMask_testBit_false_iff_prime {n : ℕ} (hn : n ≤ 7919) :
    compositeMask.testBit n = false ↔ n.Prime := by
  rw [Bool.eq_false_iff, ne_eq, compositeMask_testBit_true_iff hn]
  constructor
  · intro hnot
    push Not at hnot
    rcases hnot with ⟨hgt1, hnodvd⟩
    by_contra hnp
    set q := n.minFac
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqdvd : q ∣ n := Nat.minFac_dvd n
    have hqsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hqle : q ≤ 88 := by nlinarith
    have hqmem : q ∈ primes83 := mem_primes83_of_prime hqp hqle
    have hq2 : 2 ≤ q := hqp.two_le
    have h2qn : 2 * q ≤ n := by nlinarith
    exact hnodvd q hqmem h2qn hqdvd
  · intro hp
    rintro (hle1 | ⟨q, hqmem, h2q, hqdvd⟩)
    · have := hp.two_le
      omega
    · have hq2 : 2 ≤ q := primes83_ge_two q hqmem
      rcases hp.eq_one_or_self_of_dvd q hqdvd with rfl | rfl <;> omega

/-! ### 3. Soundness of `modPow`, `factModTree`, and primitive-root certification -/

private theorem modPowGo_lt {p : ℕ} (hp : 0 < p) :
    ∀ fuel base exp acc : ℕ, acc < p → modPowGo p fuel base exp acc < p
  | 0, _, _, _, hacc => hacc
  | fuel + 1, base, exp, acc, hacc => by
    unfold modPowGo
    by_cases he : exp = 0
    · simp [he, hacc]
    · have hbf : (exp == 0) = false := by simp [he]
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte, forceNat_eq]
      apply modPowGo_lt hp fuel
      split_ifs
      · exact Nat.mod_lt _ hp
      · exact hacc

private theorem modPow_lt {p base exp : ℕ} (hp : 0 < p) : modPow p base exp < p := by
  unfold modPow
  simp only [forceNat_eq]
  exact modPowGo_lt hp 14 _ _ _ (Nat.mod_lt _ hp)

private theorem modPowGo_cast (p : ℕ) :
    ∀ fuel base exp acc : ℕ, exp < 2 ^ fuel →
      ((modPowGo p fuel base exp acc : ℕ) : ZMod p) = (acc : ZMod p) * (base : ZMod p) ^ exp
  | 0, base, exp, acc, hexp => by
    have : exp = 0 := by omega
    subst this
    simp [modPowGo]
  | fuel + 1, base, exp, acc, hexp => by
    unfold modPowGo
    by_cases he : exp = 0
    · subst he
      simp
    · have hbf : (exp == 0) = false := by simp [he]
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte, forceNat_eq]
      have hexp2 : exp / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [modPowGo_cast p fuel _ _ _ hexp2]
      rw [ZMod.natCast_mod (base * base) p, Nat.cast_mul]
      by_cases hodd : exp % 2 = 1
      · have hbt : (exp % 2 == 1) = true := by simp [hodd]
        rw [hbt]
        simp only [↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
        have hdecomp : exp = 2 * (exp / 2) + 1 := by omega
        conv_rhs => rw [hdecomp]
        rw [pow_add, pow_mul, pow_one, sq]
        ring
      · have hbf2 : (exp % 2 == 1) = false := by simp [hodd]
        rw [hbf2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hdecomp : exp = 2 * (exp / 2) := by omega
        conv_rhs => rw [hdecomp]
        rw [pow_mul, sq]

private theorem modPow_cast {p base exp : ℕ} (hexp : exp < 16384) :
    ((modPow p base exp : ℕ) : ZMod p) = (base : ZMod p) ^ exp := by
  unfold modPow
  simp only [forceNat_eq]
  rw [modPowGo_cast p 14 _ _ _ hexp, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_one, one_mul]

private theorem factModTree_cast (p hi : ℕ) :
    ∀ d lo : ℕ, ((factModTree p hi d lo : ℕ) : ZMod p) =
      ∏ i ∈ Finset.Ico lo (min (lo + 2 ^ d) hi), (i : ZMod p)
  | 0, lo => by
    unfold factModTree
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte, ZMod.natCast_mod]
      have hmin : min (lo + 2 ^ 0) hi = lo + 1 := by omega
      rw [hmin, Nat.Ico_succ_singleton, Finset.prod_singleton]
    · simp only [hlt, ↓reduceIte, ZMod.natCast_mod, Nat.cast_one]
      have hmin : min (lo + 2 ^ 0) hi ≤ lo := by omega
      rw [Finset.Ico_eq_empty_of_le hmin, Finset.prod_empty]
  | d + 1, lo => by
    unfold factModTree
    by_cases hge : lo ≥ hi
    · simp only [hge, ↓reduceIte, ZMod.natCast_mod, Nat.cast_one]
      have hmin : min (lo + 2 ^ (d + 1)) hi ≤ lo := by omega
      rw [Finset.Ico_eq_empty_of_le hmin, Finset.prod_empty]
    · simp only [hge, ↓reduceIte, forceNat_eq, ZMod.natCast_mod, Nat.cast_mul]
      have hhalf : (1 <<< d) = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
      rw [hhalf, factModTree_cast p hi d lo, factModTree_cast p hi d (lo + 2 ^ d)]
      have hpow : lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) := by ring
      rw [hpow]
      by_cases hmid : lo + 2 ^ d ≤ hi
      · have hm1 : min (lo + 2 ^ d) hi = lo + 2 ^ d := Nat.min_eq_left hmid
        rw [hm1]
        have hle1 : lo ≤ lo + 2 ^ d := Nat.le_add_right lo (2 ^ d)
        have hle2 : lo + 2 ^ d ≤ min (lo + 2 ^ (d + 1)) hi :=
          le_min (by rw [← hpow]; exact Nat.le_add_right _ _) hmid
        exact Finset.prod_Ico_consecutive (fun i : ℕ => (i : ZMod p)) hle1 hle2
      · have hm1 : min (lo + 2 ^ d) hi = hi := by omega
        have hm2 : min (lo + 2 ^ (d + 1)) hi = hi := by omega
        rw [hm1, hm2, Finset.Ico_eq_empty_of_le (by omega : hi ≤ lo + 2 ^ d),
          Finset.prod_empty, mul_one]

private theorem prod_Ico_one_eq_factorial (k : ℕ) :
    ∏ i ∈ Finset.Ico 1 (k + 1), i = Nat.factorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ, mul_comm]

private theorem factModTree_eq_factorial_cast {p g : ℕ} (hg1 : 1 ≤ g) (hg2 : g ≤ 512) :
    ((factModTree p g 9 1 : ℕ) : ZMod p) = ((Nat.factorial (g - 1) : ℕ) : ZMod p) := by
  rw [factModTree_cast]
  have hmin : min (1 + 2 ^ 9) g = g := by omega
  rw [hmin]
  have hg : g = (g - 1) + 1 := by omega
  conv_lhs => rw [hg]
  rw [← Nat.cast_prod, prod_Ico_one_eq_factorial]

private theorem stripDiv_dvd (r : ℕ) : ∀ fuel m : ℕ, stripDiv r fuel m ∣ m
  | 0, _ => dvd_refl _
  | fuel + 1, m => by
    unfold stripDiv
    by_cases h : m % r = 0
    · have hbt : (m % r == 0) = true := by simp [h]
      rw [hbt]
      simp only [↓reduceIte, forceNat_eq]
      exact dvd_trans (stripDiv_dvd r fuel (m / r)) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h))
    · have hbf : (m % r == 0) = false := by simp [h]
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact dvd_refl m

private theorem stripDiv_not_dvd {r : ℕ} (hr : 2 ≤ r) :
    ∀ fuel m : ℕ, 0 < m → m < 2 ^ fuel → ¬ (r ∣ stripDiv r fuel m)
  | 0, m, hpos, hlt => by omega
  | fuel + 1, m, hpos, hlt => by
    unfold stripDiv
    by_cases h : m % r = 0
    · have hbt : (m % r == 0) = true := by simp [h]
      rw [hbt]
      simp only [↓reduceIte, forceNat_eq]
      have hdiv_pos : 0 < m / r := by
        have hdvd := Nat.dvd_of_mod_eq_zero h
        have hle := Nat.le_of_dvd hpos hdvd
        exact Nat.div_pos hle (by omega)
      have hdiv_lt : m / r < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        have hle2 : m / r ≤ m / 2 := Nat.div_le_div_left hr (by omega)
        omega
      exact stripDiv_not_dvd hr fuel (m / r) hdiv_pos hdiv_lt
    · have hbf : (m % r == 0) = false := by simp [h]
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro hdvd
      exact h (Nat.mod_eq_zero_of_dvd hdvd)

private theorem stripDiv_prime_dvd {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hne : q ≠ r) :
    ∀ fuel m : ℕ, q ∣ m → q ∣ stripDiv r fuel m
  | 0, _, hqm => hqm
  | fuel + 1, m, hqm => by
    unfold stripDiv
    by_cases h : m % r = 0
    · have hbt : (m % r == 0) = true := by simp [h]
      rw [hbt]
      simp only [↓reduceIte, forceNat_eq]
      have hmul : r * (m / r) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
      rw [← hmul] at hqm
      rcases hq.dvd_mul.mp hqm with hqr | hqdiv
      · rcases hr.eq_one_or_self_of_dvd q hqr with h1 | h2
        · have := hq.two_le; omega
        · exact (hne h2).elim
      · exact stripDiv_prime_dvd hr hq hne fuel (m / r) hqdiv
    · have hbf : (m % r == 0) = false := by simp [h]
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hqm

private theorem checkFactorsLoop_sound {p pm1 v1 v2 v3 : ℕ}
    (hpm1_le : pm1 ≤ 7918) :
    ∀ (ps : List ℕ) (rem : ℕ),
      (∀ r ∈ ps, r.Prime) →
      0 < rem → rem ≤ pm1 →
      (∀ r ∈ primes83, r ∉ ps → ¬ (r ∣ rem)) →
      checkFactorsLoop p pm1 v1 v2 v3 ps rem = true →
      ∀ q : ℕ, q.Prime → q ∣ rem →
        modPow p v1 (pm1 / q) ≠ 1 ∧ modPow p v2 (pm1 / q) ≠ 1 ∧ modPow p v3 (pm1 / q) ≠ 1
  | [], rem, _, hpos, hle, hno, hchk, q, hq, hqrem => by
    have hgt1 : rem > 1 := by
      have := Nat.le_of_dvd hpos hqrem
      have := hq.two_le
      omega
    have hrem_prime : rem.Prime := by
      by_contra hnp
      set d := rem.minFac
      have hdp : d.Prime := Nat.minFac_prime (by omega)
      have hddvd : d ∣ rem := Nat.minFac_dvd rem
      have hdsq : d ^ 2 ≤ rem := Nat.minFac_sq_le_self (by omega) hnp
      have hdle : d ≤ 88 := by nlinarith
      have hdmem : d ∈ primes83 := mem_primes83_of_prime hdp hdle
      exact hno d hdmem (by simp) hddvd
    have hqeq : q = rem := by
      rcases hrem_prime.eq_one_or_self_of_dvd q hqrem with h1 | h2
      · have := hq.two_le; omega
      · exact h2
    subst hqeq
    unfold checkFactorsLoop at hchk
    simp only [hgt1, ↓reduceIte, forceNat_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
  | r :: rs, rem, hps, hpos, hle, hno, hchk, q, hq, hqrem => by
    have hr : r.Prime := hps r (by simp)
    have hrs : ∀ x ∈ rs, x.Prime := fun x hx => hps x (by simp [hx])
    unfold checkFactorsLoop at hchk
    by_cases hrm : rem % r = 0
    · have hbt : (rem % r == 0) = true := by simp [hrm]
      rw [hbt] at hchk
      simp only [↓reduceIte, forceNat_eq] at hchk
      split_ifs at hchk with hne1
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne1
      by_cases hqr : q = r
      · subst hqr
        exact ⟨hne1.1.1, hne1.1.2, hne1.2⟩
      · set rem' := stripDiv r 13 rem
        have hrem'_dvd : rem' ∣ rem := stripDiv_dvd r 13 rem
        have hrem'_pos : 0 < rem' := Nat.pos_of_dvd_of_pos hrem'_dvd hpos
        have hrem'_le : rem' ≤ pm1 := le_trans (Nat.le_of_dvd hpos hrem'_dvd) hle
        have hqrem' : q ∣ rem' := stripDiv_prime_dvd hr hq hqr 13 rem hqrem
        have hno' : ∀ s ∈ primes83, s ∉ rs → ¬ (s ∣ rem') := by
          intro s hs hnot
          by_cases hsr : s = r
          · subst hsr
            exact stripDiv_not_dvd hr.two_le 13 rem hpos (by omega)
          · intro hsd
            have hnot2 : s ∉ r :: rs := by
              simp only [List.mem_cons, not_or]
              exact ⟨hsr, hnot⟩
            exact hno s hs hnot2 (dvd_trans hsd hrem'_dvd)
        exact checkFactorsLoop_sound hpm1_le rs rem' hrs hrem'_pos hrem'_le hno' hchk q hq hqrem'
    · have hbf : (rem % r == 0) = false := by simp [hrm]
      rw [hbf] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hno' : ∀ s ∈ primes83, s ∉ rs → ¬ (s ∣ rem) := by
        intro s hs hnot
        by_cases hsr : s = r
        · subst hsr
          intro hdvd
          exact hrm (Nat.mod_eq_zero_of_dvd hdvd)
        · have hnot2 : s ∉ r :: rs := by
            simp only [List.mem_cons, not_or]
            exact ⟨hsr, hnot⟩
          exact hno s hs hnot2
      exact checkFactorsLoop_sound hpm1_le rs rem hrs hpos hle hno' hchk q hq hqrem

private theorem orderOf_eq_sub_one_of_cert {p v : ℕ} (hp : p.Prime) (hp_le : p ≤ 7919)
    (hv0 : v % p ≠ 0)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ p - 1 → modPow p v ((p - 1) / q) ≠ 1) :
    orderOf (v : ZMod p) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hne0 : (v : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ v := (ZMod.natCast_eq_zero_iff v p).mp h0
    exact hv0 (Nat.mod_eq_zero_of_dvd hdvd)
  have hfermat : (v : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
  have hdvd : orderOf (v : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hord_pos : 0 < orderOf (v : ZMod p) := Nat.pos_of_dvd_of_pos hdvd hpm1_pos
  have hord_le : orderOf (v : ZMod p) ≤ p - 1 := Nat.le_of_dvd hpm1_pos hdvd
  by_contra hne
  set d := orderOf (v : ZMod p)
  set k := (p - 1) / d
  have hdk : d * k = p - 1 := Nat.mul_div_cancel' hdvd
  have hk2 : 2 ≤ k := by
    match k with
    | 0 => rw [mul_zero] at hdk; omega
    | 1 => rw [mul_one] at hdk; exact (hne hdk).elim
    | m + 2 => exact Nat.le_add_left 2 m
  set q := k.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqk : q ∣ k := Nat.minFac_dvd k
  have hqpm1 : q ∣ p - 1 := by
    rw [← hdk]
    exact dvd_mul_of_dvd_right hqk d
  have hd_div : d ∣ (p - 1) / q := by
    refine ⟨k / q, ?_⟩
    have hqk_mul : q * (k / q) = k := Nat.mul_div_cancel' hqk
    have hmul : q * (d * (k / q)) = p - 1 := by
      calc q * (d * (k / q)) = d * (q * (k / q)) := by ring
      _ = d * k := by rw [hqk_mul]
      _ = p - 1 := hdk
    exact Nat.div_eq_of_eq_mul_right hqp.pos hmul.symm
  have hpow1 : (v : ZMod p) ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd_div
  have hexp_lt : (p - 1) / q < 16384 := by
    have : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
    omega
  have hmp_cast : ((modPow p v ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [modPow_cast hexp_lt, hpow1, Nat.cast_one]
  have hmp_lt : modPow p v ((p - 1) / q) < p := modPow_lt hp.pos
  have hval := congrArg ZMod.val hmp_cast
  rw [ZMod.val_natCast_of_lt hmp_lt, ZMod.val_natCast_of_lt hp.one_lt] at hval
  exact hfac q hqp hqpm1 hval

private theorem checkWitness_sound {n p g : ℕ} (hp : p.Prime) (hp_le : p ≤ 7919)
    (hpr : pr n = p) (hchk : checkWitness p g = true) :
    0 < g ∧ g < pr n ∧ IsPR n g ∧ IsPR n (2 ^ g - 1) ∧ IsPR n (Nat.factorial (g - 1)) := by
  unfold checkWitness at hchk
  simp only [forceNat_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
  rcases hchk with ⟨⟨⟨hg0, hgp⟩, hg512⟩, ⟨⟨⟨hr1, hr2⟩, hr3⟩, hloop⟩⟩
  set r1 := g % p
  set r2 := (modPow p 2 g + p - 1) % p
  set r3 := factModTree p g 9 1
  have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hfac := checkFactorsLoop_sound (by omega : p - 1 ≤ 7918) primes83 (p - 1)
    primes83_prime hpm1_pos (le_refl _) (fun r hr hnot => (hnot hr).elim) hloop
  have hr1_mod : r1 % p ≠ 0 := by rwa [Nat.mod_mod]
  have hr2_mod : r2 % p ≠ 0 := by rwa [Nat.mod_mod]
  have hr3_mod : r3 % p ≠ 0 := by
    have hr3_lt : r3 < p := by
      unfold r3 factModTree
      simp only [forceNat_eq]
      split_ifs
      · exact Nat.mod_lt _ hp.pos
      · exact Nat.mod_lt _ hp.pos
    rwa [Nat.mod_eq_of_lt hr3_lt]
  have hord1 : orderOf (r1 : ZMod p) = p - 1 :=
    orderOf_eq_sub_one_of_cert hp hp_le hr1_mod (fun q hq hqd => (hfac q hq hqd).1)
  have hord2 : orderOf (r2 : ZMod p) = p - 1 :=
    orderOf_eq_sub_one_of_cert hp hp_le hr2_mod (fun q hq hqd => (hfac q hq hqd).2.1)
  have hord3 : orderOf (r3 : ZMod p) = p - 1 :=
    orderOf_eq_sub_one_of_cert hp hp_le hr3_mod (fun q hq hqd => (hfac q hq hqd).2.2)
  have hcast1 : (g : ZMod p) = (r1 : ZMod p) := (ZMod.natCast_mod g p).symm
  have hcast2 : ((2 ^ g - 1 : ℕ) : ZMod p) = (r2 : ZMod p) := by
    have h2pos : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by omega)
    have hsub : 1 ≤ modPow p 2 g + p := by have := hp.two_le; omega
    rw [Nat.cast_sub h2pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    show (2 : ZMod p) ^ g - 1 = (((modPow p 2 g + p - 1) % p : ℕ) : ZMod p)
    rw [ZMod.natCast_mod, Nat.cast_sub hsub, Nat.cast_add, ZMod.natCast_self, add_zero,
      Nat.cast_one, modPow_cast (by omega : g < 16384)]
    simp
  have hcast3 : ((Nat.factorial (g - 1) : ℕ) : ZMod p) = (r3 : ZMod p) :=
    (factModTree_eq_factorial_cast (by omega) hg512).symm
  refine ⟨hg0, by rwa [hpr], ?_, ?_, ?_⟩
  · unfold IsPR; rw [hpr, hcast1]; exact hord1
  · unfold IsPR; rw [hpr, hcast2]; exact hord2
  · unfold IsPR; rw [hpr, hcast3]; exact hord3

/-! ### 4. Scanner invariant, 8 certified blocks, and main theorem -/

private def GoodN (n : ℕ) : Prop :=
  ∃ g : ℕ, 0 < g ∧ g < pr n ∧ IsPR n g ∧ IsPR n (2 ^ g - 1) ∧ IsPR n (Nat.factorial (g - 1))

private def Inv (m : ℕ) (st : ScanState) : Prop :=
  (st.cnt = 1000 ∧ ∀ n : ℕ, 2 < n → n ≤ 1000 → GoodN n) ∨
  (2 ≤ st.cnt ∧ st.cnt < 1000 ∧ st.cnt = Nat.count Nat.Prime m ∧
   ∀ n : ℕ, 2 < n → n ≤ st.cnt → GoodN n)

private theorem inv_set_gs {m : ℕ} {st : ScanState} (hinv : Inv m st) (gs' : List ℕ) :
    Inv m ⟨st.cnt, gs'⟩ := by
  exact hinv

private theorem count_prime_add_two_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    Nat.count Nat.Prime (m + 2) = Nat.count Nat.Prime (m + 1) := by
  rw [Nat.count_succ]
  have hnp : ¬ (m + 1).Prime := by
    intro hp
    have hd : 2 ∣ m + 1 := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h2 <;> omega
  simp [hnp]

private theorem stepOdd_sound {m w : ℕ} {st st' : ScanState}
    (hm : 3 ≤ m) (hodd : m % 2 = 1) (hinv : Inv m st)
    (hw : m ≤ 7919 → w.testBit 0 = compositeMask.testBit m)
    (hstep : stepOdd m w st = some st') :
    Inv (m + 2) st' := by
  unfold stepOdd at hstep
  by_cases hdone : st.cnt ≥ 1000
  · simp only [hdone, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    rcases hinv with h1 | h2
    · exact Or.inl h1
    · omega
  · simp only [hdone, ↓reduceIte] at hstep
    rcases hinv with ⟨h1000, _⟩ | ⟨hge2, hlt1000, hcnt, hgood⟩
    · omega
    · by_cases hgt : m > 7919
      · simp [hgt] at hstep
      · simp only [hgt, ↓reduceIte] at hstep
        have hmle : m ≤ 7919 := by omega
        have hbit : w.testBit 0 = compositeMask.testBit m := hw hmle
        have hmodbit : (w % 2 == 1) = w.testBit 0 := by
          rw [Nat.testBit_zero]
          by_cases h1 : w % 2 = 1 <;> simp [h1]
        by_cases hcomp : (w % 2 == 1) = true
        · simp only [hcomp, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          have hcm : compositeMask.testBit m = true := by rw [← hbit, ← hmodbit, hcomp]
          have hnp : ¬ m.Prime := by
            intro hp
            have hfalse := (compositeMask_testBit_false_iff_prime hmle).mpr hp
            rw [hfalse] at hcm
            exact Bool.false_ne_true hcm
          refine Or.inr ⟨hge2, hlt1000, ?_, hgood⟩
          rw [count_prime_add_two_of_odd hm hodd, Nat.count_succ]
          simp [hnp, hcnt]
        · have hbf : (w % 2 == 1) = false := Bool.eq_false_iff.mpr hcomp
          rw [hbf] at hstep
          simp only [Bool.false_eq_true, ↓reduceIte, forceNat_eq] at hstep
          have hcm : compositeMask.testBit m = false := by rw [← hbit, ← hmodbit, hbf]
          have hmp : m.Prime := (compositeMask_testBit_false_iff_prime hmle).mp hcm
          cases hgs : st.gs with
          | nil => simp [hgs] at hstep
          | cons g rest =>
            rw [hgs] at hstep
            dsimp only at hstep
            by_cases hchk : checkWitness m g = true
            · simp only [hchk, ↓reduceIte, Option.some.injEq] at hstep
              subst hstep
              dsimp only [Inv]
              have hpr : pr (st.cnt + 1) = m := by
                unfold pr
                simp only [Nat.add_sub_cancel]
                rw [hcnt, Nat.nth_count hmp]
              have hgood_cur : GoodN (st.cnt + 1) :=
                ⟨g, checkWitness_sound hmp hmle hpr hchk⟩
              by_cases h999 : st.cnt + 1 = 1000
              · refine Or.inl ⟨h999, fun n hn1 hn2 => ?_⟩
                by_cases hle : n ≤ st.cnt
                · exact hgood n hn1 hle
                · have : n = st.cnt + 1 := by omega
                  subst this
                  exact hgood_cur
              · refine Or.inr ⟨by omega, by omega, ?_, fun n hn1 hn2 => ?_⟩
                · rw [count_prime_add_two_of_odd hm hodd, Nat.count_succ]
                  simp [hmp, hcnt]
                · by_cases hle : n ≤ st.cnt
                  · exact hgood n hn1 hle
                  · have : n = st.cnt + 1 := by omega
                    subst this
                    exact hgood_cur
            · have hcf : checkWitness m g = false := Bool.eq_false_iff.mpr hchk
              rw [hcf] at hstep
              simp at hstep

private theorem scanOdd64_sound :
    ∀ k start w st st',
      3 ≤ start → start % 2 = 1 → Inv start st →
      (∀ i < 2 * 2 ^ k, start + i ≤ 7919 → w.testBit i = compositeMask.testBit (start + i)) →
      scanOdd64 k start w st = some st' →
      Inv (start + 2 * 2 ^ k) st'
  | 0, start, w, st, st', hge, hodd, hinv, hw, hscan => by
    exact stepOdd_sound hge hodd hinv (fun hm => by simpa using hw 0 (by omega) (by omega)) hscan
  | k + 1, start, w, st, st', hge, hodd, hinv, hw, hscan => by
    unfold scanOdd64 at hscan
    by_cases hdone : st.cnt ≥ 1000
    · simp only [hdone, ↓reduceIte, Option.some.injEq] at hscan
      subst hscan
      rcases hinv with h1 | h2
      · exact Or.inl h1
      · omega
    · simp only [hdone, ↓reduceIte] at hscan
      have hhalf : (2 <<< k) = 2 * 2 ^ k := Nat.shiftLeft_eq 2 k
      cases hleft : scanOdd64 k start w st with
      | none => simp [hleft] at hscan
      | some st1 =>
        simp only [hleft, forceNat_eq] at hscan
        have hinv1 : Inv (start + 2 * 2 ^ k) st1 :=
          scanOdd64_sound k start w st st1 hge hodd hinv
            (fun i hi hle => hw i (by
              have : 2 * 2 ^ k ≤ 2 * 2 ^ (k + 1) := by
                have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
                omega
              omega) hle)
            hleft
        rw [hhalf] at hscan
        have hinv2 : Inv (start + 2 * 2 ^ k + 2 * 2 ^ k) st' :=
          scanOdd64_sound k (start + 2 * 2 ^ k) (w >>> (2 * 2 ^ k)) st1 st'
            (by omega) (by omega) hinv1
            (fun i hi hle => by
              rw [Nat.testBit_shiftRight]
              have hsum : start + (2 * 2 ^ k + i) = start + 2 * 2 ^ k + i := by omega
              rw [← hsum]
              exact hw (2 * 2 ^ k + i) (by ring_nf at hi ⊢; omega) (by omega))
            hscan
        have hpow : start + 2 * 2 ^ k + 2 * 2 ^ k = start + 2 * 2 ^ (k + 1) := by ring
        rwa [hpow] at hinv2

private theorem scanOddChunks_sound :
    ∀ d start w st st',
      3 ≤ start → start % 2 = 1 → Inv start st →
      (∀ i < 64 * 2 ^ d, start + i ≤ 7919 → w.testBit i = compositeMask.testBit (start + i)) →
      scanOddChunks d start w st = some st' →
      Inv (start + 64 * 2 ^ d) st'
  | 0, start, w, st, st', hge, hodd, hinv, hw, hscan => by
    unfold scanOddChunks at hscan
    simp only [forceNat_eq] at hscan
    have h64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
    have hinv' := scanOdd64_sound 5 start (w % 18446744073709551616) st st' hge hodd hinv
      (fun i hi hle => by
        rw [h64, Nat.testBit_mod_two_pow]
        have hi64 : i < 64 := by omega
        simp only [hi64, decide_true, Bool.true_and]
        exact hw i (by omega) hle)
      hscan
    simpa using hinv'
  | d + 1, start, w, st, st', hge, hodd, hinv, hw, hscan => by
    unfold scanOddChunks at hscan
    by_cases hdone : st.cnt ≥ 1000
    · simp only [hdone, ↓reduceIte, Option.some.injEq] at hscan
      subst hscan
      rcases hinv with h1 | h2
      · exact Or.inl h1
      · omega
    · simp only [hdone, ↓reduceIte] at hscan
      have hspan : (64 <<< d) = 64 * 2 ^ d := Nat.shiftLeft_eq 64 d
      cases hleft : scanOddChunks d start w st with
      | none => simp [hleft] at hscan
      | some st1 =>
        simp only [hleft, forceNat_eq] at hscan
        have hinv1 : Inv (start + 64 * 2 ^ d) st1 :=
          scanOddChunks_sound d start w st st1 hge hodd hinv
            (fun i hi hle => hw i (by
              have : 64 * 2 ^ d ≤ 64 * 2 ^ (d + 1) := by
                have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
                omega
              omega) hle)
            hleft
        rw [hspan] at hscan
        have hinv2 : Inv (start + 64 * 2 ^ d + 64 * 2 ^ d) st' :=
          scanOddChunks_sound d (start + 64 * 2 ^ d) (w >>> (64 * 2 ^ d)) st1 st'
            (by omega) (by omega) hinv1
            (fun i hi hle => by
              rw [Nat.testBit_shiftRight]
              have hsum : start + (64 * 2 ^ d + i) = start + 64 * 2 ^ d + i := by omega
              rw [← hsum]
              exact hw (64 * 2 ^ d + i) (by ring_nf at hi ⊢; omega) (by omega))
            hscan
        have hpow : start + 64 * 2 ^ d + 64 * 2 ^ d = start + 64 * 2 ^ (d + 1) := by ring
        rwa [hpow] at hinv2

private def gsBlock0 : List ℕ :=
  [
   3, 5, 8, 11, 5, 13, 21, 10, 12, 22, 24, 34, 13, 31, 18, 6, 41, 11, 14, 53, 8, 6, 26, 3, 12,
   5, 47, 10, 45, 10, 5, 32, 12, 6, 24, 3, 15, 3, 6, 41, 19, 10, 8, 30, 3, 67, 5, 35, 20, 13,
   99, 19, 7, 7, 3, 118, 5, 15, 22, 3, 73, 59, 91, 8, 137, 46, 20, 55, 5, 13, 42, 34, 3, 10, 18,
   13, 21, 29, 14, 71, 51, 14, 37, 5, 54, 13, 3, 19, 5, 17, 74, 62, 58, 10, 3, 48, 22, 10, 58, 14,
   5, 22, 89, 13, 8, 7, 55, 53, 5, 13, 23, 48, 15, 15, 79, 10, 8, 26, 84, 34, 3, 5, 17, 39, 32,
   17, 39, 62, 62, 26, 14, 37, 6, 14, 3, 13, 3, 22, 147, 10, 22, 17, 32, 22, 80, 7, 32, 20, 13, 6,
   28, 10, 3, 37, 28, 6, 142, 3, 11, 10, 46, 24, 10, 10, 6, 17, 83, 29, 6, 22
  ]

private def gsBlock1 : List ℕ :=
  [
   14, 10, 84, 6, 33, 40, 39, 6, 67, 17, 20, 5, 7, 3, 17, 47, 26, 51, 14, 5, 43, 43, 5, 5, 34,
   54, 13, 10, 12, 30, 20, 44, 13, 3, 38, 7, 42, 10, 31, 3, 112, 5, 34, 57, 5, 14, 21, 13, 19, 43,
   13, 24, 5, 227, 20, 33, 29, 6, 66, 153, 6, 27, 128, 15, 39, 8, 6, 22, 5, 14, 35, 10, 5, 37, 17,
   39, 78, 29, 13, 6, 14, 43, 18, 6, 66, 45, 3, 106, 28, 7, 6, 45, 5, 53, 10, 65, 29, 12, 61, 3,
   7, 12, 22, 44, 5, 18, 38, 26, 10, 60, 17, 11, 13, 19, 10, 8, 12, 6, 58, 5, 5, 127, 14, 3, 82,
   3, 37, 13, 40, 14, 39, 5, 116, 15, 7, 22, 21
  ]

private def gsBlock2 : List ℕ :=
  [
   24, 17, 13, 47, 3, 13, 111, 10, 17, 68, 21, 14, 10, 3, 114, 17, 28, 112, 14, 14, 8, 13, 8, 68, 8,
   90, 5, 32, 7, 85, 19, 5, 5, 3, 110, 20, 8, 30, 59, 41, 3, 10, 31, 47, 53, 41, 5, 29, 30, 5,
   26, 109, 11, 7, 6, 84, 10, 3, 48, 34, 26, 23, 15, 32, 60, 5, 10, 31, 20, 6, 22, 42, 5, 107, 5,
   60, 22, 31, 26, 33, 10, 39, 3, 21, 44, 47, 15, 65, 6, 11, 10, 6, 10, 5, 7, 3, 15, 24, 76, 46,
   10, 47, 12, 7, 46, 29, 12, 17, 5, 12, 10, 18, 11, 11, 10, 21, 3, 5, 12, 34, 29, 87, 6, 15, 13,
   5, 12, 47, 83, 32
  ]

private def gsBlock3 : List ℕ :=
  [
   31, 5, 13, 13, 28, 178, 20, 48, 10, 111, 23, 94, 78, 5, 6, 23, 21, 39, 41, 11, 10, 160, 6, 22, 40,
   80, 35, 108, 8, 22, 141, 47, 32, 13, 51, 6, 11, 85, 12, 10, 13, 89, 6, 7, 15, 46, 7, 34, 17, 47,
   12, 29, 55, 17, 3, 6, 35, 35, 33, 39, 3, 37, 5, 17, 43, 59, 5, 15, 55, 34, 21, 10, 38, 11, 8,
   69, 91, 3, 6, 89, 12, 20, 52, 22, 19, 28, 10, 7, 3, 7, 110, 300, 10, 28, 26, 7, 10, 32, 70, 44,
   198, 19, 20, 12, 8, 19, 3, 39, 5, 20, 3, 17, 22, 34, 14, 6, 26, 50, 6, 277, 34, 5, 46, 42, 60,
   26
  ]

private def gsBlock4 : List ℕ :=
  [
   62, 15, 31, 3, 6, 33, 3, 86, 22, 221, 23, 12, 10, 33, 182, 6, 3, 8, 14, 164, 53, 74, 5, 6, 46,
   53, 10, 19, 10, 5, 17, 3, 29, 8, 6, 19, 12, 119, 75, 10, 5, 7, 75, 115, 3, 21, 41, 8, 6, 5,
   11, 26, 79, 38, 30, 173, 70, 3, 73, 3, 31, 7, 31, 74, 71, 63, 5, 37, 6, 17, 6, 44, 55, 75, 37,
   131, 11, 18, 167, 11, 11, 142, 44, 5, 116, 21, 33, 3, 12, 92, 22, 38, 23, 23, 10, 7, 63, 20, 31, 33,
   3, 32, 33, 114, 15, 15, 21, 17, 53, 19, 6, 33, 35, 11, 10, 24, 6, 52, 62, 14
  ]

private def gsBlock5 : List ℕ :=
  [
   5, 10, 12, 14, 50, 10, 66, 57, 48, 21, 13, 50, 26, 5, 14, 19, 5, 21, 3, 34, 3, 72, 26, 23, 21,
   5, 11, 73, 42, 5, 58, 107, 5, 26, 63, 71, 14, 3, 136, 7, 33, 7, 5, 17, 88, 13, 44, 7, 41, 57,
   8, 57, 23, 12, 14, 61, 47, 8, 5, 5, 44, 12, 13, 11, 12, 6, 58, 3, 57, 10, 84, 69, 3, 21, 37,
   43, 55, 3, 132, 14, 79, 17, 27, 200, 15, 10, 5, 29, 29, 181, 7, 7, 3, 10, 10, 7, 53, 5, 130, 17,
   14, 5, 7, 10, 3, 21, 15, 42, 6, 232, 15, 5, 87, 10, 20, 7
  ]

private def gsBlock6 : List ℕ :=
  [
   24, 12, 3, 14, 6, 7, 39, 45, 13, 52, 54, 5, 30, 26, 55, 5, 7, 34, 42, 62, 3, 7, 17, 10, 7,
   5, 31, 19, 7, 67, 3, 3, 57, 18, 98, 15, 11, 29, 7, 35, 40, 24, 35, 3, 58, 80, 13, 6, 50, 33,
   84, 26, 5, 3, 37, 3, 6, 17, 10, 39, 24, 44, 12, 7, 6, 13, 54, 7, 6, 3, 10, 28, 35, 14, 5,
   24, 5, 17, 5, 153, 5, 37, 10, 17, 30, 6, 35, 14, 14, 17, 11, 14, 21, 20, 54, 7, 11, 31, 22, 17,
   3, 10, 67, 14, 24, 10, 18, 13, 10, 10, 21, 7, 61, 11, 123
  ]

private def gsBlock7 : List ℕ :=
  [
   30, 8, 21, 14, 51, 7, 29, 3, 47, 44, 7, 14, 17, 28, 23, 10, 67, 6, 73, 3, 44, 14, 40, 56, 46,
   5, 13, 5, 3, 15, 6, 7, 67, 6, 18, 3, 8, 13, 15, 40, 5, 40, 17, 94, 32, 5, 11, 21, 199, 3,
   20, 17, 15, 24, 6, 42, 12, 52, 45, 14, 70, 10, 44, 11, 20, 24, 97, 8, 22, 18, 5, 22, 7, 3, 29,
   7, 72, 26, 14, 41, 5, 3, 5, 13
  ]

private theorem inv_init : Inv 5 ⟨2, gsBlock0⟩ := by
  dsimp only [Inv]
  refine Or.inr ⟨by omega, by omega, ?_, fun n hn1 hn2 => by omega⟩
  have h0 : ¬ Nat.Prime 0 := Nat.not_prime_zero
  have h1 : ¬ Nat.Prime 1 := Nat.not_prime_one
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := Nat.prime_three
  have h4 : ¬ Nat.Prime 4 := by norm_num
  rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
  simp [h0, h1, h2, h3, h4]

private theorem scan_block0 :
    scanOddChunks 4 5 (compositeMask >>> 5) ⟨2, gsBlock0⟩ = some ⟨172, []⟩ := by
  rfl

private theorem scan_block1 :
    scanOddChunks 4 1029 (compositeMask >>> 1029) ⟨172, gsBlock1⟩ = some ⟨309, []⟩ := by
  rfl

private theorem scan_block2 :
    scanOddChunks 4 2053 (compositeMask >>> 2053) ⟨309, gsBlock2⟩ = some ⟨439, []⟩ := by
  rfl

private theorem scan_block3 :
    scanOddChunks 4 3077 (compositeMask >>> 3077) ⟨439, gsBlock3⟩ = some ⟨565, []⟩ := by
  rfl

private theorem scan_block4 :
    scanOddChunks 4 4101 (compositeMask >>> 4101) ⟨565, gsBlock4⟩ = some ⟨685, []⟩ := by
  rfl

private theorem scan_block5 :
    scanOddChunks 4 5125 (compositeMask >>> 5125) ⟨685, gsBlock5⟩ = some ⟨801, []⟩ := by
  rfl

private theorem scan_block6 :
    scanOddChunks 4 6149 (compositeMask >>> 6149) ⟨801, gsBlock6⟩ = some ⟨916, []⟩ := by
  rfl

private theorem scan_block7 :
    scanOddChunks 4 7173 (compositeMask >>> 7173) ⟨916, gsBlock7⟩ = some ⟨1000, []⟩ := by
  rfl

end OMA.P_oeis_a242250_R1_H1

theorem OMA.solution : OMA.R_oeis_a242250_R1.H1 := by
  have h0 : OMA.P_oeis_a242250_R1_H1.Inv 1029 ⟨172, []⟩ :=
    OMA.P_oeis_a242250_R1_H1.scanOddChunks_sound 4 5
      (OMA.P_oeis_a242250_R1_H1.compositeMask >>> 5)
      ⟨2, OMA.P_oeis_a242250_R1_H1.gsBlock0⟩ ⟨172, []⟩
      (by omega) (by omega) OMA.P_oeis_a242250_R1_H1.inv_init
      (fun i _ _ => by rw [Nat.testBit_shiftRight])
      OMA.P_oeis_a242250_R1_H1.scan_block0
  have h1 : OMA.P_oeis_a242250_R1_H1.Inv 2053 ⟨309, []⟩ :=
    OMA.P_oeis_a242250_R1_H1.scanOddChunks_sound 4 1029
      (OMA.P_oeis_a242250_R1_H1.compositeMask >>> 1029)
      ⟨172, OMA.P_oeis_a242250_R1_H1.gsBlock1⟩ ⟨309, []⟩
      (by omega) (by omega)
      (OMA.P_oeis_a242250_R1_H1.inv_set_gs h0 OMA.P_oeis_a242250_R1_H1.gsBlock1)
      (fun i _ _ => by rw [Nat.testBit_shiftRight])
      OMA.P_oeis_a242250_R1_H1.scan_block1
  have h2 : OMA.P_oeis_a242250_R1_H1.Inv 3077 ⟨439, []⟩ :=
    OMA.P_oeis_a242250_R1_H1.scanOddChunks_sound 4 2053
      (OMA.P_oeis_a242250_R1_H1.compositeMask >>> 2053)
      ⟨309, OMA.P_oeis_a242250_R1_H1.gsBlock2⟩ ⟨439, []⟩
      (by omega) (by omega)
      (OMA.P_oeis_a242250_R1_H1.inv_set_gs h1 OMA.P_oeis_a242250_R1_H1.gsBlock2)
      (fun i _ _ => by rw [Nat.testBit_shiftRight])
      OMA.P_oeis_a242250_R1_H1.scan_block2
  have h3 : OMA.P_oeis_a242250_R1_H1.Inv 4101 ⟨565, []⟩ :=
    OMA.P_oeis_a242250_R1_H1.scanOddChunks_sound 4 3077
      (OMA.P_oeis_a242250_R1_H1.compositeMask >>> 3077)
      ⟨439, OMA.P_oeis_a242250_R1_H1.gsBlock3⟩ ⟨565, []⟩
      (by omega) (by omega)
      (OMA.P_oeis_a242250_R1_H1.inv_set_gs h2 OMA.P_oeis_a242250_R1_H1.gsBlock3)
      (fun i _ _ => by rw [Nat.testBit_shiftRight])
      OMA.P_oeis_a242250_R1_H1.scan_block3
  have h4 : OMA.P_oeis_a242250_R1_H1.Inv 5125 ⟨685, []⟩ :=
    OMA.P_oeis_a242250_R1_H1.scanOddChunks_sound 4 4101
      (OMA.P_oeis_a242250_R1_H1.compositeMask >>> 4101)
      ⟨565, OMA.P_oeis_a242250_R1_H1.gsBlock4⟩ ⟨685, []⟩
      (by omega) (by omega)
      (OMA.P_oeis_a242250_R1_H1.inv_set_gs h3 OMA.P_oeis_a242250_R1_H1.gsBlock4)
      (fun i _ _ => by rw [Nat.testBit_shiftRight])
      OMA.P_oeis_a242250_R1_H1.scan_block4
  have h5 : OMA.P_oeis_a242250_R1_H1.Inv 6149 ⟨801, []⟩ :=
    OMA.P_oeis_a242250_R1_H1.scanOddChunks_sound 4 5125
      (OMA.P_oeis_a242250_R1_H1.compositeMask >>> 5125)
      ⟨685, OMA.P_oeis_a242250_R1_H1.gsBlock5⟩ ⟨801, []⟩
      (by omega) (by omega)
      (OMA.P_oeis_a242250_R1_H1.inv_set_gs h4 OMA.P_oeis_a242250_R1_H1.gsBlock5)
      (fun i _ _ => by rw [Nat.testBit_shiftRight])
      OMA.P_oeis_a242250_R1_H1.scan_block5
  have h6 : OMA.P_oeis_a242250_R1_H1.Inv 7173 ⟨916, []⟩ :=
    OMA.P_oeis_a242250_R1_H1.scanOddChunks_sound 4 6149
      (OMA.P_oeis_a242250_R1_H1.compositeMask >>> 6149)
      ⟨801, OMA.P_oeis_a242250_R1_H1.gsBlock6⟩ ⟨916, []⟩
      (by omega) (by omega)
      (OMA.P_oeis_a242250_R1_H1.inv_set_gs h5 OMA.P_oeis_a242250_R1_H1.gsBlock6)
      (fun i _ _ => by rw [Nat.testBit_shiftRight])
      OMA.P_oeis_a242250_R1_H1.scan_block6
  have h7 : OMA.P_oeis_a242250_R1_H1.Inv 8197 ⟨1000, []⟩ :=
    OMA.P_oeis_a242250_R1_H1.scanOddChunks_sound 4 7173
      (OMA.P_oeis_a242250_R1_H1.compositeMask >>> 7173)
      ⟨916, OMA.P_oeis_a242250_R1_H1.gsBlock7⟩ ⟨1000, []⟩
      (by omega) (by omega)
      (OMA.P_oeis_a242250_R1_H1.inv_set_gs h6 OMA.P_oeis_a242250_R1_H1.gsBlock7)
      (fun i _ _ => by rw [Nat.testBit_shiftRight])
      OMA.P_oeis_a242250_R1_H1.scan_block7
  rcases h7 with ⟨_, hH1⟩ | ⟨_, hlt, _⟩
  · exact hH1
  · dsimp only at hlt
    omega
