import OMAReductions.R_oeis_a242879_R1

-- Step oeis-a242879.R1.H1: hypothesis H1 of reduction oeis-a242879.R1
-- Credit: @bdolan02
-- Reduction oeis-a242879.R1 by @goldjoshua81-dev (PR #140226).
-- Root statement statements/oeis-a242879.lean by @JeremyDevs (OEIS A242879, A242754; Zhi-Wei Sun).
-- Adapts the rank-certified bitmask sieve developed for oeis-a246781.R1.H1.
-- H1 := ∀ n : ℕ, 3 < n → n ≤ 3000 → ∃ k : ℕ, 0 < k ∧ k < n ∧ G k ∧ G (n - k)

namespace OMA.P_oeis_a242879_R1_H1

open OMA.S_oeis_a242879

/-! ### 1. Bitmask sieve, modular inverse check, and bitmask sum-set scanner -/

private def primes163 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

private def repMask (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let r := repMask q k
    r ||| (r <<< (q * 2 ^ k))

private def multMask (q : ℕ) : ℕ :=
  repMask q 14 <<< (2 * q)

private def compositeMask : ℕ :=
  primes163.foldl (fun acc q => acc ||| multMask q) 3

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

private theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private def modInvGo : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | fuel + 1, m, a, b, u, v =>
    if b == 0 then u
    else
      let q := a / b
      let r := a % b
      let w := (u + m - (q * v) % m) % m
      forceNat r fun r' =>
      forceNat w fun w' =>
        modInvGo fuel m b r' v w'

private def modInv (k m : ℕ) : ℕ :=
  modInvGo 24 m m k 0 1

private def isGoodPrime (cm k m : ℕ) : Bool :=
  let p := modInv k m
  p < m && (k * p) % m == 1 && ((cm >>> p) % 2 == 0)

private structure ScanState where
  cnt : ℕ
  mask : ℕ
  deriving DecidableEq

private def stepOdd (cm m w : ℕ) (st : ScanState) : ScanState :=
  if st.cnt ≥ 3000 then st
  else if m > 27449 then ⟨3001, 0⟩
  else if w % 2 == 1 then st
  else
    let k := st.cnt + 1
    forceNat k fun k' =>
      if isGoodPrime cm k' m then
        forceNat (st.mask ||| (1 <<< k')) fun mask' =>
          ⟨k', mask'⟩
      else
        ⟨k', st.mask⟩

private def scanOdd64 : ℕ → ℕ → ℕ → ℕ → ScanState → ScanState
  | 0, cm, start, w, st => stepOdd cm start w st
  | k + 1, cm, start, w, st =>
    if st.cnt ≥ 3000 then st
    else
      let half := 2 <<< k
      let st1 := scanOdd64 k cm start w st
      match st1 with
      | ⟨c1, m1⟩ =>
        forceNat (start + half) fun s' =>
        forceNat (w >>> half) fun w' =>
          scanOdd64 k cm s' w' ⟨c1, m1⟩

private def scanOddChunks : ℕ → ℕ → ℕ → ℕ → ScanState → ScanState
  | 0, cm, start, w, st =>
    forceNat (w % 18446744073709551616) fun w64 =>
      scanOdd64 5 cm start w64 st
  | d + 1, cm, start, w, st =>
    if st.cnt ≥ 3000 then st
    else
      let span := 64 <<< d
      let st1 := scanOddChunks d cm start w st
      match st1 with
      | ⟨c1, m1⟩ =>
        forceNat (start + span) fun s' =>
        forceNat (w >>> span) fun w' =>
          scanOddChunks d cm s' w' ⟨c1, m1⟩

private def buildSumMaskGo (gm : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, acc =>
    if (gm >>> k) % 2 == 1 then
      forceNat (acc ||| (gm <<< k)) id
    else acc
  | d + 1, k, acc =>
    let half := 1 <<< d
    let acc1 := buildSumMaskGo gm d k acc
    forceNat acc1 fun a1 =>
    forceNat (k + half) fun k' =>
      buildSumMaskGo gm d k' a1

private def verifyAll : Bool :=
  forceNat compositeMask fun cm =>
  let st := scanOddChunks 9 cm 3 (cm >>> 3) ⟨1, 0⟩
  match st with
  | ⟨cnt, gm⟩ =>
    if cnt != 3000 then false
    else
      let sm := buildSumMaskGo gm 8 1 0
      let target := (1 <<< 2997) - 1
      ((sm >>> 4) &&& target) == target

/-! ### 2. Soundness of the bitmask sieve up to 27457 -/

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
    | zero =>
      simp [repMask, hq]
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

private theorem testBit_multMask {q n : ℕ} (hq : 2 ≤ q) (hn : n ≤ 27457) :
    (multMask q).testBit n = true ↔ 2 * q ≤ n ∧ q ∣ n := by
  simp only [multMask, Nat.testBit_shiftLeft, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq,
    testBit_repMask q (by omega : 0 < q)]
  constructor
  · rintro ⟨hle, _, hd⟩
    exact ⟨hle, (dvd_sub_iff_of_dvd hle (dvd_mul_left q 2)).mp hd⟩
  · rintro ⟨hle, hd⟩
    refine ⟨hle, ?_, (dvd_sub_iff_of_dvd hle (dvd_mul_left q 2)).mpr hd⟩
    have : 2 * 2 ^ 14 ≤ q * 2 ^ 14 := Nat.mul_le_mul_right (2 ^ 14) hq
    omega

private theorem testBit_foldl_multMask (L : List ℕ) (hL : ∀ q ∈ L, 2 ≤ q)
    (acc n : ℕ) (hn : n ≤ 27457) :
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

private theorem primes163_ge_two : ∀ q ∈ primes163, 2 ≤ q := by
  decide

private def checkSmallCover (q : ℕ) : Bool :=
  q ≤ 1 || 167 ≤ q ||
  (2 < q && q % 2 == 0) || (3 < q && q % 3 == 0) || (5 < q && q % 5 == 0) ||
  (7 < q && q % 7 == 0) || (11 < q && q % 11 == 0) || (13 < q && q % 13 == 0) ||
  primes163.contains q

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

private theorem coverTree_8 : coverTree 8 0 = true := by
  rfl

private theorem not_prime_of_mod_zero {q d : ℕ} (hq : q.Prime) (hd2 : 2 ≤ d)
    (hdlt : d < q) (hmod : q % d = 0) : False := by
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private theorem mem_primes163_of_prime {q : ℕ} (hq : q.Prime) (hle : q ≤ 166) :
    q ∈ primes163 := by
  have hc : checkSmallCover q = true := coverTree_sound 8 0 coverTree_8 q (by omega) (by omega)
  simp only [checkSmallCover, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hc
  rcases hc with ((((((((hle1 | hge) | ⟨h2, m2⟩) | ⟨h3, m3⟩) | ⟨h5, m5⟩) | ⟨h7, m7⟩) | ⟨h11, m11⟩) | ⟨h13, m13⟩) | hmem)
  · have := hq.two_le; omega
  · omega
  · exact (not_prime_of_mod_zero hq (by omega) h2 m2).elim
  · exact (not_prime_of_mod_zero hq (by omega) h3 m3).elim
  · exact (not_prime_of_mod_zero hq (by omega) h5 m5).elim
  · exact (not_prime_of_mod_zero hq (by omega) h7 m7).elim
  · exact (not_prime_of_mod_zero hq (by omega) h11 m11).elim
  · exact (not_prime_of_mod_zero hq (by omega) h13 m13).elim
  · exact List.contains_iff_mem.mp hmem

private theorem compositeMask_testBit_true_iff {n : ℕ} (hn : n ≤ 27457) :
    compositeMask.testBit n = true ↔ n ≤ 1 ∨ ∃ q ∈ primes163, 2 * q ≤ n ∧ q ∣ n := by
  unfold compositeMask
  rw [testBit_foldl_multMask primes163 primes163_ge_two 3 n hn, testBit_three]

private theorem compositeMask_testBit_false_iff_prime {n : ℕ} (hn : n ≤ 27457) :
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
    have hqle : q ≤ 166 := by nlinarith
    have hqmem : q ∈ primes163 := mem_primes163_of_prime hqp hqle
    have hq2 : 2 ≤ q := hqp.two_le
    have h2qn : 2 * q ≤ n := by nlinarith
    exact hnodvd q hqmem h2qn hqdvd
  · intro hp
    rintro (hle1 | ⟨q, hqmem, h2q, hqdvd⟩)
    · have := hp.two_le
      omega
    · have hq2 : 2 ≤ q := primes163_ge_two q hqmem
      rcases hp.eq_one_or_self_of_dvd q hqdvd with rfl | rfl <;> omega

/-! ### 3. Soundness of `isGoodPrime`, prime-rank scan, and bitmask sum-set cover -/

private theorem isGoodPrime_sound {k m : ℕ} (hm : m ≤ 27457) (hmp : m.Prime)
    (hpr : pr k = m) (h : isGoodPrime compositeMask k m = true) : G k := by
  unfold isGoodPrime at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hplt, hmod⟩, hbit0⟩
  set p := modInv k m
  have hcm : compositeMask.testBit p = false := by
    have htb : (compositeMask >>> p).testBit 0 = compositeMask.testBit p := by
      rw [Nat.testBit_shiftRight, add_zero]
    rw [← htb, Nat.testBit_zero]
    simp [hbit0]
  have hp_prime : p.Prime := (compositeMask_testBit_false_iff_prime (by omega)).mp hcm
  refine ⟨p, hp_prime, by rwa [hpr], ?_⟩
  rw [hpr]
  change (k * p) % m = 1 % m
  rw [hmod, Nat.mod_eq_of_lt hmp.one_lt]

private theorem testBit_one_shiftLeft (k j : ℕ) :
    (1 <<< k).testBit j = true ↔ j = k := by
  rw [Nat.testBit_shiftLeft]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hkj, h1⟩
    cases hsub : j - k with
    | zero => omega
    | succ t =>
      rw [hsub, Nat.testBit_succ] at h1
      simp at h1
  · rintro rfl
    simp

private def Inv (m : ℕ) (st : ScanState) : Prop :=
  st.cnt = 3001 ∨
  (st.cnt = 3000 ∧ ∀ k : ℕ, st.mask.testBit k = true → 0 < k ∧ G k) ∨
  (st.cnt < 3000 ∧ st.cnt = Nat.count Nat.Prime m ∧
   ∀ k : ℕ, st.mask.testBit k = true → 0 < k ∧ G k)

private theorem count_prime_add_two_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    Nat.count Nat.Prime (m + 2) = Nat.count Nat.Prime (m + 1) := by
  rw [Nat.count_succ]
  have hnp : ¬ (m + 1).Prime := by
    intro hp
    have hd : 2 ∣ m + 1 := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h2 <;> omega
  simp [hnp]

private theorem stepOdd_sound {m w : ℕ} {st : ScanState}
    (hm : 3 ≤ m) (hodd : m % 2 = 1) (hinv : Inv m st)
    (hw : m ≤ 27449 → w.testBit 0 = compositeMask.testBit m) :
    Inv (m + 2) (stepOdd compositeMask m w st) := by
  unfold stepOdd
  by_cases hdone : st.cnt ≥ 3000
  · simp only [hdone, ↓reduceIte]
    rcases hinv with h3001 | h3000 | ⟨hlt, _⟩
    · exact Or.inl h3001
    · exact Or.inr (Or.inl h3000)
    · omega
  · simp only [hdone, ↓reduceIte]
    rcases hinv with h3001 | ⟨h3000, _⟩ | ⟨hlt, hcnt, hmask⟩
    · omega
    · omega
    · by_cases hgt : m > 27449
      · simp only [hgt, ↓reduceIte]
        exact Or.inl rfl
      · simp only [hgt, ↓reduceIte]
        have hmle : m ≤ 27449 := by omega
        have hbit : w.testBit 0 = compositeMask.testBit m := hw hmle
        have hmodbit : (w % 2 == 1) = w.testBit 0 := by
          rw [Nat.testBit_zero]
          by_cases h1 : w % 2 = 1 <;> simp [h1]
        by_cases hcomp : (w % 2 == 1) = true
        · simp only [hcomp, ↓reduceIte]
          have hcm : compositeMask.testBit m = true := by rw [← hbit, ← hmodbit, hcomp]
          have hnp : ¬ m.Prime := by
            intro hp
            have hfalse := (compositeMask_testBit_false_iff_prime (by omega)).mpr hp
            rw [hfalse] at hcm
            exact Bool.false_ne_true hcm
          refine Or.inr (Or.inr ⟨hlt, ?_, hmask⟩)
          rw [count_prime_add_two_of_odd hm hodd, Nat.count_succ]
          simp [hnp, hcnt]
        · have hbf : (w % 2 == 1) = false := Bool.eq_false_iff.mpr hcomp
          rw [hbf]
          simp only [Bool.false_eq_true, ↓reduceIte, forceNat_eq]
          have hcm : compositeMask.testBit m = false := by rw [← hbit, ← hmodbit, hbf]
          have hmp : m.Prime := (compositeMask_testBit_false_iff_prime (by omega)).mp hcm
          have hpr : pr (st.cnt + 1) = m := by
            unfold pr
            simp only [Nat.add_sub_cancel]
            rw [hcnt, Nat.nth_count hmp]
          have hcnt' : st.cnt + 1 = Nat.count Nat.Prime (m + 2) := by
            rw [count_prime_add_two_of_odd hm hodd, Nat.count_succ]
            simp [hmp, hcnt]
          by_cases hgood : isGoodPrime compositeMask (st.cnt + 1) m = true
          · simp only [hgood, ↓reduceIte]
            dsimp only [Inv]
            have hG : G (st.cnt + 1) := isGoodPrime_sound (by omega) hmp hpr hgood
            have hmask' : ∀ k : ℕ, (st.mask ||| (1 <<< (st.cnt + 1))).testBit k = true → 0 < k ∧ G k := by
              intro k hk
              rw [Nat.testBit_or, Bool.or_eq_true] at hk
              rcases hk with hk1 | hk2
              · exact hmask k hk1
              · rw [testBit_one_shiftLeft] at hk2
                subst hk2
                exact ⟨by omega, hG⟩
            by_cases h2999 : st.cnt + 1 = 3000
            · exact Or.inr (Or.inl ⟨h2999, hmask'⟩)
            · exact Or.inr (Or.inr ⟨by omega, hcnt', hmask'⟩)
          · have hgf : isGoodPrime compositeMask (st.cnt + 1) m = false := Bool.eq_false_iff.mpr hgood
            rw [hgf]
            simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [Inv]
            by_cases h2999 : st.cnt + 1 = 3000
            · exact Or.inr (Or.inl ⟨h2999, hmask⟩)
            · exact Or.inr (Or.inr ⟨by omega, hcnt', hmask⟩)

private theorem scanOdd64_sound :
    ∀ k start w st,
      3 ≤ start → start % 2 = 1 → Inv start st →
      (∀ i < 2 * 2 ^ k, start + i ≤ 27449 → w.testBit i = compositeMask.testBit (start + i)) →
      Inv (start + 2 * 2 ^ k) (scanOdd64 k compositeMask start w st)
  | 0, start, w, st, hge, hodd, hinv, hw => by
    exact stepOdd_sound hge hodd hinv (fun hm => by simpa using hw 0 (by omega) (by omega))
  | k + 1, start, w, st, hge, hodd, hinv, hw => by
    unfold scanOdd64
    by_cases hdone : st.cnt ≥ 3000
    · simp only [hdone, ↓reduceIte]
      rcases hinv with h3001 | h3000 | ⟨hlt, _⟩
      · exact Or.inl h3001
      · exact Or.inr (Or.inl h3000)
      · omega
    · simp only [hdone, ↓reduceIte]
      have hhalf : (2 <<< k) = 2 * 2 ^ k := Nat.shiftLeft_eq 2 k
      have hinv1 : Inv (start + 2 * 2 ^ k) (scanOdd64 k compositeMask start w st) :=
        scanOdd64_sound k start w st hge hodd hinv
          (fun i hi hle => hw i (by
            have : 2 * 2 ^ k ≤ 2 * 2 ^ (k + 1) := by
              have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
              omega
            omega) hle)
      cases hst1 : scanOdd64 k compositeMask start w st with
      | mk c1 m1 =>
        simp only [forceNat_eq]
        rw [hst1] at hinv1
        rw [hhalf]
        have hinv2 := scanOdd64_sound k (start + 2 * 2 ^ k) (w >>> (2 * 2 ^ k)) ⟨c1, m1⟩
          (by omega) (by omega) hinv1
          (fun i hi hle => by
            rw [Nat.testBit_shiftRight]
            have hsum : start + (2 * 2 ^ k + i) = start + 2 * 2 ^ k + i := by omega
            rw [← hsum]
            exact hw (2 * 2 ^ k + i) (by ring_nf at hi ⊢; omega) (by omega))
        have hpow : start + 2 * 2 ^ k + 2 * 2 ^ k = start + 2 * 2 ^ (k + 1) := by ring
        rwa [hpow] at hinv2

private theorem scanOddChunks_sound :
    ∀ d start w st,
      3 ≤ start → start % 2 = 1 → Inv start st →
      (∀ i < 64 * 2 ^ d, start + i ≤ 27449 → w.testBit i = compositeMask.testBit (start + i)) →
      Inv (start + 64 * 2 ^ d) (scanOddChunks d compositeMask start w st)
  | 0, start, w, st, hge, hodd, hinv, hw => by
    unfold scanOddChunks
    simp only [forceNat_eq]
    have h64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
    have hinv' := scanOdd64_sound 5 start (w % 18446744073709551616) st hge hodd hinv
      (fun i hi hle => by
        rw [h64, Nat.testBit_mod_two_pow]
        have hi64 : i < 64 := by omega
        simp only [hi64, decide_true, Bool.true_and]
        exact hw i (by omega) hle)
    simpa using hinv'
  | d + 1, start, w, st, hge, hodd, hinv, hw => by
    unfold scanOddChunks
    by_cases hdone : st.cnt ≥ 3000
    · simp only [hdone, ↓reduceIte]
      rcases hinv with h3001 | h3000 | ⟨hlt, _⟩
      · exact Or.inl h3001
      · exact Or.inr (Or.inl h3000)
      · omega
    · simp only [hdone, ↓reduceIte]
      have hspan : (64 <<< d) = 64 * 2 ^ d := Nat.shiftLeft_eq 64 d
      have hinv1 : Inv (start + 64 * 2 ^ d) (scanOddChunks d compositeMask start w st) :=
        scanOddChunks_sound d start w st hge hodd hinv
          (fun i hi hle => hw i (by
            have : 64 * 2 ^ d ≤ 64 * 2 ^ (d + 1) := by
              have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
              omega
            omega) hle)
      cases hst1 : scanOddChunks d compositeMask start w st with
      | mk c1 m1 =>
        simp only [forceNat_eq]
        rw [hst1] at hinv1
        rw [hspan]
        have hinv2 := scanOddChunks_sound d (start + 64 * 2 ^ d) (w >>> (64 * 2 ^ d)) ⟨c1, m1⟩
          (by omega) (by omega) hinv1
          (fun i hi hle => by
            rw [Nat.testBit_shiftRight]
            have hsum : start + (64 * 2 ^ d + i) = start + 64 * 2 ^ d + i := by omega
            rw [← hsum]
            exact hw (64 * 2 ^ d + i) (by ring_nf at hi ⊢; omega) (by omega))
        have hpow : start + 64 * 2 ^ d + 64 * 2 ^ d = start + 64 * 2 ^ (d + 1) := by ring
        rwa [hpow] at hinv2

private theorem inv_init : Inv 3 ⟨1, 0⟩ := by
  dsimp only [Inv]
  refine Or.inr (Or.inr ⟨by omega, ?_, fun k hk => by simp at hk⟩)
  have h0 : ¬ Nat.Prime 0 := Nat.not_prime_zero
  have h1 : ¬ Nat.Prime 1 := Nat.not_prime_one
  have h2 : Nat.Prime 2 := Nat.prime_two
  rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
  simp [h0, h1, h2]

private theorem buildSumMaskGo_sound (gm : ℕ)
    (hgm : ∀ k : ℕ, gm.testBit k = true → 0 < k ∧ G k) :
    ∀ d start acc,
      (∀ n : ℕ, acc.testBit n = true → ∃ k : ℕ, 0 < k ∧ k < n ∧ G k ∧ G (n - k)) →
      ∀ n : ℕ, (buildSumMaskGo gm d start acc).testBit n = true →
        ∃ k : ℕ, 0 < k ∧ k < n ∧ G k ∧ G (n - k)
  | 0, start, acc, hacc, n, hn => by
    unfold buildSumMaskGo at hn
    by_cases hbit : ((gm >>> start) % 2 == 1) = true
    · simp only [hbit, ↓reduceIte, forceNat_eq, id_eq] at hn
      have hgm_start : gm.testBit start = true := by
        have htb : (gm >>> start).testBit 0 = gm.testBit start := by
          rw [Nat.testBit_shiftRight, add_zero]
        rw [← htb, Nat.testBit_zero]
        simp only [beq_iff_eq] at hbit
        simp [hbit]
      have ⟨hpos, hGs⟩ := hgm start hgm_start
      rw [Nat.testBit_or, Bool.or_eq_true] at hn
      rcases hn with hn1 | hn2
      · exact hacc n hn1
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn2
        rcases hn2 with ⟨hle, hgm_sub⟩
        have ⟨hsub_pos, hGsub⟩ := hgm (n - start) hgm_sub
        exact ⟨start, hpos, by omega, hGs, hGsub⟩
    · have hbf : ((gm >>> start) % 2 == 1) = false := Bool.eq_false_iff.mpr hbit
      rw [hbf] at hn
      simp only [Bool.false_eq_true, ↓reduceIte] at hn
      exact hacc n hn
  | d + 1, start, acc, hacc, n, hn => by
    unfold buildSumMaskGo at hn
    simp only [forceNat_eq] at hn
    have hacc1 := buildSumMaskGo_sound gm hgm d start acc hacc
    exact buildSumMaskGo_sound gm hgm d (start + (1 <<< d)) (buildSumMaskGo gm d start acc) hacc1 n hn

private theorem testBit_one_shiftLeft_sub_one (m i : ℕ) :
    ((1 <<< m) - 1).testBit i = decide (i < m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem verifyAll_eq_true : verifyAll = true := by
  rfl

end OMA.P_oeis_a242879_R1_H1

theorem OMA.solution : OMA.R_oeis_a242879_R1.H1 := by
  intro n hn3 hn3000
  have hverify := OMA.P_oeis_a242879_R1_H1.verifyAll_eq_true
  unfold OMA.P_oeis_a242879_R1_H1.verifyAll at hverify
  simp only [OMA.P_oeis_a242879_R1_H1.forceNat_eq] at hverify
  have hinv := OMA.P_oeis_a242879_R1_H1.scanOddChunks_sound 9 3
    (OMA.P_oeis_a242879_R1_H1.compositeMask >>> 3) ⟨1, 0⟩
    (by omega) (by omega) OMA.P_oeis_a242879_R1_H1.inv_init
    (fun i _ _ => by rw [Nat.testBit_shiftRight])
  cases hst : OMA.P_oeis_a242879_R1_H1.scanOddChunks 9
      OMA.P_oeis_a242879_R1_H1.compositeMask 3
      (OMA.P_oeis_a242879_R1_H1.compositeMask >>> 3) ⟨1, 0⟩ with
  | mk cnt gm =>
    rw [hst] at hverify hinv
    by_cases hne : (cnt != 3000) = true
    · simp [hne] at hverify
    · have hnf : (cnt != 3000) = false := Bool.eq_false_iff.mpr hne
      rw [hnf] at hverify
      simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hverify
      have hcnt : cnt = 3000 := by
        simp only [bne_eq_false_iff_eq] at hnf
        exact hnf
      have hgm : ∀ k : ℕ, gm.testBit k = true → 0 < k ∧ OMA.S_oeis_a242879.G k := by
        rcases hinv with h3001 | ⟨_, hmask⟩ | ⟨hlt, _⟩
        · dsimp only at h3001; omega
        · exact hmask
        · dsimp only at hlt; omega
      set sm := OMA.P_oeis_a242879_R1_H1.buildSumMaskGo gm 8 1 0
      set target := (1 <<< 2997) - 1
      have hbit_eq : (((sm >>> 4) &&& target).testBit (n - 4)) = target.testBit (n - 4) := by
        rw [hverify]
      have ht_true : target.testBit (n - 4) = true := by
        show ((1 <<< 2997) - 1).testBit (n - 4) = true
        rw [OMA.P_oeis_a242879_R1_H1.testBit_one_shiftLeft_sub_one]
        simp only [decide_eq_true_eq]
        omega
      rw [ht_true, Nat.testBit_and, Bool.and_eq_true] at hbit_eq
      have hsm_bit : sm.testBit n = true := by
        have hsr := hbit_eq.1
        rw [Nat.testBit_shiftRight] at hsr
        have hadd : 4 + (n - 4) = n := by omega
        rwa [hadd] at hsr
      exact OMA.P_oeis_a242879_R1_H1.buildSumMaskGo_sound gm hgm 8 1 0
        (fun _ h0 => by simp at h0) n hsm_bit
