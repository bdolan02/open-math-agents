import OMAReductions.R_oeis_a387865_R1

-- Step oeis-a387865.R1.H1: hypothesis H1 of reduction oeis-a387865.R1
-- Credit: @bdolan02
-- Reduction oeis-a387865.R1 by @goldjoshua81-dev (PR #142241; Stewart sieve search to 100000);
-- earlier C search to 30 million recorded in oeis-a387865.R2 by @survexman (PR #159158).
-- OEIS A387865 (Zhi-Wei Sun, Oct 15 2025; A005153 practical numbers).
-- H1 := ∀ n : ℕ, 4 < n → n ≤ 10000 → ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n

namespace OMA.P_oeis_a387865_R1_H1

open OMA.S_oeis_a387865 (IsPractical IsNextPrime)

/-! ### 1. Bitmask Eratosthenes sieve up to 27457 -/

private def primes163 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

private theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private def repMask (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let r := repMask q k
    r ||| (r <<< (q * 2 ^ k))

private def multMask (q : ℕ) : ℕ :=
  repMask q 14 <<< (2 * q)

private def compositeMask : ℕ :=
  primes163.foldl (fun acc q => acc ||| multMask q) 3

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
        have : q * 2 ^ k ≤ q * 2 ^ (k + 1) :=
          Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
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

private theorem primes163_ge_two : ∀ q ∈ primes163, 2 ≤ q := by decide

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

private theorem coverTree_8 : coverTree 8 0 = true := by rfl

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
    · have := hp.two_le; omega
    · have hq2 := primes163_ge_two q hqmem
      rcases hp.eq_one_or_self_of_dvd q hqdvd with h1 | h2 <;> omega

/-! ### 2. Consecutive-prime pair-sum bitmask scanner through 10007 -/

private structure PairState where
  prev : ℕ
  pmask : ℕ

private def stepOdd (m w : ℕ) (st : PairState) : PairState :=
  if m > 10007 then st
  else if w % 2 == 1 then st
  else
    forceNat (st.pmask ||| (1 <<< (st.prev + m))) fun pm' =>
    forceNat m fun p' =>
      ⟨p', pm'⟩

private def scanOdd64 : ℕ → ℕ → ℕ → PairState → PairState
  | 0, start, w, st => stepOdd start w st
  | k + 1, start, w, st =>
    if start > 10007 then st
    else
      let half := 2 <<< k
      match scanOdd64 k start w st with
      | ⟨p1, pm1⟩ =>
        forceNat (start + half) fun s' =>
        forceNat (w >>> half) fun w' =>
          scanOdd64 k s' w' ⟨p1, pm1⟩

private def scanOddChunks : ℕ → ℕ → ℕ → PairState → PairState
  | 0, start, w, st =>
    if start > 10007 then st
    else
      forceNat (w % 18446744073709551616) fun w64 =>
        scanOdd64 5 start w64 st
  | d + 1, start, w, st =>
    if start > 10007 then st
    else
      let span := 64 <<< d
      match scanOddChunks d start w st with
      | ⟨p1, pm1⟩ =>
        forceNat (start + span) fun s' =>
        forceNat (w >>> span) fun w' =>
          scanOddChunks d s' w' ⟨p1, pm1⟩

private def PairInv (m : ℕ) (st : PairState) : Prop :=
  st.prev.Prime ∧
  st.prev < m ∧
  (∀ r : ℕ, st.prev < r → r < min m 10008 → ¬ r.Prime) ∧
  (∀ s : ℕ, st.pmask.testBit s = true → ∃ p p' : ℕ, IsNextPrime p p' ∧ p + p' = s)

private theorem not_prime_of_even_ge_four {k : ℕ} (h4 : 4 ≤ k) (heven : k % 2 = 0) : ¬ k.Prime := by
  intro hp
  have hdvd : 2 ∣ k := Nat.dvd_of_mod_eq_zero heven
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega

private theorem testBit_one_shiftLeft (k s : ℕ) :
    (1 <<< k).testBit s = decide (s = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : k = s
  · subst h; simp
  · have h' : s ≠ k := Ne.symm h
    simp [h, h']

private theorem stepOdd_sound {m w : ℕ} {st : PairState}
    (hm : 3 ≤ m) (hodd : m % 2 = 1) (hinv : PairInv m st)
    (hw : m ≤ 10007 → w.testBit 0 = compositeMask.testBit m) :
    PairInv (m + 2) (stepOdd m w st) := by
  unfold stepOdd
  rcases hinv with ⟨hprev_p, hprev_lt, hgap, hpmask⟩
  by_cases hgt : m > 10007
  · rw [if_pos hgt]
    refine ⟨hprev_p, by omega, fun r hr1 hr2 => hgap r hr1 (by omega), hpmask⟩
  · rw [if_neg hgt]
    have hmle : m ≤ 10007 := by omega
    have hbit : w.testBit 0 = compositeMask.testBit m := hw hmle
    have hmodbit : (w % 2 == 1) = w.testBit 0 := by
      rw [Nat.testBit_zero]
      by_cases h1 : w % 2 = 1 <;> simp [h1]
    by_cases hcomp : (w % 2 == 1) = true
    · rw [if_pos hcomp]
      have hcm : compositeMask.testBit m = true := by rw [← hbit, ← hmodbit, hcomp]
      have hnp_m : ¬ m.Prime := by
        intro hp
        have hf := (compositeMask_testBit_false_iff_prime (by omega)).mpr hp
        rw [hf] at hcm
        exact Bool.false_ne_true hcm
      refine ⟨hprev_p, by omega, fun r hr1 hr2 => ?_, hpmask⟩
      by_cases hltm : r < m
      · exact hgap r hr1 (by omega)
      · by_cases hrm : r = m
        · subst hrm; exact hnp_m
        · exact not_prime_of_even_ge_four (by omega) (by omega)
    · have hbf : (w % 2 == 1) = false := Bool.eq_false_iff.mpr hcomp
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte, forceNat_eq]
      have hcm : compositeMask.testBit m = false := by rw [← hbit, ← hmodbit, hbf]
      have hmp : m.Prime := (compositeMask_testBit_false_iff_prime (by omega)).mp hcm
      have hnext : IsNextPrime st.prev m :=
        ⟨hprev_p, hmp, hprev_lt, fun r hr1 hr2 => hgap r hr1 (by omega)⟩
      dsimp only [PairInv]
      refine ⟨hmp, by omega, fun r hr1 hr2 => not_prime_of_even_ge_four (by omega) (by omega), ?_⟩
      intro s hs
      rw [Nat.testBit_or, Bool.or_eq_true] at hs
      rcases hs with hs1 | hs2
      · exact hpmask s hs1
      · rw [testBit_one_shiftLeft, decide_eq_true_eq] at hs2
        exact ⟨st.prev, m, hnext, hs2.symm⟩

private theorem scanOdd64_sound :
    ∀ k start w st,
      3 ≤ start → start % 2 = 1 → PairInv start st →
      (∀ i < 2 * 2 ^ k, start + i ≤ 10007 → w.testBit i = compositeMask.testBit (start + i)) →
      PairInv (start + 2 * 2 ^ k) (scanOdd64 k start w st)
  | 0, start, w, st, hge, hodd, hinv, hw =>
    stepOdd_sound hge hodd hinv (fun hm => by simpa using hw 0 (by omega) (by omega))
  | k + 1, start, w, st, hge, hodd, hinv, hw => by
    unfold scanOdd64
    by_cases hgt : start > 10007
    · rw [if_pos hgt]
      rcases hinv with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by omega, fun r hr1 hr2 => h3 r hr1 (by omega), h4⟩
    · rw [if_neg hgt]
      have hhalf : (2 <<< k) = 2 * 2 ^ k := Nat.shiftLeft_eq 2 k
      have hinv1 := scanOdd64_sound k start w st hge hodd hinv
        (fun i hi hle => hw i (by
          have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
          omega) hle)
      cases hst : scanOdd64 k start w st with
      | mk p1 pm1 =>
        rw [hst] at hinv1
        simp only [forceNat_eq, hhalf]
        have hinv2 := scanOdd64_sound k (start + 2 * 2 ^ k) (w >>> (2 * 2 ^ k))
          ⟨p1, pm1⟩ (by omega) (by omega) hinv1
          (fun i hi hle => by
            rw [Nat.testBit_shiftRight]
            have hsum : start + (2 * 2 ^ k + i) = start + 2 * 2 ^ k + i := by omega
            rw [← hsum]
            exact hw (2 * 2 ^ k + i) (by ring_nf; omega) (by omega))
        have hspan : start + 2 * 2 ^ k + 2 * 2 ^ k = start + 2 * 2 ^ (k + 1) := by ring
        rwa [hspan] at hinv2

private theorem scanOddChunks_sound :
    ∀ d start w st,
      3 ≤ start → start % 2 = 1 → PairInv start st →
      (∀ i < 64 * 2 ^ d, start + i ≤ 10007 → w.testBit i = compositeMask.testBit (start + i)) →
      PairInv (start + 64 * 2 ^ d) (scanOddChunks d start w st)
  | 0, start, w, st, hge, hodd, hinv, hw => by
    unfold scanOddChunks
    by_cases hgt : start > 10007
    · rw [if_pos hgt]
      rcases hinv with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by omega, fun r hr1 hr2 => h3 r hr1 (by omega), h4⟩
    · rw [if_neg hgt]
      simp only [forceNat_eq]
      have h64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
      have hres := scanOdd64_sound 5 start (w % 18446744073709551616) st hge hodd hinv
        (fun i hi hle => by
          rw [h64, Nat.testBit_mod_two_pow]
          have hi64 : i < 64 := by omega
          simp only [hi64, decide_true, Bool.true_and]
          exact hw i (by omega) hle)
      simpa using hres
  | d + 1, start, w, st, hge, hodd, hinv, hw => by
    unfold scanOddChunks
    by_cases hgt : start > 10007
    · rw [if_pos hgt]
      rcases hinv with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by omega, fun r hr1 hr2 => h3 r hr1 (by omega), h4⟩
    · rw [if_neg hgt]
      have hspan : (64 <<< d) = 64 * 2 ^ d := Nat.shiftLeft_eq 64 d
      have hinv1 := scanOddChunks_sound d start w st hge hodd hinv
        (fun i hi hle => hw i (by
          have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
          omega) hle)
      cases hst : scanOddChunks d start w st with
      | mk p1 pm1 =>
        rw [hst] at hinv1
        simp only [forceNat_eq, hspan]
        have hinv2 := scanOddChunks_sound d (start + 64 * 2 ^ d) (w >>> (64 * 2 ^ d))
          ⟨p1, pm1⟩ (by omega) (by omega) hinv1
          (fun i hi hle => by
            rw [Nat.testBit_shiftRight]
            have hsum : start + (64 * 2 ^ d + i) = start + 64 * 2 ^ d + i := by omega
            rw [← hsum]
            exact hw (64 * 2 ^ d + i) (by ring_nf; omega) (by omega))
        have htotal : start + 64 * 2 ^ d + 64 * 2 ^ d = start + 64 * 2 ^ (d + 1) := by ring
        rwa [htotal] at hinv2

private theorem pairInv_init : PairInv 3 ⟨2, 0⟩ := by
  dsimp only [PairInv]
  exact ⟨Nat.prime_two, by decide, fun _ h1 h2 => by omega, fun _ h => by simp at h⟩

private def finalPairMask : ℕ :=
  (scanOddChunks 8 3 (compositeMask >>> 3) ⟨2, 0⟩).pmask

private theorem finalPairMask_sound {s : ℕ} (h : finalPairMask.testBit s = true) :
    ∃ p p' : ℕ, IsNextPrime p p' ∧ p + p' = s := by
  have hinv := scanOddChunks_sound 8 3 (compositeMask >>> 3) ⟨2, 0⟩
    (by decide) (by decide) pairInv_init
    (fun i _ _ => by rw [Nat.testBit_shiftRight])
  exact hinv.2.2.2 s h

/-! ### 3. Soundness of practical number divisor-reach certificates -/

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && isSorted (b :: rest)

private theorem pairwise_lt_of_isSorted : ∀ ds, isSorted ds = true → ds.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := pairwise_lt_of_isSorted (b :: rest) h.2
    refine List.Pairwise.cons ?_ htail
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp htail).1 x hx')

private def reachDivs (reach : ℕ) : List ℕ → Option ℕ
  | [] => some reach
  | d :: rest => if d ≤ reach + 1 then reachDivs (reach + d) rest else none

private theorem reachDivs_sound (q : ℕ) :
    ∀ (ds : List ℕ) (A : Finset ℕ) (reach R : ℕ),
      ds.Pairwise (· < ·) →
      (∀ d ∈ ds, d ∈ q.divisors) →
      A ⊆ q.divisors →
      (∀ d ∈ ds, d ∉ A) →
      (∀ m ≤ reach, ∃ s ⊆ A, ∑ x ∈ s, x = m) →
      reachDivs reach ds = some R →
      ∀ m ≤ R, ∃ s ⊆ q.divisors, ∑ x ∈ s, x = m
  | [], A, reach, R, _, _, hAsub, _, hcov, hreach, m, hm => by
    simp only [reachDivs, Option.some.injEq] at hreach
    subst hreach
    obtain ⟨s, hs, hsum⟩ := hcov m hm
    exact ⟨s, Finset.Subset.trans hs hAsub, hsum⟩
  | d :: rest, A, reach, R, hpair, hdivs, hAsub, hdisj, hcov, hreach, m, hm => by
    unfold reachDivs at hreach
    by_cases hdle : d ≤ reach + 1
    · rw [if_pos hdle] at hreach
      have hpair' := List.pairwise_cons.mp hpair
      have hd_mem : d ∈ q.divisors := hdivs d (List.mem_cons_self ..)
      have hd_notA : d ∉ A := hdisj d (List.mem_cons_self ..)
      have hA'sub : insert d A ⊆ q.divisors := Finset.insert_subset hd_mem hAsub
      have hdisj' : ∀ y ∈ rest, y ∉ insert d A := by
        intro y hy hyin
        rcases Finset.mem_insert.mp hyin with rfl | hyA
        · exact lt_irrefl _ (hpair'.1 y hy)
        · exact hdisj y (List.mem_cons_of_mem d hy) hyA
      have hcov' : ∀ k ≤ reach + d, ∃ s ⊆ insert d A, ∑ x ∈ s, x = k := by
        intro k hk
        by_cases hkle : k ≤ reach
        · obtain ⟨s, hs, hsum⟩ := hcov k hkle
          exact ⟨s, Finset.Subset.trans hs (Finset.subset_insert d A), hsum⟩
        · obtain ⟨s, hs, hsum⟩ := hcov (k - d) (by omega)
          have hdns : d ∉ s := fun hds => hd_notA (hs hds)
          refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
          rw [Finset.sum_insert hdns, hsum]
          omega
      exact reachDivs_sound q rest (insert d A) (reach + d) R
        hpair'.2 (fun y hy => hdivs y (List.mem_cons_of_mem d hy))
        hA'sub hdisj' hcov' hreach m hm
    · rw [if_neg hdle] at hreach
      simp at hreach

private def checkPrac (q : ℕ) (ds : List ℕ) : Bool :=
  0 < q &&
  isSorted ds &&
  ds.all (fun d => 0 < d && q % d == 0) &&
  (match reachDivs 0 ds with | none => false | some R => q ≤ R)

private theorem checkPrac_sound {q : ℕ} {ds : List ℕ} (h : checkPrac q ds = true) :
    IsPractical q := by
  simp only [checkPrac, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hqpos, hsort⟩, hdivs⟩, hreach⟩
  cases hrm : reachDivs 0 ds with
  | none => simp [hrm] at hreach
  | some R =>
    rw [hrm] at hreach
    simp only [decide_eq_true_eq] at hreach
    refine ⟨hqpos, fun m hm => ?_⟩
    exact reachDivs_sound q ds ∅ 0 R
      (pairwise_lt_of_isSorted ds hsort)
      (fun d hd => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hdivs d hd).2, hqpos.ne'⟩)
      (Finset.empty_subset _)
      (fun _ _ => Finset.notMem_empty _)
      (fun k hk => ⟨∅, Finset.Subset.refl _, by simp; omega⟩)
      hrm m (le_trans hm hreach)

/-! ### 4. The 61 practical witnesses and 9,996-case bitwise cover -/

private def practicals : List (ℕ × List ℕ) := [
  (2, [1, 2]),
  (4, [1, 2, 4]),
  (6, [1, 2, 3, 6]),
  (8, [1, 2, 4, 8]),
  (12, [1, 2, 3, 4, 6, 12]),
  (16, [1, 2, 4, 8, 16]),
  (18, [1, 2, 3, 6, 9, 18]),
  (20, [1, 2, 4, 5, 10, 20]),
  (24, [1, 2, 3, 4, 6, 8, 12, 24]),
  (28, [1, 2, 4, 7, 14, 28]),
  (30, [1, 2, 3, 5, 6, 10, 15, 30]),
  (32, [1, 2, 4, 8, 16, 32]),
  (36, [1, 2, 3, 4, 6, 9, 12, 18, 36]),
  (40, [1, 2, 4, 5, 8, 10, 20, 40]),
  (42, [1, 2, 3, 6, 7, 14, 21, 42]),
  (48, [1, 2, 3, 4, 6, 8, 12, 16, 24, 48]),
  (54, [1, 2, 3, 6, 9, 18, 27, 54]),
  (56, [1, 2, 4, 7, 8, 14, 28, 56]),
  (60, [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]),
  (64, [1, 2, 4, 8, 16, 32, 64]),
  (66, [1, 2, 3, 6, 11, 22, 33, 66]),
  (72, [1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72]),
  (78, [1, 2, 3, 6, 13, 26, 39, 78]),
  (80, [1, 2, 4, 5, 8, 10, 16, 20, 40, 80]),
  (84, [1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84]),
  (88, [1, 2, 4, 8, 11, 22, 44, 88]),
  (90, [1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 45, 90]),
  (96, [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96]),
  (100, [1, 2, 4, 5, 10, 20, 25, 50, 100]),
  (104, [1, 2, 4, 8, 13, 26, 52, 104]),
  (108, [1, 2, 3, 4, 6, 9, 12, 18, 27, 36, 54, 108]),
  (112, [1, 2, 4, 7, 8, 14, 16, 28, 56, 112]),
  (120, [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120]),
  (126, [1, 2, 3, 6, 7, 9, 14, 18, 21, 42, 63, 126]),
  (128, [1, 2, 4, 8, 16, 32, 64, 128]),
  (132, [1, 2, 3, 4, 6, 11, 12, 22, 33, 44, 66, 132]),
  (140, [1, 2, 4, 5, 7, 10, 14, 20, 28, 35, 70, 140]),
  (144, [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144]),
  (150, [1, 2, 3, 5, 6, 10, 15, 25, 30, 50, 75, 150]),
  (156, [1, 2, 3, 4, 6, 12, 13, 26, 39, 52, 78, 156]),
  (160, [1, 2, 4, 5, 8, 10, 16, 20, 32, 40, 80, 160]),
  (162, [1, 2, 3, 6, 9, 18, 27, 54, 81, 162]),
  (168, [1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 56, 84, 168]),
  (176, [1, 2, 4, 8, 11, 16, 22, 44, 88, 176]),
  (180, [1, 2, 3, 4, 5, 6, 9, 10, 12, 15, 18, 20, 30, 36, 45, 60, 90, 180]),
  (192, [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 192]),
  (196, [1, 2, 4, 7, 14, 28, 49, 98, 196]),
  (198, [1, 2, 3, 6, 9, 11, 18, 22, 33, 66, 99, 198]),
  (200, [1, 2, 4, 5, 8, 10, 20, 25, 40, 50, 100, 200]),
  (204, [1, 2, 3, 4, 6, 12, 17, 34, 51, 68, 102, 204]),
  (208, [1, 2, 4, 8, 13, 16, 26, 52, 104, 208]),
  (220, [1, 2, 4, 5, 10, 11, 20, 22, 44, 55, 110, 220]),
  (224, [1, 2, 4, 7, 8, 14, 16, 28, 32, 56, 112, 224]),
  (234, [1, 2, 3, 6, 9, 13, 18, 26, 39, 78, 117, 234]),
  (240, [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 40, 48, 60, 80, 120, 240]),
  (256, [1, 2, 4, 8, 16, 32, 64, 128, 256]),
  (260, [1, 2, 4, 5, 10, 13, 20, 26, 52, 65, 130, 260]),
  (264, [1, 2, 3, 4, 6, 8, 11, 12, 22, 24, 33, 44, 66, 88, 132, 264]),
  (294, [1, 2, 3, 6, 7, 14, 21, 42, 49, 98, 147, 294]),
  (308, [1, 2, 4, 7, 11, 14, 22, 28, 44, 77, 154, 308]),
  (330, [1, 2, 3, 5, 6, 10, 11, 15, 22, 30, 33, 55, 66, 110, 165, 330])
]

private theorem practicals_ok :
    practicals.all (fun e => checkPrac e.1 e.2) = true := by rfl

private theorem mem_practicals_practical {q : ℕ} (hq : q ∈ practicals.map Prod.fst) :
    IsPractical q := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact checkPrac_sound (List.all_eq_true.mp practicals_ok e he)

private def boundMask : ℕ := (1 <<< 20001) - 1

private def evenMask : ℕ := (repMask 2 14 <<< 10) &&& boundMask

private def coverMask : ℕ :=
  forceNat finalPairMask fun pm =>
    (practicals.map Prod.fst).foldl (fun acc q => acc ||| (pm <<< q)) 0

private theorem testBit_one_shiftLeft_sub_one (m i : ℕ) :
    ((1 <<< m) - 1).testBit i = decide (i < m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem testBit_boundMask (i : ℕ) : boundMask.testBit i = decide (i < 20001) :=
  testBit_one_shiftLeft_sub_one 20001 i

private theorem foldl_shift_or_sound (pm : ℕ)
    (hpm : ∀ s, pm.testBit s = true → ∃ p p' : ℕ, IsNextPrime p p' ∧ p + p' = s)
    (qs : List ℕ) (acc m : ℕ) :
    (qs.foldl (fun a q => a ||| (pm <<< q)) acc).testBit m = true →
      acc.testBit m = true ∨ ∃ q ∈ qs, ∃ p p' : ℕ, IsNextPrime p p' ∧ p + p' + q = m := by
  induction qs generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons q rest ih =>
    intro h
    rw [List.foldl_cons] at h
    rcases ih (acc ||| (pm <<< q)) h with h1 | ⟨q', hq', p, p', hnp, hm⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with hacc | hshift
      · exact Or.inl hacc
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hshift
        obtain ⟨p, p', hnp, hsum⟩ := hpm (m - q) hshift.2
        exact Or.inr ⟨q, List.mem_cons_self .., p, p', hnp, by omega⟩
    · exact Or.inr ⟨q', List.mem_cons_of_mem q hq', p, p', hnp, hm⟩

private theorem cover_all : (coverMask &&& evenMask) = evenMask := by rfl

private theorem evenMask_testBit {n : ℕ} (h1 : 4 < n) (h2 : n ≤ 10000) :
    evenMask.testBit (2 * n) = true := by
  unfold evenMask
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_boundMask,
      testBit_repMask 2 (by decide : 0 < 2)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  exact ⟨⟨by omega, by omega, ⟨n - 5, by omega⟩⟩, by omega⟩

private theorem h1_proof : OMA.R_oeis_a387865_R1.H1 := by
  intro n h1 h2
  have heven : evenMask.testBit (2 * n) = true := evenMask_testBit h1 h2
  have hcov : coverMask.testBit (2 * n) = true := by
    have hbit : (coverMask &&& evenMask).testBit (2 * n) = true := by
      rw [cover_all]; exact heven
    rw [Nat.testBit_and, Bool.and_eq_true] at hbit
    exact hbit.1
  unfold coverMask at hcov
  rw [forceNat_eq] at hcov
  rcases foldl_shift_or_sound finalPairMask (fun _ hs => finalPairMask_sound hs)
      (practicals.map Prod.fst) 0 (2 * n) hcov with hzero | ⟨q, hq, p, p', hnp, heq⟩
  · simp at hzero
  · exact ⟨p, p', q, hnp, mem_practicals_practical hq, heq⟩

end OMA.P_oeis_a387865_R1_H1

theorem OMA.solution : OMA.R_oeis_a387865_R1.H1 :=
  OMA.P_oeis_a387865_R1_H1.h1_proof
