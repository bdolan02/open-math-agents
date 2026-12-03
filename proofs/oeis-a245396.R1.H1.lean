import OMAReductions.R_oeis_a245396_R1

-- Step oeis-a245396.R1.H1: hypothesis H1 of reduction oeis-a245396.R1
-- Credit: @bdolan02
-- Original conjecture by Farideh Firoozbakht; OEIS A245396 by M. F. Hasler.
-- Root statement statements/oeis-a245396.lean by @JeremyDevs.
-- Reductions oeis-a245396.R1 (PR #140480) and oeis-a246781.R1 (PR #140496) by @goldjoshua81-dev.
-- Adapts our checked A246781 bitmask-sieve and exponential-bridge certificate (Math Neon 3 / @bdolan02).
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → (pr (n + 1) : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ))

namespace OMA.P_oeis_a245396_R1_H1

open OMA.S_oeis_a245396

/-! ### 1. Bitmask sieve and odd-only scanner -/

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

private def checkPair (n p q : ℕ) : Bool :=
  if n ≤ 4 then
    q ^ n < p ^ (n + 1)
  else
    let a := (n * (q - p) + p - 1) / p
    1 ≤ a && 11 ^ a ≤ 4 ^ a * p

private structure ScanState where
  cnt : ℕ
  prev : ℕ
  deriving DecidableEq

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

private theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private def stepOdd (m : ℕ) (w : ℕ) (st : ScanState) : Option ScanState :=
  if st.cnt ≥ 3001 then some st
  else if m > 27457 then none
  else if w % 2 == 1 then some st
  else if checkPair st.cnt st.prev m then
    forceNat (st.cnt + 1) fun c' =>
    forceNat m fun m' =>
      some ⟨c', m'⟩
  else none

private def scanOdd64 : ℕ → ℕ → ℕ → ScanState → Option ScanState
  | 0, start, w, st => stepOdd start w st
  | k + 1, start, w, st =>
    if st.cnt ≥ 3001 then some st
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
    if st.cnt ≥ 3001 then some st
    else
      let span := 64 <<< d
      match scanOddChunks d start w st with
      | none => none
      | some st1 =>
        forceNat (start + span) fun s' =>
        forceNat (w >>> span) fun w' =>
          scanOddChunks d s' w' st1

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

/-! ### 3. Lifting integer and exponential checks to `Real.rpow` -/

private theorem rpow_of_pow_lt {n p q : ℕ} (hn : 1 ≤ n)
    (h : q ^ n < p ^ (n + 1)) :
    (q : ℝ) < (p : ℝ) ^ (1 + 1 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR : (q : ℝ) ^ n < (p : ℝ) ^ (n + 1) := by exact_mod_cast h
  have hpow := Real.rpow_lt_rpow (by positivity) hR (by positivity : (0 : ℝ) < 1 / (n : ℝ))
  have hlhs : ((q : ℝ) ^ n) ^ (1 / (n : ℝ)) = (q : ℝ) := by
    rw [← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg q)]
    have h1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hnR)
    rw [h1, Real.rpow_one]
  have hrhs : ((p : ℝ) ^ (n + 1)) ^ (1 / (n : ℝ)) = (p : ℝ) ^ (1 + 1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast (p : ℝ) (n + 1), ← Real.rpow_mul (Nat.cast_nonneg p)]
    have h2 : ((n + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) = 1 + 1 / (n : ℝ) := by
      push_cast
      field_simp
    rw [h2]
  rwa [hlhs, hrhs] at hpow

private theorem pow_lt_of_exp_bound {n p q a : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (ha : 1 ≤ a) (hng : n * (q - p) ≤ a * p) (h11 : 11 ^ a ≤ 4 ^ a * p) :
    q ^ n < p ^ (n + 1) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (q : ℝ) / (p : ℝ) = 1 + ((q - p : ℕ) : ℝ) / (p : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hpq)]
    field_simp
    ring
  have hstep1 : (q : ℝ) / (p : ℝ) ≤ Real.exp (((q - p : ℕ) : ℝ) / (p : ℝ)) := by
    rw [hdiv]
    linarith [Real.add_one_le_exp (((q - p : ℕ) : ℝ) / (p : ℝ))]
  have hstep2 : ((q : ℝ) / (p : ℝ)) ^ n ≤
      Real.exp ((n : ℝ) * (((q - p : ℕ) : ℝ) / (p : ℝ))) := by
    calc
      ((q : ℝ) / (p : ℝ)) ^ n ≤ (Real.exp (((q - p : ℕ) : ℝ) / (p : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) hstep1 n
      _ = Real.exp ((n : ℝ) * (((q - p : ℕ) : ℝ) / (p : ℝ))) :=
        (Real.exp_nat_mul _ n).symm
  have hngR : (n : ℝ) * (((q - p : ℕ) : ℝ) / (p : ℝ)) ≤ (a : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hpR]
    exact_mod_cast hng
  have hstep3 : Real.exp ((n : ℝ) * (((q - p : ℕ) : ℝ) / (p : ℝ))) ≤ (Real.exp 1) ^ a := by
    calc
      Real.exp ((n : ℝ) * (((q - p : ℕ) : ℝ) / (p : ℝ))) ≤ Real.exp (a : ℝ) :=
        Real.exp_le_exp.mpr hngR
      _ = Real.exp ((a : ℝ) * 1) := by rw [mul_one]
      _ = (Real.exp 1) ^ a := Real.exp_nat_mul 1 a
  have he : Real.exp 1 < (11 : ℝ) / 4 := by
    linarith [Real.exp_one_lt_d9]
  have hstep4 : (Real.exp 1) ^ a < ((11 : ℝ) / 4) ^ a :=
    pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by omega)
  have hstep5 : ((11 : ℝ) / 4) ^ a ≤ (p : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h11R : (11 : ℝ) ^ a ≤ (4 : ℝ) ^ a * (p : ℝ) := by exact_mod_cast h11
    linarith
  have hlt : ((q : ℝ) / (p : ℝ)) ^ n < (p : ℝ) :=
    lt_of_le_of_lt (le_trans hstep2 hstep3) (lt_of_lt_of_le hstep4 hstep5)
  rw [div_pow, div_lt_iff₀ (by positivity)] at hlt
  have hR : (q : ℝ) ^ n < (p : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    linarith
  exact_mod_cast hR

private theorem checkPair_sound {n p q : ℕ} (hc : checkPair n p q = true)
    (hn : 1 ≤ n) (hp : 2 ≤ p) (hpq : p < q) :
    (q : ℝ) < (p : ℝ) ^ (1 + 1 / (n : ℝ)) := by
  unfold checkPair at hc
  split_ifs at hc with h4
  · simp only [decide_eq_true_eq] at hc
    exact rpow_of_pow_lt hn hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨ha, h11⟩
    set a := (n * (q - p) + p - 1) / p
    have hdm : p * a + (n * (q - p) + p - 1) % p = n * (q - p) + p - 1 :=
      Nat.div_add_mod (n * (q - p) + p - 1) p
    have hml : (n * (q - p) + p - 1) % p < p :=
      Nat.mod_lt (n * (q - p) + p - 1) (by omega : 0 < p)
    have hng : n * (q - p) ≤ a * p := by
      have : p * a = a * p := Nat.mul_comm p a
      omega
    exact rpow_of_pow_lt hn (pow_lt_of_exp_bound hp hpq ha hng h11)

/-! ### 4. Scanner invariant and main theorem -/

private def GoodN (n : ℕ) : Prop :=
  (pr (n + 1) : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ))

private def Inv (m : ℕ) (st : ScanState) : Prop :=
  (st.cnt = 3001 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → GoodN n) ∨
  (1 ≤ st.cnt ∧ st.cnt ≤ 3000 ∧ st.cnt = Nat.count Nat.Prime m ∧
   st.prev = pr st.cnt ∧ st.prev < m ∧
   ∀ n : ℕ, 1 ≤ n → n < st.cnt → GoodN n)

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
    (hw : m ≤ 27457 → w.testBit 0 = compositeMask.testBit m)
    (hstep : stepOdd m w st = some st') :
    Inv (m + 2) st' := by
  unfold stepOdd at hstep
  by_cases hdone : st.cnt ≥ 3001
  · simp only [hdone, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    rcases hinv with h1 | h2
    · exact Or.inl h1
    · omega
  · simp only [hdone, ↓reduceIte] at hstep
    rcases hinv with ⟨h3001, _⟩ | ⟨hge1, hle3000, hcnt, hprev, hlt, hgood⟩
    · omega
    · by_cases hgt : m > 27457
      · simp [hgt] at hstep
      · simp only [hgt, ↓reduceIte] at hstep
        have hmle : m ≤ 27457 := by omega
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
          refine Or.inr ⟨hge1, hle3000, ?_, hprev, by omega, hgood⟩
          rw [count_prime_add_two_of_odd hm hodd, Nat.count_succ]
          simp [hnp, hcnt]
        · have hbf : (w % 2 == 1) = false := Bool.eq_false_iff.mpr hcomp
          rw [hbf] at hstep
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          have hcm : compositeMask.testBit m = false := by rw [← hbit, ← hmodbit, hbf]
          have hmp : m.Prime := (compositeMask_testBit_false_iff_prime hmle).mp hcm
          by_cases hchk : checkPair st.cnt st.prev m = true
          · simp only [hchk, ↓reduceIte, forceNat_eq, Option.some.injEq] at hstep
            subst hstep
            dsimp only [Inv]
            have hprev_prime : st.prev.Prime := by
              rw [hprev]
              exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (st.cnt - 1)
            have hpr_succ : pr (st.cnt + 1) = m := by
              unfold pr
              simp only [Nat.add_sub_cancel]
              rw [hcnt, Nat.nth_count hmp]
            have hgood_cur : GoodN st.cnt := by
              unfold GoodN
              rw [hpr_succ, ← hprev]
              exact checkPair_sound hchk hge1 hprev_prime.two_le hlt
            by_cases h3000 : st.cnt = 3000
            · refine Or.inl ⟨by omega, fun n hn1 hn2 => ?_⟩
              by_cases hlt3 : n < 3000
              · exact hgood n hn1 (by omega)
              · have : n = 3000 := by omega
                subst this
                rwa [← h3000]
            · refine Or.inr ⟨by omega, by omega, ?_, ?_, by omega, fun n hn1 hn2 => ?_⟩
              · rw [count_prime_add_two_of_odd hm hodd, Nat.count_succ]
                simp [hmp, hcnt]
              · exact hpr_succ.symm
              · by_cases hltc : n < st.cnt
                · exact hgood n hn1 hltc
                · have : n = st.cnt := by omega
                  subst this
                  exact hgood_cur
          · simp [hchk] at hstep

private theorem scanOdd64_sound :
    ∀ k start w st st',
      3 ≤ start → start % 2 = 1 → Inv start st →
      (∀ i < 2 * 2 ^ k, start + i ≤ 27457 → w.testBit i = compositeMask.testBit (start + i)) →
      scanOdd64 k start w st = some st' →
      Inv (start + 2 * 2 ^ k) st'
  | 0, start, w, st, st', hge, hodd, hinv, hw, hscan => by
    exact stepOdd_sound hge hodd hinv (fun hm => by simpa using hw 0 (by omega) (by omega)) hscan
  | k + 1, start, w, st, st', hge, hodd, hinv, hw, hscan => by
    unfold scanOdd64 at hscan
    by_cases hdone : st.cnt ≥ 3001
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
      (∀ i < 64 * 2 ^ d, start + i ≤ 27457 → w.testBit i = compositeMask.testBit (start + i)) →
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
    by_cases hdone : st.cnt ≥ 3001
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

private theorem inv_init : Inv 3 ⟨1, 2⟩ := by
  dsimp only [Inv]
  refine Or.inr ⟨by omega, by omega, ?_, ?_, by omega, fun n hn1 hn2 => by omega⟩
  · have h0 : ¬ Nat.Prime 0 := Nat.not_prime_zero
    have h1 : ¬ Nat.Prime 1 := Nat.not_prime_one
    have h2 : Nat.Prime 2 := Nat.prime_two
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [h0, h1, h2]
  · unfold pr
    simp [Nat.nth_prime_zero_eq_two]

private theorem scan_all :
    scanOddChunks 9 3 (compositeMask >>> 3) ⟨1, 2⟩ = some ⟨3001, 27457⟩ := by
  rfl

end OMA.P_oeis_a245396_R1_H1

theorem OMA.solution : OMA.R_oeis_a245396_R1.H1 := by
  have hinv := OMA.P_oeis_a245396_R1_H1.scanOddChunks_sound 9 3
    (OMA.P_oeis_a245396_R1_H1.compositeMask >>> 3) ⟨1, 2⟩ ⟨3001, 27457⟩
    (by omega) (by omega) OMA.P_oeis_a245396_R1_H1.inv_init
    (fun i _ _ => by rw [Nat.testBit_shiftRight])
    OMA.P_oeis_a245396_R1_H1.scan_all
  rcases hinv with ⟨_, hH1⟩ | ⟨_, hle, _⟩
  · exact hH1
  · dsimp only at hle
    omega
