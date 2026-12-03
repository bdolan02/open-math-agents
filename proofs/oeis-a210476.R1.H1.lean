import OMAReductions.R_oeis_a210476_R1

-- Step oeis-a210476.R1.H1: hypothesis H1 of reduction oeis-a210476.R1
-- Credit: @bdolan02 (solver)
-- Statement credit: @max-otc (OEIS A210476)
-- Reduction credit: @goldjoshua81-dev (PR #138567, kit/search/b17.py)
-- Segmented bitset sieve engine adapted from @Genbox (OeisA111291.colton_conjecture.R2.H1.lean)
-- and our verified oeis-a247975.R1.H1 / oeis-a237614.R1.H1 certificates (Math Neon 2 / @bdolan02),
-- combined with a 64-bit-word 2-gap P3 scanner across 237 segments up to 3883010.
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 50 → n ≠ 7 → (a n).Prime ∧ (a n + 4).Prime

/-!
# Finite cousin-prime verification for OEIS A210476 on `2 ≤ n ≤ 50`, `n ≠ 7`

Proves `OMA.R_oeis_a210476_R1.H1`: for every `2 ≤ n ≤ 50` with `n ≠ 7`, both `a n` and `a n + 4`
are prime, where `a n` is the least prime `q ≡ 3 (mod 4)` such that the open interval
`(q * n, nextP3 q * n)` contains exactly one prime `≡ 3 (mod 4)`.

## Proof outline
1. **Segmented Eratosthenes & `3 mod 4` bitset sieve (`PrimeSieve`):** Exact `P3` bitmask
   `p3Mask lo len` up to `3883010` using the 297 primes `< 1971` (`1971 ^ 2 = 3884841 > 3883010`).
2. **Existence at all 48 witnesses (`Bridge`):** For each of the 48 pairs `(n, q)` (from
   `n = 2, q = 7` through `n = 50, q = 77587, nextP3 = 77591`, unique interior `P3` prime
   `3879527`), certifies `P3 q`, `P3 (q + 4)` (hence `nextP3 q = q + 4`), and
   `((Finset.Ioo (q * n) ((q + 4) * n)).filter P3).card = 1`. This yields `P3 (a n)` (in
   particular `(a n).Prime`) and `a n ≤ q`.
3. **Eliminating non-cousin earlier candidates (`¬ (p + 4).Prime`):** Any `P3` prime `p ≤ q` with
   `¬ (p + 4).Prime` has `p + 8 ≤ nextP3 p`, giving an open interval of width `≥ 8 * n`.
   - For the 28 cases `n ∈ {20, 22, 24, 26..50}`, a 64-bit-word `(firstBit, lastBit)` 2-gap
     scanner (`TwoGap`) over 237 segments proves every `3 ≤ u ≤ q * n` has two distinct `P3`
     primes in `(u, u + 8 * n)`, immediately giving `card ≥ 2 ≠ 1`.
   - For the 5 medium cases `n ∈ {18, 19, 21, 23, 25}`, the same scanner over segments `0..17`
     with `G = 143` isolates 84 windows containing 36 explicit non-cousin `P3` hits, each closed
     by two certified `P3` primes inside `(p * n, nextP3 p * n)`.
   - For the 15 small cases `n ∈ {2..17} \ {7}` (all `< 16384`), every earlier non-cousin `P3`
     prime is checked directly on Segment 0's `p3Mask`.

## Attribution
- OEIS A210476 (https://oeis.org/A210476).
- Statement `oeis-a210476` by `@max-otc`.
- Reduction `oeis-a210476.R1` and prior numerical search by `@goldjoshua81-dev` (PR #138567).
- Segmented bitset sieve pattern adapted from `@Genbox` and our verified `oeis-a237614.R1.H1` proof.
- Proof and 2-gap certificate by `@bdolan02`.
-/

namespace A210476H1

open OMA.S_oeis_a210476

namespace PrimeSieve

open Finset

def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len + 1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat) ^ step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat) ^ step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j + 1, by omega, ?_⟩
        rw [Nat.mul_succ]; omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

def phase (lo p : Nat) : Nat := p * ((lo + p - 1) / p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo + p - 1) hp
  have hdiv := Nat.mod_add_div (lo + p - 1) p
  unfold phase
  exact ⟨by omega, ⟨(lo + p - 1) / p, by omega⟩⟩

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo + i ↔ ∃ j, i = phase lo p + p * j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra h
      have hm := Nat.mul_le_mul_left p (show r + 1 ≤ q by omega)
      rw [Nat.mul_succ] at hm; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr; exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    exact ⟨q + j, by rw [Nat.mul_add]; omega⟩

def progressionMask (lo len p : Nat) : Nat :=
  pulses p (len / p + 1) <<< phase lo p

lemma progression_bit {p : Nat} (hp : 0 < p) (lo len i : Nat) (hi : i < len) :
    (progressionMask lo len p).testBit i = true ↔ p ∣ lo + i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit hp, divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩; exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len / p + 1 := by
      have h : p * j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    exact ⟨Nat.le_add_right _ _, j, hj, by omega⟩

private def eligibleDivisors : List Nat :=
  (List.range 1971).filter (fun p =>
    decide (2 ≤ p ∧ (p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] ∨ Nat.Coprime p (Nat.factorial 45))))

private def smallDivisors : List Nat := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 1971 ∧ 2 ≤ p ∧
      (p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] ∨ Nat.Coprime p (Nat.factorial 45)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_le_45_mem {p : Nat} (hp : p.Prime) (h45 : p ≤ 45) :
    p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] := by
  have h := hp.two_le
  interval_cases p <;> first | decide | (exfalso; revert hp; decide)

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 1971) :
    p ∈ smallDivisors := by
  refine mem_smallDivisors.mpr ⟨hb, hp.two_le, ?_⟩
  by_cases h : p ≤ 45
  · exact Or.inl (prime_le_45_mem hp h)
  · exact Or.inr (hp.coprime_factorial_of_lt (by omega))

private def properMask (lo len p : Nat) : Nat :=
  progressionMask lo len p ^^^
    (if lo ≤ p ∧ p < lo + len then (1 : Nat) <<< (p - lo) else 0)

private lemma properMask_bit {lo len p i : Nat} (hp : 0 < p) (hi : i < len) :
    (properMask lo len p).testBit i = true ↔ p ∣ lo + i ∧ p ≠ lo + i := by
  have singleton :
      (if lo ≤ p ∧ p < lo + len then (1 : Nat) <<< (p - lo) else 0).testBit i = true ↔
        p = lo + i := by
    split
    · next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · next h =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  unfold properMask
  rw [Nat.testBit_xor]
  by_cases h : p = lo + i
  · have hm := (progression_bit hp lo len i hi).mpr (h ▸ (dvd_rfl : p ∣ p))
    rw [hm, singleton.mpr h]
    simp [h]
  · have hs : (if lo ≤ p ∧ p < lo + len then (1 : Nat) <<< (p - lo) else 0).testBit i = false :=
      Bool.eq_false_iff.mpr (h ∘ singleton.mp)
    rw [hs, Bool.xor_false, progression_bit hp lo len i hi]
    simp [h]

private def rejectMask (lo len : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => properMask lo len p ||| rejectMask lo len ps

private lemma rejectMask_bit {lo len i : Nat} (hi : i < len)
    (ps : List Nat) (hps : ∀ p ∈ ps, 0 < p) :
    (rejectMask lo len ps).testBit i = true ↔ ∃ p ∈ ps, p ∣ lo + i ∧ p ≠ lo + i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, properMask_bit (hps p (by simp)) hi,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, hd⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q, rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q, hq, hd⟩

private def intervalDivisors (limit : Nat) : List Nat :=
  smallDivisors.filter (fun p => decide (p ^ 2 < limit))

private lemma mem_intervalDivisors {limit p : Nat} :
    p ∈ intervalDivisors limit ↔ p ∈ smallDivisors ∧ p ^ 2 < limit := by
  rw [intervalDivisors, List.mem_filter, decide_eq_true_eq]

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit)
    (hhi : limit ≤ 3883010) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 1971 := by
      by_contra hge
      push Not at hge
      have hsq := Nat.pow_le_pow_left hge 2
      norm_num at hsq
      omega
    exact h ⟨n.minFac, mem_intervalDivisors.mpr ⟨prime_mem_smallDivisors hp hmin, hs.trans_lt hn⟩,
      n.minFac_dvd, ne_of_lt ((Nat.not_prime_iff_minFac_lt hlo).mp hnot)⟩
  · intro h hex
    obtain ⟨p, hp, hd, hne⟩ := hex
    obtain ⟨_, hp2, _⟩ := mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1
    exact hne ((Nat.dvd_prime_two_le h hp2).mp hd)

def primeMask (lo len : Nat) : Nat :=
  let box := pulses 1 len
  box ^^^ (box &&& rejectMask lo len (intervalDivisors (lo + len)))

theorem primeMask_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo + len ≤ 3883010)
    (hi : i < len) : (primeMask lo len).testBit i = true ↔ (lo + i).Prime := by
  unfold primeMask
  have hbox : (pulses 1 len).testBit i = true :=
    (pulses_bit (by decide : 0 < 1) len i).mpr ⟨i, hi, by omega⟩
  rw [Nat.testBit_xor, Nat.testBit_and, hbox, Bool.true_and, Bool.true_xor]
  have hrej := rejectMask_bit (lo := lo) hi (intervalDivisors (lo + len))
    (fun p hp => Nat.lt_of_lt_of_le (by decide : 0 < 2)
      (mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1).2.1)
  have hbool :
      (!(rejectMask lo len (intervalDivisors (lo + len))).testBit i) = true ↔
      (rejectMask lo len (intervalDivisors (lo + len))).testBit i = false := by
    cases (rejectMask lo len (intervalDivisors (lo + len))).testBit i <;> decide
  rw [hbool, ← Bool.not_eq_true, hrej, no_small_factor (by omega) (by omega) hhi]

theorem primeMask_bit_false_of_ge {lo len i : Nat} (hge : len ≤ i) :
    (primeMask lo len).testBit i = false := by
  unfold primeMask
  have hbox : (pulses 1 len).testBit i = false := by
    rw [Bool.eq_false_iff, ne_eq, pulses_bit (by decide : 0 < 1)]
    rintro ⟨j, hj, heq⟩
    omega
  rw [Nat.testBit_xor, Nat.testBit_and, hbox]
  simp

def mod3Mask (lo len : Nat) : Nat :=
  pulses 4 (len / 4 + 1) <<< ((3 + 4 - lo % 4) % 4)

def p3Mask (lo len : Nat) : Nat :=
  primeMask lo len &&& mod3Mask lo len

theorem p3Mask_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo + len ≤ 3883010)
    (hi : i < len) : (p3Mask lo len).testBit i = true ↔ P3 (lo + i) := by
  unfold p3Mask mod3Mask P3
  rw [Nat.testBit_and, Bool.and_eq_true, primeMask_bit hlo hhi hi, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, pulses_bit (by decide : 0 < 4)]
  constructor
  · rintro ⟨hpr, hle, j, _, heq⟩
    refine ⟨hpr, ?_⟩
    omega
  · rintro ⟨hpr, hmod⟩
    refine ⟨hpr, ?_, (i - (3 + 4 - lo % 4) % 4) / 4, ?_, ?_⟩ <;> omega

theorem p3Mask_bit_false_of_ge {lo len i : Nat} (hge : len ≤ i) :
    (p3Mask lo len).testBit i = false := by
  unfold p3Mask
  rw [Nat.testBit_and, primeMask_bit_false_of_ge hge]
  simp

end PrimeSieve

namespace Pop

open Finset

def popByte (word : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * (word % 256))) % 16

private lemma popByte_checked : ∀ b : Fin 256,
    popByte b.val = ∑ i ∈ range 8, (b.val.testBit i).toNat := by
  decide +kernel

lemma popByte_eq (word : Nat) :
    popByte word = ∑ i ∈ range 8, (word.testBit i).toNat := by
  have h := popByte_checked ⟨word % 256, Nat.mod_lt _ (by decide)⟩
  have hp : popByte (word % 256) = popByte word := by simp [popByte]
  change popByte (word % 256) = ∑ i ∈ range 8, ((word % 256).testBit i).toNat at h
  rw [hp] at h; rw [h]
  refine sum_congr rfl fun i hi => ?_
  have hlt := mem_range.mp hi
  rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
  simp [hlt]

def popPow2 : Nat → Nat → Nat
  | 0, word => popByte word
  | d + 1, word =>
    let half := 8 * (2 ^ d)
    popPow2 d (word % (2 ^ half)) + popPow2 d (word >>> half)

theorem popPow2_eq (d word : Nat) :
    popPow2 d word = ∑ i ∈ range (8 * 2 ^ d), (word.testBit i).toNat := by
  induction d generalizing word with
  | zero => simpa [popPow2] using popByte_eq word
  | succ d ih =>
    rw [popPow2, ih, ih]
    have hsplit : 8 * 2 ^ (d + 1) = 8 * 2 ^ d + 8 * 2 ^ d := by ring
    rw [hsplit, sum_range_add]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hlt := mem_range.mp hi
      simp [Nat.testBit_mod_two_pow, hlt]
    · refine sum_congr rfl fun i hi => ?_
      simp [Nat.testBit_shiftRight, Nat.add_comm]

end Pop

namespace TwoGap

def firstBitPow2 : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, w =>
    let half := 2 ^ d
    if w % (2 ^ half) != 0 then firstBitPow2 d (w % (2 ^ half))
    else half + firstBitPow2 d (w >>> half)

def lastBitPow2 : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, w =>
    let half := 2 ^ d
    if w >>> half != 0 then half + lastBitPow2 d (w >>> half)
    else lastBitPow2 d (w % (2 ^ half))

lemma firstBitPow2_spec : ∀ (d w : Nat), w ≠ 0 → w < 2 ^ (2 ^ d) →
    w.testBit (firstBitPow2 d w) = true ∧ firstBitPow2 d w < 2 ^ d
  | 0, w, hne, hlt => by
    have hw : w = 1 := by simp at hlt; omega
    subst hw
    simp [firstBitPow2]
  | d + 1, w, hne, hlt => by
    unfold firstBitPow2
    dsimp only
    set half := 2 ^ d
    have hpow : 2 ^ (2 ^ (d + 1)) = 2 ^ half * 2 ^ half := by
      rw [← pow_add, show half + half = 2 ^ (d + 1) by simp [half]; ring]
    by_cases hlo : w % 2 ^ half ≠ 0
    · have hbeq : (w % 2 ^ half != 0) = true := bne_iff_ne.mpr hlo
      rw [hbeq]
      simp only [↓reduceIte]
      have hlt_lo : w % 2 ^ half < 2 ^ half := Nat.mod_lt w (Nat.pos_of_ne_zero (by positivity))
      obtain ⟨hbit, hidx⟩ := firstBitPow2_spec d (w % 2 ^ half) hlo hlt_lo
      rw [Nat.testBit_mod_two_pow] at hbit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
      exact ⟨hbit.2, lt_trans hidx (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self d))⟩
    · push Not at hlo
      have hbeq : (w % 2 ^ half != 0) = false := by simp [hlo]
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhi_ne : w >>> half ≠ 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        have hdm := Nat.div_add_mod w (2 ^ half)
        rw [hlo, add_zero] at hdm
        intro h0
        rw [h0, mul_zero] at hdm
        exact hne hdm.symm
      have hhi_lt : w >>> half < 2 ^ half := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← hpow]
        exact hlt
      obtain ⟨hbit, hidx⟩ := firstBitPow2_spec d (w >>> half) hhi_ne hhi_lt
      rw [Nat.testBit_shiftRight] at hbit
      refine ⟨hbit, ?_⟩
      have : 2 ^ (d + 1) = half + half := by simp [half]; ring
      omega

lemma lastBitPow2_spec : ∀ (d w : Nat), w ≠ 0 → w < 2 ^ (2 ^ d) →
    w.testBit (lastBitPow2 d w) = true ∧ lastBitPow2 d w < 2 ^ d
  | 0, w, hne, hlt => by
    have hw : w = 1 := by simp at hlt; omega
    subst hw
    simp [lastBitPow2]
  | d + 1, w, hne, hlt => by
    unfold lastBitPow2
    dsimp only
    set half := 2 ^ d
    have hpow : 2 ^ (2 ^ (d + 1)) = 2 ^ half * 2 ^ half := by
      rw [← pow_add, show half + half = 2 ^ (d + 1) by simp [half]; ring]
    by_cases hhi : w >>> half ≠ 0
    · have hbeq : (w >>> half != 0) = true := bne_iff_ne.mpr hhi
      rw [hbeq]
      simp only [↓reduceIte]
      have hhi_lt : w >>> half < 2 ^ half := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← hpow]
        exact hlt
      obtain ⟨hbit, hidx⟩ := lastBitPow2_spec d (w >>> half) hhi hhi_lt
      rw [Nat.testBit_shiftRight] at hbit
      refine ⟨hbit, ?_⟩
      have : 2 ^ (d + 1) = half + half := by simp [half]; ring
      omega
    · push Not at hhi
      have hbeq : (w >>> half != 0) = false := by simp [hhi]
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlo_ne : w % 2 ^ half ≠ 0 := by
        rw [Nat.shiftRight_eq_div_pow] at hhi
        have hdm := Nat.div_add_mod w (2 ^ half)
        rw [hhi, mul_zero, zero_add] at hdm
        rwa [hdm]
      have hlt_lo : w % 2 ^ half < 2 ^ half := Nat.mod_lt w (by positivity)
      obtain ⟨hbit, hidx⟩ := lastBitPow2_spec d (w % 2 ^ half) hlo_ne hlt_lo
      rw [Nat.testBit_mod_two_pow] at hbit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
      exact ⟨hbit.2, lt_trans hidx (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self d))⟩

structure GapState where
  prev2 : Nat
  prev1 : Nat
  deriving DecidableEq

def GapInv (G : Nat) (excs : List (Nat × Nat)) (st : GapState) : Prop :=
  3 ≤ st.prev2 ∧ st.prev2 < st.prev1 ∧ P3 st.prev2 ∧ P3 st.prev1 ∧
  ∀ u, 3 ≤ u → u < st.prev2 →
    (∃ ab ∈ excs, ab.1 ≤ u ∧ u < ab.2) ∨
    ∃ r1 r2, u < r1 ∧ r1 < r2 ∧ r2 ≤ u + G ∧ P3 r1 ∧ P3 r2

lemma gapInv_init (G : Nat) (excs : List (Nat × Nat)) : GapInv G excs ⟨3, 7⟩ := by
  dsimp only [GapInv]
  refine ⟨by omega, by omega, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  intro u h1 h2
  omega

lemma gapInv_mono {G1 G2 : Nat} {excs : List (Nat × Nat)} {st : GapState}
    (hG : G1 ≤ G2) (h : GapInv G1 excs st) : GapInv G2 excs st := by
  rcases h with ⟨h3, hlt, hp2, hp1, hall⟩
  refine ⟨h3, hlt, hp2, hp1, fun u h1 h2 => ?_⟩
  rcases hall u h1 h2 with hex | ⟨r1, r2, h1', h2', h3', pr1, pr2⟩
  · exact Or.inl hex
  · exact Or.inr ⟨r1, r2, h1', h2', by omega, pr1, pr2⟩

def stepP3 (G : Nat) (excs : List (Nat × Nat)) (st : GapState) (r : Nat) : Option GapState :=
  if r ≤ st.prev1 then some st
  else if r - st.prev2 ≤ G || excs.any (fun ab => ab.1 == st.prev2 && ab.2 == st.prev1) then
    some ⟨st.prev1, r⟩
  else none

lemma stepP3_sound {G : Nat} {excs : List (Nat × Nat)} {st st' : GapState} {r : Nat}
    (hr : P3 r) (hinv : GapInv G excs st) (hstep : stepP3 G excs st r = some st') :
    GapInv G excs st' := by
  unfold stepP3 at hstep
  by_cases hle : r ≤ st.prev1
  · rw [if_pos hle] at hstep
    cases hstep
    exact hinv
  · rw [if_neg hle] at hstep
    by_cases hok : (decide (r - st.prev2 ≤ G) || excs.any (fun ab => ab.1 == st.prev2 && ab.2 == st.prev1)) = true
    · rw [if_pos hok] at hstep
      cases hstep
      rcases hinv with ⟨h3, hlt, hp2, hp1, hall⟩
      dsimp only [GapInv]
      refine ⟨by omega, by omega, hp1, hr, fun u hu1 hu2 => ?_⟩
      by_cases hlt2 : u < st.prev2
      · exact hall u hu1 hlt2
      · simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq] at hok
        rcases hok with hgap | ⟨ab, hab, h1, h2⟩
        · exact Or.inr ⟨st.prev1, r, by omega, by omega, by omega, hp1, hr⟩
        · exact Or.inl ⟨ab, hab, by omega, by omega⟩
    · rw [if_neg hok] at hstep
      cases hstep

def stepWord64 (G : Nat) (excs : List (Nat × Nat)) (base w : Nat) (st : GapState) : Option GapState :=
  if w == 0 then some st
  else
    let lo := firstBitPow2 6 w
    let hi := lastBitPow2 6 w
    match stepP3 G excs st (base + lo) with
    | none => none
    | some st1 =>
      if lo == hi then some st1
      else stepP3 G excs st1 (base + hi)

lemma stepWord64_sound {G : Nat} {excs : List (Nat × Nat)} {base w : Nat}
    {st st' : GapState}
    (hw_lt : w < 2 ^ 64)
    (hbits : ∀ i < 64, w.testBit i = true → P3 (base + i))
    (hinv : GapInv G excs st)
    (hstep : stepWord64 G excs base w st = some st') :
    GapInv G excs st' := by
  unfold stepWord64 at hstep
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    exact hinv
  · have hbeq : (w == 0) = false := beq_false_of_ne hw0
    rw [hbeq] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hlt6 : w < 2 ^ (2 ^ 6) := by simpa using hw_lt
    obtain ⟨hblo, hilo⟩ := firstBitPow2_spec 6 w hw0 hlt6
    obtain ⟨hbhi, hihi⟩ := lastBitPow2_spec 6 w hw0 hlt6
    have hplo : P3 (base + firstBitPow2 6 w) := hbits _ (by omega) hblo
    have hphi : P3 (base + lastBitPow2 6 w) := hbits _ (by omega) hbhi
    cases hs1 : stepP3 G excs st (base + firstBitPow2 6 w) with
    | none =>
      rw [hs1] at hstep
      cases hstep
    | some st1 =>
      rw [hs1] at hstep
      dsimp only at hstep
      have hinv1 := stepP3_sound hplo hinv hs1
      by_cases heq : firstBitPow2 6 w = lastBitPow2 6 w
      · simp only [heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        exact hinv1
      · have hne : (firstBitPow2 6 w == lastBitPow2 6 w) = false := beq_false_of_ne heq
        rw [hne] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        exact stepP3_sound hphi hinv1 hstep

def scanTree (G : Nat) (excs : List (Nat × Nat)) : Nat → Nat → Nat → GapState → Option GapState
  | 0, base, w, st => stepWord64 G excs base (w % 18446744073709551616) st
  | d + 1, base, w, st =>
    let half := 64 * (2 ^ d)
    match scanTree G excs d base (w % (2 ^ half)) st with
    | none => none
    | some st1 => scanTree G excs d (base + half) (w >>> half) st1

lemma scanTree_sound (G : Nat) (excs : List (Nat × Nat)) :
    ∀ (d base w : Nat) (st st' : GapState),
      (∀ i < 64 * 2 ^ d, w.testBit i = true → P3 (base + i)) →
      GapInv G excs st →
      scanTree G excs d base w st = some st' →
      GapInv G excs st'
  | 0, base, w, st, st', hbits, hinv, hscan => by
    unfold scanTree at hscan
    have h64 : (18446744073709551616 : Nat) = 2 ^ 64 := by norm_num
    refine stepWord64_sound (by rw [← h64]; exact Nat.mod_lt _ (by omega)) ?_ hinv hscan
    intro i hi hbit
    rw [h64, Nat.testBit_mod_two_pow] at hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
    exact hbits i (by simpa using hi) hbit.2
  | d + 1, base, w, st, st', hbits, hinv, hscan => by
    unfold scanTree at hscan
    dsimp only at hscan
    set half := 64 * 2 ^ d
    have hsplit : 64 * 2 ^ (d + 1) = half + half := by simp [half]; ring
    cases hs1 : scanTree G excs d base (w % 2 ^ half) st with
    | none =>
      rw [hs1] at hscan
      cases hscan
    | some st1 =>
      rw [hs1] at hscan
      have hinv1 := scanTree_sound G excs d base (w % 2 ^ half) st st1
        (fun i hi hbit => by
          rw [Nat.testBit_mod_two_pow] at hbit
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
          exact hbits i (by omega) hbit.2)
        hinv hs1
      exact scanTree_sound G excs d (base + half) (w >>> half) st1 st'
        (fun i hi hbit => by
          rw [Nat.testBit_shiftRight] at hbit
          have hsum : base + (half + i) = base + half + i := by omega
          rw [← hsum]
          exact hbits (half + i) (by omega) hbit)
        hinv1 hscan

def scanSegsD (G : Nat) (excs : List (Nat × Nat)) (d : Nat) : Nat → Nat → GapState → Option GapState
  | _, 0, st => some st
  | j, k + 1, st =>
    let lo := 2 + 16384 * j
    let mask := PrimeSieve.p3Mask lo 16384
    match scanTree G excs d lo mask st with
    | none => none
    | some st1 => scanSegsD G excs d (j + 1) k st1

def scanSegs (G : Nat) (excs : List (Nat × Nat)) (j k : Nat) (st : GapState) : Option GapState :=
  scanSegsD G excs 8 j k st

lemma scanSegsD_sound {G : Nat} {excs : List (Nat × Nat)} {d : Nat}
    (hd : 64 * 2 ^ d = 16384) :
    ∀ {j k : Nat} {st st' : GapState},
      j + k ≤ 237 →
      GapInv G excs st →
      scanSegsD G excs d j k st = some st' →
      GapInv G excs st'
  | _, 0, st, st', _, hinv, h => by
    simp only [scanSegsD, Option.some.injEq] at h
    subst h
    exact hinv
  | j, k + 1, st, st', hbound, hinv, h => by
    unfold scanSegsD at h
    dsimp only at h
    cases hs1 : scanTree G excs d (2 + 16384 * j) (PrimeSieve.p3Mask (2 + 16384 * j) 16384) st with
    | none =>
      rw [hs1] at h
      cases h
    | some st1 =>
      rw [hs1] at h
      have hinv1 := scanTree_sound G excs d (2 + 16384 * j)
        (PrimeSieve.p3Mask (2 + 16384 * j) 16384) st st1
        (fun i hi hbit => by
          have hi16 : i < 16384 := by omega
          exact (PrimeSieve.p3Mask_bit (by omega) (by omega) hi16).mp hbit)
        hinv hs1
      exact scanSegsD_sound hd (by omega) hinv1 h

lemma scanSegs_sound {G : Nat} {excs : List (Nat × Nat)} {j k : Nat} {st st' : GapState}
    (hbound : j + k ≤ 237)
    (hinv : GapInv G excs st)
    (h : scanSegs G excs j k st = some st') :
    GapInv G excs st' :=
  scanSegsD_sound (d := 8) (by decide) hbound hinv h

end TwoGap

namespace Bridge

open Finset

private lemma nextP3_add_four {q : Nat} (hq : P3 q) (hq4 : P3 (q + 4)) : nextP3 q = q + 4 := by
  unfold nextP3
  have hmem : q + 4 ∈ {r : ℕ | q < r ∧ P3 r} := ⟨by omega, hq4⟩
  have hle : sInf {r : ℕ | q < r ∧ P3 r} ≤ q + 4 := Nat.sInf_le hmem
  have hspec := Nat.sInf_mem (⟨q + 4, hmem⟩ : {r : ℕ | q < r ∧ P3 r}.Nonempty)
  have hq3 : q % 4 = 3 := hq.2
  have hr3 : (sInf {r : ℕ | q < r ∧ P3 r}) % 4 = 3 := hspec.2.2
  have hlt : q < sInf {r : ℕ | q < r ∧ P3 r} := hspec.1
  omega

lemma nextP3_ge_add_eight {p q : Nat} (hp : P3 p) (hnp4 : ¬ (p + 4).Prime)
    (hle : p ≤ q) (hq4 : P3 (q + 4)) : p + 8 ≤ nextP3 p := by
  unfold nextP3
  have hne : ({r : ℕ | p < r ∧ P3 r} : Set ℕ).Nonempty := ⟨q + 4, by omega, hq4⟩
  have hspec := Nat.sInf_mem hne
  have hp3 : p % 4 = 3 := hp.2
  have hr3 : (sInf {r : ℕ | p < r ∧ P3 r}) % 4 = 3 := hspec.2.2
  have hlt : p < sInf {r : ℕ | p < r ∧ P3 r} := hspec.1
  by_contra hlt8
  have heq : sInf {r : ℕ | p < r ∧ P3 r} = p + 4 := by omega
  rw [heq] at hspec
  exact hnp4 hspec.2.1

private lemma card_Ioo_filter_P3 {a b : Nat} (ha : 2 ≤ a + 1) (hb : b ≤ 3883010)
    (hab : a + 1 ≤ b) (hlen : b - (a + 1) ≤ 256) :
    ((Finset.Ioo a b).filter P3).card =
      Pop.popPow2 5 (PrimeSieve.p3Mask (a + 1) (b - (a + 1))) := by
  rw [Pop.popPow2_eq]
  have h256 : 8 * 2 ^ 5 = 256 := by decide
  rw [h256]
  set lo := a + 1
  set len := b - lo
  have hsplit :
      ∑ i ∈ range 256, ((PrimeSieve.p3Mask lo len).testBit i).toNat =
        ∑ i ∈ range len, ((PrimeSieve.p3Mask lo len).testBit i).toNat := by
    rw [← sum_filter_add_sum_filter_not (s := range 256) (p := fun i => i < len)]
    have h1 : (range 256).filter (fun i => i < len) = range len := by
      ext i; simp only [mem_filter, mem_range]; omega
    have h2 : ∑ i ∈ (range 256).filter (fun i => ¬ i < len),
        ((PrimeSieve.p3Mask lo len).testBit i).toNat = 0 := by
      apply sum_eq_zero; intro i hi
      have hge : len ≤ i := by have := (mem_filter.mp hi).2; omega
      simp [PrimeSieve.p3Mask_bit_false_of_ge hge]
    rw [h1, h2, add_zero]
  rw [hsplit]
  have hsum_card :
      ∑ i ∈ range len, ((PrimeSieve.p3Mask lo len).testBit i).toNat =
        ((range len).filter (fun i => P3 (lo + i))).card := by
    rw [Finset.card_filter]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hbit := PrimeSieve.p3Mask_bit ha (by omega) hi'
    by_cases hp : P3 (lo + i)
    · simp [hbit.mpr hp, hp]
    · have hf : (PrimeSieve.p3Mask lo len).testBit i = false :=
        Bool.eq_false_iff.mpr fun ht => hp (hbit.mp ht)
      simp [hf, hp]
  rw [hsum_card]
  symm
  refine Finset.card_bij (fun i _ => lo + i) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    simp only [mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro i1 _ i2 _ heq; omega
  · intro x hx
    simp only [mem_filter, Finset.mem_Ioo] at hx
    refine ⟨x - lo, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    exact ⟨by omega, by rw [show lo + (x - lo) = x by omega]; exact hx.2⟩

def checkWitness (n q : Nat) : Bool :=
  2 ≤ n && n ≤ 50 && 3 ≤ q && (q + 4) * n ≤ 3883010 &&
  (PrimeSieve.p3Mask q 5).testBit 0 &&
  (PrimeSieve.p3Mask q 5).testBit 4 &&
  Pop.popPow2 5 (PrimeSieve.p3Mask (q * n + 1) (4 * n - 1)) == 1

def ValidWitness (n q : Nat) : Prop :=
  P3 q ∧ P3 (q + 4) ∧ a n ≤ q ∧ P3 (a n) ∧
    ((Finset.Ioo (a n * n) (nextP3 (a n) * n)).filter P3).card = 1

lemma checkWitness_sound {n q : Nat} (h : checkWitness n q = true) : ValidWitness n q := by
  unfold checkWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
  rcases h with ⟨hn2, hn50, hq3, hbound, hq0, hq4, hpop⟩
  have hq4_le : q + 5 ≤ (q + 4) * n := by
    have : (q + 4) * 2 ≤ (q + 4) * n := Nat.mul_le_mul_left (q + 4) hn2
    omega
  have hq : P3 q := by
    have hb := (PrimeSieve.p3Mask_bit (lo := q) (len := 5) (i := 0) (by omega) (by omega) (by omega)).mp hq0
    simpa using hb
  have hq4' : P3 (q + 4) :=
    (PrimeSieve.p3Mask_bit (lo := q) (len := 5) (i := 4) (by omega) (by omega) (by omega)).mp hq4
  have hnext : nextP3 q = q + 4 := nextP3_add_four hq hq4'
  have hcard : ((Finset.Ioo (q * n) (nextP3 q * n)).filter P3).card = 1 := by
    rw [hnext]
    have hqn_eq : (q + 4) * n = q * n + 4 * n := by ring
    have hdiff : (q + 4) * n - (q * n + 1) = 4 * n - 1 := by omega
    have hqn2 : 2 ≤ q * n + 1 := by
      have : 1 ≤ q * n := Nat.mul_pos (by omega) (by omega)
      omega
    have hc := card_Ioo_filter_P3 (a := q * n) (b := (q + 4) * n)
      hqn2 hbound (by omega) (by omega)
    rw [hdiff, hpop] at hc
    exact hc
  set S : Set ℕ := {r : ℕ | P3 r ∧ ((Finset.Ioo (r * n) (nextP3 r * n)).filter P3).card = 1}
  have hqS : q ∈ S := ⟨hq, hcard⟩
  have ha_le : a n ≤ q := Nat.sInf_le hqS
  have ha_mem : a n ∈ S := Nat.sInf_mem ⟨q, hqS⟩
  exact ⟨hq, hq4', ha_le, ha_mem.1, ha_mem.2⟩

private lemma contra_of_two_P3 {n p r1 r2 : Nat}
    (hcard : ((Finset.Ioo (p * n) (nextP3 p * n)).filter P3).card = 1)
    (h1 : p * n < r1) (h12 : r1 < r2) (h2 : r2 < nextP3 p * n)
    (hr1 : P3 r1) (hr2 : P3 r2) : False := by
  have hm1 : r1 ∈ (Finset.Ioo (p * n) (nextP3 p * n)).filter P3 := by
    simp only [mem_filter, Finset.mem_Ioo]
    exact ⟨⟨h1, by omega⟩, hr1⟩
  have hm2 : r2 ∈ (Finset.Ioo (p * n) (nextP3 p * n)).filter P3 := by
    simp only [mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, h2⟩, hr2⟩
  have hsub : ({r1, r2} : Finset ℕ) ⊆ (Finset.Ioo (p * n) (nextP3 p * n)).filter P3 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2le : 2 ≤ ((Finset.Ioo (p * n) (nextP3 p * n)).filter P3).card := by
    have hpair : ({r1, r2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    rw [← hpair]
    exact Finset.card_le_card hsub
  omega

lemma prove_from_gap {n q G : Nat} {st : TwoGap.GapState}
    (hG : G < 8 * n) (hbound : q * n < st.prev2)
    (hv : ValidWitness n q) (hgap : TwoGap.GapInv G [] st) :
    (a n).Prime ∧ (a n + 4).Prime := by
  rcases hv with ⟨_, hq4, hale, haP3, hcard⟩
  refine ⟨haP3.1, ?_⟩
  by_contra hnp4
  have hnext : a n + 8 ≤ nextP3 (a n) := nextP3_ge_add_eight haP3 hnp4 hale hq4
  have ha3 : 3 ≤ a n := by have := haP3.1.two_le; have := haP3.2; omega
  have hn1 : 1 ≤ n := by omega
  have han3 : 3 ≤ a n * n := Nat.le_trans ha3 (Nat.le_mul_of_pos_right _ hn1)
  have han_lt : a n * n < st.prev2 := by
    have : a n * n ≤ q * n := Nat.mul_le_mul_right n hale
    omega
  rcases hgap.2.2.2.2 (a n * n) han3 han_lt with ⟨ab, hab, _⟩ | ⟨r1, r2, h1, h12, h2, hr1, hr2⟩
  · cases hab
  · have hupper : r2 < nextP3 (a n) * n := by
      have : (a n + 8) * n ≤ nextP3 (a n) * n := Nat.mul_le_mul_right n hnext
      nlinarith
    exact contra_of_two_P3 hcard h1 h12 hupper hr1 hr2

lemma prove_from_small {n q : Nat}
    (hv : ValidWitness n q)
    (hno : ∀ p, p < q → P3 p → ¬ (p + 4).Prime →
      ∃ r1 r2, p * n < r1 ∧ r1 < r2 ∧ r2 < nextP3 p * n ∧ P3 r1 ∧ P3 r2) :
    (a n).Prime ∧ (a n + 4).Prime := by
  rcases hv with ⟨_, hq4, hale, haP3, hcard⟩
  refine ⟨haP3.1, ?_⟩
  by_contra hnp4
  have hlt : a n < q := by
    rcases Nat.eq_or_lt_of_le hale with heq | hlt
    · rw [heq] at hnp4
      exact absurd hq4.1 hnp4
    · exact hlt
  obtain ⟨r1, r2, h1, h12, h2, hr1, hr2⟩ := hno (a n) hlt haP3 hnp4
  exact contra_of_two_P3 hcard h1 h12 h2 hr1 hr2

lemma prove_from_med {n q G : Nat} {excs : List (Nat × Nat)} {st : TwoGap.GapState}
    (hG : G < 8 * n) (hbound : q * n < st.prev2)
    (hv : ValidWitness n q)
    (hgap : TwoGap.GapInv G excs st)
    (hExcs : ∀ ab ∈ excs, ∀ p, p < q → ab.1 ≤ p * n → p * n < ab.2 →
      P3 p → ¬ (p + 4).Prime →
      ∃ r1 r2, p * n < r1 ∧ r1 < r2 ∧ r2 < nextP3 p * n ∧ P3 r1 ∧ P3 r2) :
    (a n).Prime ∧ (a n + 4).Prime := by
  rcases hv with ⟨_, hq4, hale, haP3, hcard⟩
  refine ⟨haP3.1, ?_⟩
  by_contra hnp4
  have hlt : a n < q := by
    rcases Nat.eq_or_lt_of_le hale with heq | hlt
    · rw [heq] at hnp4
      exact absurd hq4.1 hnp4
    · exact hlt
  have hnext : a n + 8 ≤ nextP3 (a n) := nextP3_ge_add_eight haP3 hnp4 hale hq4
  have ha3 : 3 ≤ a n := by have := haP3.1.two_le; have := haP3.2; omega
  have hn1 : 1 ≤ n := by omega
  have han3 : 3 ≤ a n * n := Nat.le_trans ha3 (Nat.le_mul_of_pos_right _ hn1)
  have han_lt : a n * n < st.prev2 := by
    have : a n * n ≤ q * n := Nat.mul_le_mul_right n hale
    omega
  rcases hgap.2.2.2.2 (a n * n) han3 han_lt with ⟨ab, hab, h1, h2⟩ | ⟨r1, r2, h1, h12, h2, hr1, hr2⟩
  · obtain ⟨r1, r2, hr1', hr12', hr2', hp1, hp2⟩ := hExcs ab hab (a n) hlt h1 h2 haP3 hnp4
    exact contra_of_two_P3 hcard hr1' hr12' hr2' hp1 hp2
  · have hupper : r2 < nextP3 (a n) * n := by
      have : (a n + 8) * n ≤ nextP3 (a n) * n := Nat.mul_le_mul_right n hnext
      nlinarith
    exact contra_of_two_P3 hcard h1 h12 hupper hr1 hr2

end Bridge

namespace SmallCheck

private def mask0 : Nat := PrimeSieve.p3Mask 2 16384

private def findNextOff (m : Nat) : Nat → Nat → Nat
  | 0, r => r
  | fuel + 1, r =>
    if m.testBit (r - 2) then r
    else findNextOff m fuel (r + 4)

private lemma findNextOff_le_nextP3 :
    ∀ (fuel r p : Nat),
      p < r → r % 4 = 3 → p % 4 = 3 → r + 4 * fuel < 16386 →
      ({z : ℕ | p < z ∧ P3 z} : Set ℕ).Nonempty →
      (∀ x, p < x → x < r → ¬ P3 x) →
      findNextOff mask0 fuel r ≤ nextP3 p
  | 0, r, p, _, _, _, _, hne, hnone => by
    unfold findNextOff
    have hspec := Nat.sInf_mem hne
    by_contra hlt
    exact hnone (nextP3 p) hspec.1 (by omega) hspec.2
  | fuel + 1, r, p, hpr, hr3, hp3, hbound, hne, hnone => by
    unfold findNextOff
    by_cases hbit : mask0.testBit (r - 2) = true
    · rw [if_pos hbit]
      have hrp : P3 r := by
        have h := (PrimeSieve.p3Mask_bit (lo := 2) (len := 16384) (i := r - 2) (by omega) (by omega) (by omega)).mp hbit
        rwa [show 2 + (r - 2) = r by omega] at h
      have hne : ({z : ℕ | p < z ∧ P3 z} : Set ℕ).Nonempty := ⟨r, hpr, hrp⟩
      have hspec := Nat.sInf_mem hne
      by_contra hlt
      exact hnone (nextP3 p) hspec.1 (by omega) hspec.2
    · rw [if_neg hbit]
      have hnr : ¬ P3 r := by
        intro hrp
        apply hbit
        have h := (PrimeSieve.p3Mask_bit (lo := 2) (len := 16384) (i := r - 2) (by omega) (by omega) (by omega)).mpr
          (by rwa [show 2 + (r - 2) = r by omega])
        exact h
      refine findNextOff_le_nextP3 fuel (r + 4) p (by omega) (by omega) hp3 (by omega) hne ?_
      intro x h1 h2 hx
      by_cases hxr : x < r
      · exact hnone x h1 hxr hx
      · have hx3 : x % 4 = 3 := hx.2
        have : x = r := by omega
        subst this
        exact hnr hx

private def hasTwoBits (m : Nat) : Nat → Nat → Nat → Bool
  | 0, _, found => 2 ≤ found
  | len + 1, pos, found =>
    if 2 ≤ found then true
    else
      let found' := if m.testBit pos then found + 1 else found
      hasTwoBits m len (pos + 1) found'

private lemma hasTwoBits_sound :
    ∀ (len pos : Nat),
      pos + len ≤ 16384 →
      hasTwoBits mask0 len pos 0 = true →
      ∃ r1 r2, 2 + pos ≤ r1 ∧ r1 < r2 ∧ r2 < 2 + pos + len ∧ P3 r1 ∧ P3 r2 := by
  have aux : ∀ (len pos found : Nat),
      pos + len ≤ 16384 →
      hasTwoBits mask0 len pos found = true →
      (found ≥ 2) ∨
      (found = 1 ∧ ∃ r, 2 + pos ≤ r ∧ r < 2 + pos + len ∧ P3 r) ∨
      (∃ r1 r2, 2 + pos ≤ r1 ∧ r1 < r2 ∧ r2 < 2 + pos + len ∧ P3 r1 ∧ P3 r2) := by
    intro len
    induction len with
    | zero =>
      intro pos found _ h
      simp only [hasTwoBits, decide_eq_true_eq] at h
      exact Or.inl h
    | succ len ih =>
      intro pos found hbound h
      unfold hasTwoBits at h
      by_cases h2 : 2 ≤ found
      · exact Or.inl h2
      · rw [if_neg h2] at h
        dsimp only at h
        by_cases hbit : mask0.testBit pos = true
        · rw [if_pos hbit] at h
          have hp : P3 (2 + pos) :=
            (PrimeSieve.p3Mask_bit (lo := 2) (len := 16384) (i := pos) (by omega) (by omega) (by omega)).mp hbit
          rcases ih (pos + 1) (found + 1) (by omega) h with hf2 | ⟨hf1, r, hr1, hr2, hpr⟩ | ⟨r1, r2, hr1, h12, hr2, hp1, hp2⟩
          · rcases Nat.eq_zero_or_pos found with rfl | hpos
            · omega
            · exact Or.inr (Or.inl ⟨by omega, 2 + pos, by omega, by omega, hp⟩)
          · exact Or.inr (Or.inr ⟨2 + pos, r, by omega, by omega, by omega, hp, hpr⟩)
          · exact Or.inr (Or.inr ⟨r1, r2, by omega, h12, by omega, hp1, hp2⟩)
        · rw [if_neg hbit] at h
          rcases ih (pos + 1) found (by omega) h with hf2 | ⟨hf1, r, hr1, hr2, hpr⟩ | ⟨r1, r2, hr1, h12, hr2, hp1, hp2⟩
          · exact Or.inl hf2
          · exact Or.inr (Or.inl ⟨hf1, r, by omega, by omega, hpr⟩)
          · exact Or.inr (Or.inr ⟨r1, r2, by omega, h12, by omega, hp1, hp2⟩)
  intro len pos hbound h
  rcases aux len pos 0 hbound h with h0 | ⟨h1, _⟩ | h2
  · omega
  · omega
  · exact h2

private def checkSmallP (n p : Nat) : Bool :=
  if p < 3 || p % 4 != 3 || !(mask0.testBit (p - 2)) || mask0.testBit (p + 2) then true
  else
    let r := findNextOff mask0 20 (p + 8)
    r + 80 < 16386 && r * n < 16386 && p * n + 1 < r * n &&
    hasTwoBits mask0 (r * n - (p * n + 1)) (p * n - 1) 0

private def checkSmallRange (n : Nat) : Nat → Bool
  | 0 => true
  | q + 1 => checkSmallP n q && checkSmallRange n q

private lemma checkSmallP_sound {n p q : Nat} (hpq : p < q) (hq : q < 1000) (hn : 2 ≤ n)
    (hq4 : P3 (q + 4)) (hp : P3 p) (hnp4 : ¬ (p + 4).Prime)
    (h : checkSmallP n p = true) :
    ∃ r1 r2, p * n < r1 ∧ r1 < r2 ∧ r2 < nextP3 p * n ∧ P3 r1 ∧ P3 r2 := by
  unfold checkSmallP at h
  have hp3 : 3 ≤ p := by have := hp.1.two_le; have := hp.2; omega
  have hbitp : mask0.testBit (p - 2) = true := by
    have hb := (PrimeSieve.p3Mask_bit (lo := 2) (len := 16384) (i := p - 2) (by omega) (by omega) (by omega)).mpr
      (by rwa [show 2 + (p - 2) = p by omega])
    exact hb
  have hbitp4 : mask0.testBit (p + 2) = false := by
    unfold mask0
    rw [Bool.eq_false_iff, ne_eq, PrimeSieve.p3Mask_bit (lo := 2) (len := 16384) (i := p + 2) (by omega) (by omega) (by omega)]
    intro h4
    exact hnp4 (by simpa [show 2 + (p + 2) = p + 4 by omega] using h4.1)
  have hcond : (decide (p < 3) || (p % 4 != 3) || !mask0.testBit (p - 2) || mask0.testBit (p + 2)) = false := by
    simp [show ¬ (p < 3) by omega, hp.2, hbitp, hbitp4]
  rw [hcond] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨hrbound, hrn, hlt, htwo⟩
  set r := findNextOff mask0 20 (p + 8)
  have hr_le : r ≤ nextP3 p := by
    refine findNextOff_le_nextP3 20 (p + 8) p (by omega) (by have := hp.2; omega) hp.2 (by omega) ⟨q + 4, by omega, hq4⟩ ?_
    intro x h1 h2 hx
    have hx3 : x % 4 = 3 := hx.2
    have hpmod : p % 4 = 3 := hp.2
    have : x = p + 4 := by omega
    subst this
    exact hnp4 hx.1
  have hpn1 : 1 ≤ p * n := Nat.mul_pos (by omega) (by omega)
  obtain ⟨r1, r2, h1, h12, h2, hr1, hr2⟩ := hasTwoBits_sound (r * n - (p * n + 1)) (p * n - 1) (by omega) htwo
  have h2_eq : 2 + (p * n - 1) + (r * n - (p * n + 1)) = r * n := by omega
  rw [h2_eq] at h2
  have hrn_le : r * n ≤ nextP3 p * n := Nat.mul_le_mul_right n hr_le
  exact ⟨r1, r2, by omega, h12, by omega, hr1, hr2⟩

private lemma checkSmallRange_sound {n : Nat} :
    ∀ q, q < 1000 → 2 ≤ n → P3 (q + 4) → checkSmallRange n q = true →
      ∀ p < q, P3 p → ¬ (p + 4).Prime →
        ∃ r1 r2, p * n < r1 ∧ r1 < r2 ∧ r2 < nextP3 p * n ∧ P3 r1 ∧ P3 r2
  | 0, _, _, _, _, p, hp, _, _ => by omega
  | q + 1, hq, hn, hq4, h, p, hp, hpp, hnp4 => by
    simp only [checkSmallRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
    · have : ∀ k, checkSmallRange n k = true → ∀ x < k, checkSmallP n x = true := by
        intro k
        induction k with
        | zero => intro _ x hx; omega
        | succ k ihk =>
          intro hk x hx
          simp only [checkSmallRange, Bool.and_eq_true] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hxk | rfl
          · exact ihk hk.2 x hxk
          · exact hk.1
      exact checkSmallP_sound (q := q + 1) (by omega) hq hn hq4 hpp hnp4 (this q h.2 p hlt)
    · rw [← heq] at h
      exact checkSmallP_sound (q := q + 1) (by omega) hq hn hq4 hpp hnp4 h.1

def small15List : List (Nat × Nat) := [(2, 7), (3, 67), (4, 43), (5, 67), (6, 67), (8, 883), (9, 43), (10, 643), (11, 379), (12, 739), (13, 103), (14, 463), (15, 643), (16, 487), (17, 883)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def hSmall15 : PLift (small15List.all (fun nq => nq.2 < 1000 && 2 ≤ nq.1 && checkSmallRange nq.1 nq.2) = true) :=
  ⟨by decide +kernel⟩

theorem small15_sound (nq : Nat × Nat) (hmem : nq ∈ small15List) (hq4 : P3 (nq.2 + 4)) :
    ∀ p < nq.2, P3 p → ¬ (p + 4).Prime →
      ∃ r1 r2, p * nq.1 < r1 ∧ r1 < r2 ∧ r2 < nextP3 p * nq.1 ∧ P3 r1 ∧ P3 r2 := by
  have hall := (List.all_eq_true.mp hSmall15.down) nq hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hall
  exact checkSmallRange_sound nq.2 hall.1 hall.2.1 hq4 hall.2.2

end SmallCheck

namespace MedCheck

def bad143 : List (Nat × Nat) := [(24203, 24251), (31391, 31511), (44383, 44483), (46867, 46919), (46919, 47051), (52363, 52391), (52391, 52511), (59207, 59263), (63863, 63907), (63907, 64007), (69539, 69623), (73091, 73127), (75787, 75883), (77003, 77047), (79699, 79811), (83023, 83071), (83071, 83203), (88019, 88079), (88079, 88211), (100547, 100591), (107351, 107467), (109663, 109751), (113383, 113467), (142427, 142543), (143239, 143291), (147863, 147919), (147919, 148063), (152899, 152959), (153763, 153871), (155851, 155891), (158071, 158143), (162143, 162251), (165059, 165103), (165103, 165203), (174091, 174143), (175067, 175103), (175103, 175211), (178643, 178691), (184291, 184351), (188011, 188107), (188179, 188291), (190063, 190147), (190891, 190979), (191299, 191339), (198659, 198719), (200231, 200323), (200483, 200579), (203011, 203051), (203051, 203183), (206923, 206951), (206951, 207079), (212227, 212243), (212243, 212383), (212683, 212791), (223507, 223547), (227743, 227827), (227951, 228023), (229027, 229123), (233423, 233551), (235243, 235307), (245963, 246011), (251983, 252079), (252463, 252559), (255259, 255371), (262819, 262883), (262883, 263023), (265891, 265987), (266947, 266999), (273359, 273367), (273367, 273503), (273551, 273643), (274243, 274283), (279211, 279311), (283303, 283403), (283831, 283859), (283859, 283979), (285287, 285343), (285827, 285871), (286199, 286243), (286243, 286367), (288007, 288023), (288023, 288179), (292483, 292531), (292879, 292979)]

def med5List : List (Nat × Nat) := [(18, 1303), (19, 3847), (21, 13963), (23, 8863), (25, 8167)]

def medHits : List (Nat × Nat × Nat × Nat × Nat) := [(19, 2339, 8, 44483, 44491), (19, 2467, 12, 46919, 47051), (19, 3119, 8, 59263, 59351), (21, 1499, 8, 31511, 31531), (21, 7043, 8, 147919, 148063), (21, 7283, 8, 152947, 152959), (21, 8291, 8, 174143, 174259), (21, 8963, 8, 188291, 188299), (21, 9091, 8, 190979, 191027), (21, 9539, 8, 200323, 200351), (21, 9551, 8, 200579, 200587), (21, 9859, 8, 207079, 207127), (21, 10111, 8, 212383, 212411), (21, 10847, 8, 227827, 227947), (21, 11119, 8, 233551, 233591), (23, 1367, 8, 31511, 31531), (23, 1931, 8, 44483, 44491), (23, 2039, 8, 46919, 47051), (23, 3299, 8, 75883, 75931), (23, 3467, 8, 79811, 79823), (23, 4931, 8, 113467, 113539), (23, 8707, 8, 200323, 200351), (23, 8719, 8, 200579, 200587), (23, 8831, 8, 203183, 203207), (25, 1259, 8, 31511, 31531), (25, 1879, 8, 47051, 47059), (25, 2099, 8, 52511, 52543), (25, 3191, 8, 79811, 79823), (25, 3323, 8, 83203, 83207), (25, 3527, 8, 88211, 88223), (25, 6151, 8, 153871, 153887), (25, 6323, 8, 158143, 158227), (25, 6607, 8, 165203, 165211), (25, 7523, 8, 188107, 188143), (25, 8011, 8, 200323, 200351), (25, 8123, 8, 203183, 203207)]

private def mask0 : Nat := PrimeSieve.p3Mask 2 16384

private def checkHit (n p ks r1 r2 : Nat) : Bool :=
  (ks == 8 || (ks == 12 && !(mask0.testBit (p + 6)))) &&
  p * n < r1 && r1 < r2 && r2 < (p + ks) * n &&
  2 ≤ r1 && r1 + 1 ≤ 3883010 && 2 ≤ r2 && r2 + 1 ≤ 3883010 &&
  (PrimeSieve.p3Mask r1 1).testBit 0 &&
  (PrimeSieve.p3Mask r2 1).testBit 0

private lemma checkHit_sound {n p q ks r1 r2 : Nat}
    (hp : P3 p) (hnp4 : ¬ (p + 4).Prime) (hpq : p < q) (hq4 : P3 (q + 4)) (hp16 : p + 8 < 16386)
    (h : checkHit n p ks r1 r2 = true) :
    p * n < r1 ∧ r1 < r2 ∧ r2 < nextP3 p * n ∧ P3 r1 ∧ P3 r2 := by
  unfold checkHit at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', and_assoc] at h
  rcases h with ⟨hks, h1, h12, h2, hr1_lo, hr1_hi, hr2_lo, hr2_hi, hbr1, hbr2⟩
  have hpr1 : P3 r1 := by
    have := (PrimeSieve.p3Mask_bit (lo := r1) (len := 1) (i := 0) hr1_lo hr1_hi (by omega)).mp hbr1
    simpa using this
  have hpr2 : P3 r2 := by
    have := (PrimeSieve.p3Mask_bit (lo := r2) (len := 1) (i := 0) hr2_lo hr2_hi (by omega)).mp hbr2
    simpa using this
  have hnext_ge : p + ks ≤ nextP3 p := by
    have hge8 : p + 8 ≤ nextP3 p := Bridge.nextP3_ge_add_eight hp hnp4 (le_of_lt hpq) hq4
    rcases hks with rfl | ⟨rfl, hnot8⟩
    · exact hge8
    · have hnp8 : ¬ P3 (p + 8) := by
        intro hp8
        have hb : mask0.testBit (p + 6) = true :=
          (PrimeSieve.p3Mask_bit (lo := 2) (len := 16384) (i := p + 6) (by omega) (by omega) (by omega)).mpr
            (by rwa [show 2 + (p + 6) = p + 8 by omega])
        rw [hb] at hnot8
        cases hnot8
      have hne : ({r : ℕ | p < r ∧ P3 r} : Set ℕ).Nonempty := ⟨q + 4, by omega, hq4⟩
      have hspec := Nat.sInf_mem hne
      have hp3 : p % 4 = 3 := hp.2
      have hr3 : (nextP3 p) % 4 = 3 := hspec.2.2
      by_contra hlt12
      have heq : nextP3 p = p + 8 := by omega
      rw [← heq] at hnp8
      exact hnp8 hspec.2
  have hmul : (p + ks) * n ≤ nextP3 p * n := Nat.mul_le_mul_right n hnext_ge
  exact ⟨h1, h12, by omega, hpr1, hpr2⟩

private def checkWindowP (n q a b : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, p =>
    (if p * n < a || b ≤ p * n || q ≤ p || p < 3 || p % 4 != 3 || !(mask0.testBit (p - 2)) || mask0.testBit (p + 2) then true
     else medHits.any (fun t => t.1 == n && t.2.1 == p && checkHit n p t.2.2.1 t.2.2.2.1 t.2.2.2.2)) &&
    checkWindowP n q a b fuel (p + 1)

private lemma checkWindowP_sound {n q a b : Nat} (hq : q < 16370) (hq4 : P3 (q + 4)) :
    ∀ (fuel p0 : Nat),
      checkWindowP n q a b fuel p0 = true →
      ∀ p, p0 ≤ p → p < p0 + fuel → a ≤ p * n → p * n < b → p < q → P3 p → ¬ (p + 4).Prime →
        ∃ r1 r2, p * n < r1 ∧ r1 < r2 ∧ r2 < nextP3 p * n ∧ P3 r1 ∧ P3 r2
  | 0, _, _, _, h1, h2, _, _, _, _, _ => by omega
  | fuel + 1, p0, h, p, h1, h2, ha, hb, hpq, hp, hnp4 => by
    simp only [checkWindowP, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with heq | hlt
    · subst heq
      have hp3 : 3 ≤ p0 := by have := hp.1.two_le; have := hp.2; omega
      have hbitp : mask0.testBit (p0 - 2) = true :=
        (PrimeSieve.p3Mask_bit (lo := 2) (len := 16384) (i := p0 - 2) (by omega) (by omega) (by omega)).mpr
          (by rwa [show 2 + (p0 - 2) = p0 by omega])
      have hbitp4 : mask0.testBit (p0 + 2) = false := by
        unfold mask0
        rw [Bool.eq_false_iff, ne_eq, PrimeSieve.p3Mask_bit (lo := 2) (len := 16384) (i := p0 + 2) (by omega) (by omega) (by omega)]
        intro h4
        exact hnp4 (by simpa [show 2 + (p0 + 2) = p0 + 4 by omega] using h4.1)
      have hcond : (decide (p0 * n < a) || decide (b ≤ p0 * n) || decide (q ≤ p0) || decide (p0 < 3) || (p0 % 4 != 3) || !mask0.testBit (p0 - 2) || mask0.testBit (p0 + 2)) = false := by
        simp [show ¬ (p0 * n < a) by omega, show ¬ (b ≤ p0 * n) by omega,
          show ¬ (q ≤ p0) by omega, show ¬ (p0 < 3) by omega, hp.2, hbitp, hbitp4]
      have h1' := h.1
      rw [hcond] at h1'
      simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        and_assoc] at h1'
      rcases h1' with ⟨⟨n', p', ks, r1, r2⟩, _, rfl, rfl, hchk⟩
      exact ⟨r1, r2, checkHit_sound hp hnp4 hpq hq4 (by omega) hchk⟩
    · exact checkWindowP_sound hq hq4 fuel (p0 + 1) h.2 p (by omega) (by omega) ha hb hpq hp hnp4

private def checkMedOne (n q : Nat) : Bool :=
  0 < n && q < 16370 &&
  bad143.all (fun ab =>
    let p0 := ab.1 / n
    let p1 := ab.2 / n + 1
    checkWindowP n q ab.1 ab.2 (p1 - p0) p0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def hMed5 : PLift (med5List.all (fun nq => checkMedOne nq.1 nq.2) = true) :=
  ⟨by decide +kernel⟩

theorem med5_sound (nq : Nat × Nat) (hmem : nq ∈ med5List) (hq4 : P3 (nq.2 + 4)) :
    ∀ ab ∈ bad143, ∀ p, p < nq.2 → ab.1 ≤ p * nq.1 → p * nq.1 < ab.2 →
      P3 p → ¬ (p + 4).Prime →
      ∃ r1 r2, p * nq.1 < r1 ∧ r1 < r2 ∧ r2 < nextP3 p * nq.1 ∧ P3 r1 ∧ P3 r2 := by
  have hall := (List.all_eq_true.mp hMed5.down) nq hmem
  unfold checkMedOne at hall
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hall
  rcases hall with ⟨hnpos, hqlt, hbad⟩
  intro ab hab p hpq h1 h2 hp hnp4
  have hwin := hbad ab hab
  have hp0 : ab.1 / nq.1 ≤ p := Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
  have hp1 : p < ab.2 / nq.1 + 1 := by
    have : p ≤ ab.2 / nq.1 := Nat.le_div_iff_mul_le hnpos |>.mpr (by omega)
    omega
  have hdiv_le : ab.1 / nq.1 ≤ ab.2 / nq.1 := Nat.div_le_div_right (by omega)
  exact checkWindowP_sound hqlt hq4 (ab.2 / nq.1 + 1 - ab.1 / nq.1) (ab.1 / nq.1) hwin p hp0 (by omega) h1 h2 hpq hp hnp4

end MedCheck

namespace Certificate

private def all48List : List (Nat × Nat) := [(2, 7), (3, 67), (4, 43), (5, 67), (6, 67), (8, 883), (9, 43), (10, 643), (11, 379), (12, 739), (13, 103), (14, 463), (15, 643), (16, 487), (17, 883), (18, 1303), (19, 3847), (20, 1447), (21, 13963), (22, 1087), (23, 8863), (24, 1999), (25, 8167), (26, 7687), (27, 8443), (28, 2707), (29, 2203), (30, 11083), (31, 3463), (32, 7687), (33, 31387), (34, 8419), (35, 15919), (36, 12979), (37, 10099), (38, 26683), (39, 22027), (40, 46687), (41, 79687), (42, 15439), (43, 65839), (44, 46723), (45, 44683), (46, 14887), (47, 58963), (48, 13879), (49, 26947), (50, 77587)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def hAll48 : PLift (all48List.all (fun nq => Bridge.checkWitness nq.1 nq.2) = true) :=
  ⟨by decide +kernel⟩

private theorem hEx (nq : Nat × Nat) (hmem : nq ∈ all48List) : Bridge.ValidWitness nq.1 nq.2 :=
  Bridge.checkWitness_sound ((List.all_eq_true.mp hAll48.down) nq hmem)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def medGapB0 : PLift (TwoGap.scanSegs 143 MedCheck.bad143 0 9 ⟨3, 7⟩ = some ⟨147419, 147451⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def medGapB1 : PLift (TwoGap.scanSegs 143 MedCheck.bad143 9 9 ⟨147419, 147451⟩ = some ⟨294859, 294911⟩) :=
  ⟨by decide +kernel⟩

private theorem hMedGap : TwoGap.GapInv 143 MedCheck.bad143 ⟨294859, 294911⟩ := by
  have h0 := TwoGap.scanSegs_sound (by omega) (TwoGap.gapInv_init 143 MedCheck.bad143) medGapB0.down
  exact TwoGap.scanSegs_sound (by omega) h0 medGapB1.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB0 : PLift (TwoGap.scanSegs 156 [] 0 2 ⟨3, 7⟩ = some ⟨32707, 32719⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB1 : PLift (TwoGap.scanSegs 184 [] 2 3 ⟨32707, 32719⟩ = some ⟨81883, 81919⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB2 : PLift (TwoGap.scanSegs 200 [] 5 8 ⟨81883, 81919⟩ = some ⟨212923, 212987⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB3 : PLift (TwoGap.scanSegs 204 [] 13 8 ⟨212923, 212987⟩ = some ⟨343963, 344039⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB4 : PLift (TwoGap.scanSegs 248 [] 21 11 ⟨343963, 344039⟩ = some ⟨524231, 524287⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB5 : PLift (TwoGap.scanSegs 248 [] 32 11 ⟨524231, 524287⟩ = some ⟨704447, 704507⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB6 : PLift (TwoGap.scanSegs 248 [] 43 11 ⟨704447, 704507⟩ = some ⟨884651, 884699⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB7 : PLift (TwoGap.scanSegs 248 [] 54 11 ⟨884651, 884699⟩ = some ⟨1064911, 1064951⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB8 : PLift (TwoGap.scanSegs 248 [] 65 11 ⟨1064911, 1064951⟩ = some ⟨1245067, 1245103⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB9 : PLift (TwoGap.scanSegs 248 [] 76 10 ⟨1245067, 1245103⟩ = some ⟨1408963, 1408999⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB10 : PLift (TwoGap.scanSegs 280 [] 86 11 ⟨1408963, 1408999⟩ = some ⟨1589207, 1589239⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB11 : PLift (TwoGap.scanSegs 280 [] 97 11 ⟨1589207, 1589239⟩ = some ⟨1769423, 1769431⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB12 : PLift (TwoGap.scanSegs 280 [] 108 11 ⟨1769423, 1769431⟩ = some ⟨1949627, 1949639⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB13 : PLift (TwoGap.scanSegs 280 [] 119 11 ⟨1949627, 1949639⟩ = some ⟨2129867, 2129903⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB14 : PLift (TwoGap.scanSegs 280 [] 130 10 ⟨2129867, 2129903⟩ = some ⟨2293703, 2293751⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB15 : PLift (TwoGap.scanSegs 280 [] 140 10 ⟨2293703, 2293751⟩ = some ⟨2457487, 2457563⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB16 : PLift (TwoGap.scanSegs 296 [] 150 10 ⟨2457487, 2457563⟩ = some ⟨2621387, 2621431⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB17 : PLift (TwoGap.scanSegs 296 [] 160 10 ⟨2621387, 2621431⟩ = some ⟨2785207, 2785219⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB18 : PLift (TwoGap.scanSegs 296 [] 170 10 ⟨2785207, 2785219⟩ = some ⟨2949059, 2949119⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB19 : PLift (TwoGap.scanSegs 296 [] 180 10 ⟨2949059, 2949119⟩ = some ⟨3112919, 3112943⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB20 : PLift (TwoGap.scanSegs 296 [] 190 10 ⟨3112919, 3112943⟩ = some ⟨3276719, 3276799⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB21 : PLift (TwoGap.scanSegs 312 [] 200 10 ⟨3276719, 3276799⟩ = some ⟨3440603, 3440627⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB22 : PLift (TwoGap.scanSegs 312 [] 210 10 ⟨3440603, 3440627⟩ = some ⟨3604427, 3604451⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB23 : PLift (TwoGap.scanSegs 312 [] 220 10 ⟨3604427, 3604451⟩ = some ⟨3768287, 3768311⟩) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def gapB24 : PLift (TwoGap.scanSegs 312 [] 230 7 ⟨3768287, 3768311⟩ = some ⟨3882947, 3882959⟩) :=
  ⟨by decide +kernel⟩

theorem h1_proved : OMA.R_oeis_a210476_R1.H1 := by
  have hG0 : TwoGap.GapInv 156 [] ⟨32707, 32719⟩ :=
    TwoGap.scanSegs_sound (by omega) (TwoGap.gapInv_init 156 []) gapB0.down
  have hG1 : TwoGap.GapInv 184 [] ⟨81883, 81919⟩ :=
    TwoGap.scanSegs_sound (by omega) (TwoGap.gapInv_mono (by omega) hG0) gapB1.down
  have hG2 : TwoGap.GapInv 200 [] ⟨212923, 212987⟩ :=
    TwoGap.scanSegs_sound (by omega) (TwoGap.gapInv_mono (by omega) hG1) gapB2.down
  have hG3 : TwoGap.GapInv 204 [] ⟨343963, 344039⟩ :=
    TwoGap.scanSegs_sound (by omega) (TwoGap.gapInv_mono (by omega) hG2) gapB3.down
  have hG4 : TwoGap.GapInv 248 [] ⟨524231, 524287⟩ :=
    TwoGap.scanSegs_sound (by omega) (TwoGap.gapInv_mono (by omega) hG3) gapB4.down
  have hG5 : TwoGap.GapInv 248 [] ⟨704447, 704507⟩ :=
    TwoGap.scanSegs_sound (by omega) hG4 gapB5.down
  have hG6 : TwoGap.GapInv 248 [] ⟨884651, 884699⟩ :=
    TwoGap.scanSegs_sound (by omega) hG5 gapB6.down
  have hG7 : TwoGap.GapInv 248 [] ⟨1064911, 1064951⟩ :=
    TwoGap.scanSegs_sound (by omega) hG6 gapB7.down
  have hG8 : TwoGap.GapInv 248 [] ⟨1245067, 1245103⟩ :=
    TwoGap.scanSegs_sound (by omega) hG7 gapB8.down
  have hG9 : TwoGap.GapInv 248 [] ⟨1408963, 1408999⟩ :=
    TwoGap.scanSegs_sound (by omega) hG8 gapB9.down
  have hG10 : TwoGap.GapInv 280 [] ⟨1589207, 1589239⟩ :=
    TwoGap.scanSegs_sound (by omega) (TwoGap.gapInv_mono (by omega) hG9) gapB10.down
  have hG11 : TwoGap.GapInv 280 [] ⟨1769423, 1769431⟩ :=
    TwoGap.scanSegs_sound (by omega) hG10 gapB11.down
  have hG12 : TwoGap.GapInv 280 [] ⟨1949627, 1949639⟩ :=
    TwoGap.scanSegs_sound (by omega) hG11 gapB12.down
  have hG13 : TwoGap.GapInv 280 [] ⟨2129867, 2129903⟩ :=
    TwoGap.scanSegs_sound (by omega) hG12 gapB13.down
  have hG14 : TwoGap.GapInv 280 [] ⟨2293703, 2293751⟩ :=
    TwoGap.scanSegs_sound (by omega) hG13 gapB14.down
  have hG15 : TwoGap.GapInv 280 [] ⟨2457487, 2457563⟩ :=
    TwoGap.scanSegs_sound (by omega) hG14 gapB15.down
  have hG16 : TwoGap.GapInv 296 [] ⟨2621387, 2621431⟩ :=
    TwoGap.scanSegs_sound (by omega) (TwoGap.gapInv_mono (by omega) hG15) gapB16.down
  have hG17 : TwoGap.GapInv 296 [] ⟨2785207, 2785219⟩ :=
    TwoGap.scanSegs_sound (by omega) hG16 gapB17.down
  have hG18 : TwoGap.GapInv 296 [] ⟨2949059, 2949119⟩ :=
    TwoGap.scanSegs_sound (by omega) hG17 gapB18.down
  have hG19 : TwoGap.GapInv 296 [] ⟨3112919, 3112943⟩ :=
    TwoGap.scanSegs_sound (by omega) hG18 gapB19.down
  have hG20 : TwoGap.GapInv 296 [] ⟨3276719, 3276799⟩ :=
    TwoGap.scanSegs_sound (by omega) hG19 gapB20.down
  have hG21 : TwoGap.GapInv 312 [] ⟨3440603, 3440627⟩ :=
    TwoGap.scanSegs_sound (by omega) (TwoGap.gapInv_mono (by omega) hG20) gapB21.down
  have hG22 : TwoGap.GapInv 312 [] ⟨3604427, 3604451⟩ :=
    TwoGap.scanSegs_sound (by omega) hG21 gapB22.down
  have hG23 : TwoGap.GapInv 312 [] ⟨3768287, 3768311⟩ :=
    TwoGap.scanSegs_sound (by omega) hG22 gapB23.down
  have hG24 : TwoGap.GapInv 312 [] ⟨3882947, 3882959⟩ :=
    TwoGap.scanSegs_sound (by omega) hG23 gapB24.down
  intro n h2 h50 hne7
  interval_cases n
  · exact Bridge.prove_from_small (n := 2) (q := 7) (hEx (2, 7) (by decide)) (SmallCheck.small15_sound (2, 7) (by decide) (hEx (2, 7) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 3) (q := 67) (hEx (3, 67) (by decide)) (SmallCheck.small15_sound (3, 67) (by decide) (hEx (3, 67) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 4) (q := 43) (hEx (4, 43) (by decide)) (SmallCheck.small15_sound (4, 43) (by decide) (hEx (4, 43) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 5) (q := 67) (hEx (5, 67) (by decide)) (SmallCheck.small15_sound (5, 67) (by decide) (hEx (5, 67) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 6) (q := 67) (hEx (6, 67) (by decide)) (SmallCheck.small15_sound (6, 67) (by decide) (hEx (6, 67) (by decide)).2.1)
  · exact absurd rfl hne7
  · exact Bridge.prove_from_small (n := 8) (q := 883) (hEx (8, 883) (by decide)) (SmallCheck.small15_sound (8, 883) (by decide) (hEx (8, 883) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 9) (q := 43) (hEx (9, 43) (by decide)) (SmallCheck.small15_sound (9, 43) (by decide) (hEx (9, 43) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 10) (q := 643) (hEx (10, 643) (by decide)) (SmallCheck.small15_sound (10, 643) (by decide) (hEx (10, 643) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 11) (q := 379) (hEx (11, 379) (by decide)) (SmallCheck.small15_sound (11, 379) (by decide) (hEx (11, 379) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 12) (q := 739) (hEx (12, 739) (by decide)) (SmallCheck.small15_sound (12, 739) (by decide) (hEx (12, 739) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 13) (q := 103) (hEx (13, 103) (by decide)) (SmallCheck.small15_sound (13, 103) (by decide) (hEx (13, 103) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 14) (q := 463) (hEx (14, 463) (by decide)) (SmallCheck.small15_sound (14, 463) (by decide) (hEx (14, 463) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 15) (q := 643) (hEx (15, 643) (by decide)) (SmallCheck.small15_sound (15, 643) (by decide) (hEx (15, 643) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 16) (q := 487) (hEx (16, 487) (by decide)) (SmallCheck.small15_sound (16, 487) (by decide) (hEx (16, 487) (by decide)).2.1)
  · exact Bridge.prove_from_small (n := 17) (q := 883) (hEx (17, 883) (by decide)) (SmallCheck.small15_sound (17, 883) (by decide) (hEx (17, 883) (by decide)).2.1)
  · exact Bridge.prove_from_med (n := 18) (q := 1303) (by decide) (by decide) (hEx (18, 1303) (by decide)) hMedGap (MedCheck.med5_sound (18, 1303) (by decide) (hEx (18, 1303) (by decide)).2.1)
  · exact Bridge.prove_from_med (n := 19) (q := 3847) (by decide) (by decide) (hEx (19, 3847) (by decide)) hMedGap (MedCheck.med5_sound (19, 3847) (by decide) (hEx (19, 3847) (by decide)).2.1)
  · exact Bridge.prove_from_gap (n := 20) (q := 1447) (by decide) (by decide) (hEx (20, 1447) (by decide)) hG0
  · exact Bridge.prove_from_med (n := 21) (q := 13963) (by decide) (by decide) (hEx (21, 13963) (by decide)) hMedGap (MedCheck.med5_sound (21, 13963) (by decide) (hEx (21, 13963) (by decide)).2.1)
  · exact Bridge.prove_from_gap (n := 22) (q := 1087) (by decide) (by decide) (hEx (22, 1087) (by decide)) hG0
  · exact Bridge.prove_from_med (n := 23) (q := 8863) (by decide) (by decide) (hEx (23, 8863) (by decide)) hMedGap (MedCheck.med5_sound (23, 8863) (by decide) (hEx (23, 8863) (by decide)).2.1)
  · exact Bridge.prove_from_gap (n := 24) (q := 1999) (by decide) (by decide) (hEx (24, 1999) (by decide)) hG1
  · exact Bridge.prove_from_med (n := 25) (q := 8167) (by decide) (by decide) (hEx (25, 8167) (by decide)) hMedGap (MedCheck.med5_sound (25, 8167) (by decide) (hEx (25, 8167) (by decide)).2.1)
  · exact Bridge.prove_from_gap (n := 26) (q := 7687) (by decide) (by decide) (hEx (26, 7687) (by decide)) hG2
  · exact Bridge.prove_from_gap (n := 27) (q := 8443) (by decide) (by decide) (hEx (27, 8443) (by decide)) hG3
  · exact Bridge.prove_from_gap (n := 28) (q := 2707) (by decide) (by decide) (hEx (28, 2707) (by decide)) hG1
  · exact Bridge.prove_from_gap (n := 29) (q := 2203) (by decide) (by decide) (hEx (29, 2203) (by decide)) hG1
  · exact Bridge.prove_from_gap (n := 30) (q := 11083) (by decide) (by decide) (hEx (30, 11083) (by decide)) hG3
  · exact Bridge.prove_from_gap (n := 31) (q := 3463) (by decide) (by decide) (hEx (31, 3463) (by decide)) hG2
  · exact Bridge.prove_from_gap (n := 32) (q := 7687) (by decide) (by decide) (hEx (32, 7687) (by decide)) hG3
  · exact Bridge.prove_from_gap (n := 33) (q := 31387) (by decide) (by decide) (hEx (33, 31387) (by decide)) hG7
  · exact Bridge.prove_from_gap (n := 34) (q := 8419) (by decide) (by decide) (hEx (34, 8419) (by decide)) hG3
  · exact Bridge.prove_from_gap (n := 35) (q := 15919) (by decide) (by decide) (hEx (35, 15919) (by decide)) hG5
  · exact Bridge.prove_from_gap (n := 36) (q := 12979) (by decide) (by decide) (hEx (36, 12979) (by decide)) hG4
  · exact Bridge.prove_from_gap (n := 37) (q := 10099) (by decide) (by decide) (hEx (37, 10099) (by decide)) hG4
  · exact Bridge.prove_from_gap (n := 38) (q := 26683) (by decide) (by decide) (hEx (38, 26683) (by decide)) hG7
  · exact Bridge.prove_from_gap (n := 39) (q := 22027) (by decide) (by decide) (hEx (39, 22027) (by decide)) hG6
  · exact Bridge.prove_from_gap (n := 40) (q := 46687) (by decide) (by decide) (hEx (40, 46687) (by decide)) hG12
  · exact Bridge.prove_from_gap (n := 41) (q := 79687) (by decide) (by decide) (hEx (41, 79687) (by decide)) hG20
  · exact Bridge.prove_from_gap (n := 42) (q := 15439) (by decide) (by decide) (hEx (42, 15439) (by decide)) hG5
  · exact Bridge.prove_from_gap (n := 43) (q := 65839) (by decide) (by decide) (hEx (43, 65839) (by decide)) hG18
  · exact Bridge.prove_from_gap (n := 44) (q := 46723) (by decide) (by decide) (hEx (44, 46723) (by decide)) hG13
  · exact Bridge.prove_from_gap (n := 45) (q := 44683) (by decide) (by decide) (hEx (45, 44683) (by decide)) hG13
  · exact Bridge.prove_from_gap (n := 46) (q := 14887) (by decide) (by decide) (hEx (46, 14887) (by decide)) hG5
  · exact Bridge.prove_from_gap (n := 47) (q := 58963) (by decide) (by decide) (hEx (47, 58963) (by decide)) hG17
  · exact Bridge.prove_from_gap (n := 48) (q := 13879) (by decide) (by decide) (hEx (48, 13879) (by decide)) hG5
  · exact Bridge.prove_from_gap (n := 49) (q := 26947) (by decide) (by decide) (hEx (49, 26947) (by decide)) hG9
  · exact Bridge.prove_from_gap (n := 50) (q := 77587) (by decide) (by decide) (hEx (50, 77587) (by decide)) hG24

end Certificate

end A210476H1

theorem OMA.solution : OMA.R_oeis_a210476_R1.H1 :=
  A210476H1.Certificate.h1_proved
