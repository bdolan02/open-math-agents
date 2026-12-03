import OMAReductions.R_oeis_a237614_R1

-- Step oeis-a237614.R1.H1: hypothesis H1 of reduction oeis-a237614.R1
-- Credit: @bdolan02 (solver)
-- Statement credit: @JeremyDevs (PR #44526, OEIS A237614, Zhi-Wei Sun)
-- Reduction credit: @goldjoshua81-dev (PR #139438, kit/search/b20.py)
-- Segmented bitset sieve engine adapted from @Genbox (OeisA111291.colton_conjecture.R2.H1.lean)
-- and our verified oeis-a247975.R1.H1 balanced-popcount segmented prime-rank certificate
-- (Math Neon 2 / @bdolan02), covering 382 segments of 16384 integers up to 6258690.
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 1000 → ∃ k : ℕ, 0 < k ∧ k < pr n ∧ n ∣ Nat.primeCounting (k * n)

/-!
# Finite witness certificate for OEIS A237614 on `1 ≤ n ≤ 1000`

Proves `OMA.R_oeis_a237614_R1.H1`: for every `1 ≤ n ≤ 1000`, there exists `k` with
`0 < k < pr n` and `n ∣ Nat.primeCounting (k * n)`, where `pr n = Nat.nth Nat.Prime (n - 1)`.

## Proof outline
1. **Segmented Eratosthenes bitset sieve (`PrimeSieve`):** Certifies exact primality in every
   segment `[lo, lo + 16384)` up to `6258690` using the 367 prime divisors `< 2503`
   (`2503 ^ 2 = 6265009 > 6258690`).
2. **Balanced divide-and-conquer popcount (`Pop`):** `popPow2` / `popTreeAux` / `popPrefixFast`
   computes prime counts over arbitrary prefixes in `O(L log L)` GMP work.
3. **Prime-rank table (`prTree`):** A single pass on Segment 0 (`[2, 16386)`) certifies all
   1,000 primes `pr 1 = 2, ..., pr 1000 = 7919` into a depth-10 balanced BST.
4. **Segmented inclusive prime-count verification (`SegmentRank`):** Across 382 segments
   (39 batches of up to 10 segments, up to `6258690`, covering `n = 1` at `x = 1`, `n = 1000`
   at `x = 5085000`, and maximal witness `n = 984, k = 6355, x = 6253320`), `scanDivSeg` verifies
   `0 < k < pr n` and `n ∣ Nat.primeCounting (k * n)` at every target `(n, k, off)`.
5. **Bitmask coverage (`coverMask`):** Confirms all `1 ≤ n ≤ 1000` appear in `allCollectedN`.

## Attribution
- OEIS A237614 (Zhi-Wei Sun, https://oeis.org/A237614).
- Statement `oeis-a237614` by `@JeremyDevs` (PR #44526).
- Reduction `oeis-a237614.R1` by `@goldjoshua81-dev` (PR #139438).
- Segmented bitset sieve pattern adapted from `@Genbox` (`OeisA111291.colton_conjecture.R2.H1.lean`)
  and our verified `oeis-a247975.R1.H1` certificate (`@bdolan02`).
-/

namespace A237614H1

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
  (List.range 2503).filter (fun p =>
    decide (2 ≤ p ∧ (p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] ∨ Nat.Coprime p (Nat.factorial 50))))

private def smallDivisors : List Nat := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 2503 ∧ 2 ≤ p ∧
      (p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] ∨ Nat.Coprime p (Nat.factorial 50)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_le_50_mem {p : Nat} (hp : p.Prime) (h50 : p ≤ 50) :
    p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] := by
  have h := hp.two_le
  interval_cases p <;> first | decide | (exfalso; revert hp; decide)

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 2503) :
    p ∈ smallDivisors := by
  refine mem_smallDivisors.mpr ⟨hb, hp.two_le, ?_⟩
  by_cases h : p ≤ 50
  · exact Or.inl (prime_le_50_mem hp h)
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
    (hhi : limit ≤ 6258690) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 2503 := by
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

theorem primeMask_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo + len ≤ 6258690)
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

def popTreeAux : Nat → Nat → Nat → Nat
  | 0, len, word =>
    if len ≥ 8 then popByte word else popByte (word % (2 ^ len))
  | d + 1, len, word =>
    let half := 8 * (2 ^ d)
    if len ≤ half then
      popTreeAux d len word
    else
      popPow2 d (word % (2 ^ half)) + popTreeAux d (len - half) (word >>> half)

theorem popTreeAux_eq (d len word : Nat) (hlen : len ≤ 8 * 2 ^ d) :
    popTreeAux d len word = ∑ i ∈ range len, (word.testBit i).toNat := by
  induction d generalizing len word with
  | zero =>
    unfold popTreeAux
    split
    · next hge =>
      have heq : len = 8 := by simp at hlen; omega
      subst heq
      exact popByte_eq word
    · next hlt =>
      rw [popByte_eq]
      rw [← sum_filter_add_sum_filter_not (s := range 8) (p := fun i => i < len)]
      rw [show (range 8).filter (fun i => i < len) = range len by
        ext i; rw [mem_filter, mem_range, mem_range]; omega]
      have hz : (∑ i ∈ (range 8).filter (fun i => ¬ i < len),
          ((word % 2 ^ len).testBit i).toNat) = 0 := by
        apply sum_eq_zero; intro i hi
        have hi' := (mem_filter.mp hi).2
        simp [Nat.testBit_mod_two_pow, hi']
      rw [hz, add_zero]
      refine sum_congr rfl fun i hi => ?_
      have h := mem_range.mp hi
      simp [Nat.testBit_mod_two_pow, h]
  | succ d ih =>
    unfold popTreeAux
    dsimp only
    split
    · next hle => exact ih len word hle
    · next hgt =>
      have hsub : len - 8 * 2 ^ d ≤ 8 * 2 ^ d := by
        have : 8 * 2 ^ (d + 1) = 8 * 2 ^ d + 8 * 2 ^ d := by ring
        omega
      rw [popPow2_eq, ih (len - 8 * 2 ^ d) (word >>> (8 * 2 ^ d)) hsub]
      have hsum : 8 * 2 ^ d + (len - 8 * 2 ^ d) = len := by omega
      conv_rhs => rw [← hsum, sum_range_add]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have hlt := mem_range.mp hi
        simp [Nat.testBit_mod_two_pow, hlt]
      · refine sum_congr rfl fun i hi => ?_
        simp [Nat.testBit_shiftRight, Nat.add_comm]

def popPrefixFast (word len : Nat) : Nat :=
  popTreeAux 11 len word

theorem popPrefixFast_eq (word len : Nat) (hlen : len ≤ 16384) :
    popPrefixFast word len = ∑ i ∈ range len, (word.testBit i).toNat :=
  popTreeAux_eq 11 len word (by omega)

end Pop

namespace PrMap

inductive PrTree where
  | empty : PrTree
  | node : Nat → Nat → PrTree → PrTree → PrTree

def PrTree.lookup (key : Nat) : PrTree → Option Nat
  | .empty => none
  | .node k p l r =>
    if key < k then l.lookup key
    else if k < key then r.lookup key
    else some p

def PrTree.toList : PrTree → List (Nat × Nat)
  | .empty => []
  | .node k p l r => l.toList ++ (k, p) :: r.toList

theorem PrTree.lookup_mem {key val : Nat} {t : PrTree}
    (h : t.lookup key = some val) : (key, val) ∈ t.toList := by
  induction t with
  | empty => simp [PrTree.lookup] at h
  | node k p l r ihl ihr =>
    unfold PrTree.lookup at h
    split at h
    · exact List.mem_append_left _ (ihl h)
    · split at h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihr h))
      · have hk : key = k := by omega
        have hp : p = val := Option.some.inj h
        subst hk; subst hp
        exact List.mem_append_right _ List.mem_cons_self

end PrMap

namespace SegmentRank

open Finset

private theorem count_add_range (lo len : Nat) :
    Nat.primeCounting' (lo + len) = Nat.primeCounting' lo +
      ∑ i ∈ range len, (decide ((lo + i).Prime)).toNat := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [← Nat.add_assoc, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', ih,
      sum_range_succ, Nat.add_assoc]
    congr 1
    by_cases hp : (lo + len).Prime <;> simp [hp]

theorem primeCounting'_shift_prefix {lo pos delta : Nat}
    (hlo : 2 ≤ lo) (hhi : lo + 16384 ≤ 6258690) (hbound : pos + delta ≤ 16384) :
    Nat.primeCounting' (lo + pos + delta) =
      Nat.primeCounting' (lo + pos) +
        Pop.popPrefixFast (PrimeSieve.primeMask lo 16384 >>> pos) delta := by
  rw [count_add_range, Pop.popPrefixFast_eq _ _ (by omega)]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hilt : pos + i < 16384 := by have := mem_range.mp hi; omega
  rw [Nat.testBit_shiftRight]
  have hh := PrimeSieve.primeMask_bit hlo hhi hilt
  have hidx : lo + (pos + i) = lo + pos + i := by omega
  rw [hidx] at hh
  congr 1
  exact Bool.eq_iff_iff.mpr (by simpa using hh.symm)

theorem primeCounting'_full {lo : Nat} (hlo : 2 ≤ lo) (hhi : lo + 16384 ≤ 6258690) :
    Nat.primeCounting' (lo + 16384) =
      Nat.primeCounting' lo + Pop.popPow2 11 (PrimeSieve.primeMask lo 16384) := by
  rw [count_add_range, Pop.popPow2_eq]
  have h16 : 8 * 2 ^ 11 = 16384 := by decide
  rw [h16]
  apply congrArg (Nat.primeCounting' lo + ·)
  apply sum_congr rfl
  intro i hi
  have hh := PrimeSieve.primeMask_bit hlo hhi (mem_range.mp hi)
  apply congrArg Bool.toNat
  exact Bool.eq_iff_iff.mpr (by simpa using hh.symm)

/-- Single-pass prime-rank verifier on Segment 0 `[2, 16386)`. -/
def scanPrSeg0 (curMask pos curRank : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (k, off) :: rest =>
    if pos ≤ off ∧ off < 16384 then
      let delta := off - pos
      let nextRank := curRank + Pop.popPrefixFast curMask delta
      let nextMask := curMask >>> delta
      nextMask.testBit 0 && decide (nextRank = k - 1) &&
        scanPrSeg0 nextMask off nextRank rest
    else false

theorem scanPrSeg0_sound (targets : List (Nat × Nat)) (pos curRank : Nat)
    (hpos : pos ≤ 16384)
    (hcur : curRank = Nat.primeCounting' (2 + pos))
    (hok : scanPrSeg0 (PrimeSieve.primeMask 2 16384 >>> pos) pos curRank targets = true) :
    ∀ pair ∈ targets, OMA.S_oeis_a237614.pr pair.1 = 2 + pair.2 := by
  induction targets generalizing pos curRank with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨k, off⟩
    unfold scanPrSeg0 at hok
    split at hok
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hbit, hrank⟩, hrest⟩ := hok
      have hshift :
          (PrimeSieve.primeMask 2 16384 >>> pos) >>> (off - pos) =
            PrimeSieve.primeMask 2 16384 >>> off := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
        congr 1; omega
      rw [hshift] at hbit hrest
      have hmaskbit : (PrimeSieve.primeMask 2 16384).testBit off = true := by
        simpa [Nat.testBit_shiftRight] using hbit
      have hp_prime : (2 + off).Prime :=
        (PrimeSieve.primeMask_bit (by omega) (by omega) hcond.2).mp hmaskbit
      have hnext_rank :
          curRank + Pop.popPrefixFast (PrimeSieve.primeMask 2 16384 >>> pos) (off - pos) =
            Nat.primeCounting' (2 + off) := by
        have hpc := primeCounting'_shift_prefix (lo := 2) (by omega) (by omega)
          (show pos + (off - pos) ≤ 16384 by omega)
        have hsum : 2 + pos + (off - pos) = 2 + off := by omega
        rw [hsum, ← hcur] at hpc
        exact hpc.symm
      have hpr_k : OMA.S_oeis_a237614.pr k = 2 + off := by
        unfold OMA.S_oeis_a237614.pr
        have hcnt : Nat.count Nat.Prime (2 + off) = k - 1 := by
          change Nat.primeCounting' (2 + off) = k - 1
          rw [← hnext_rank, hrank]
        rw [← hcnt]
        exact Nat.nth_count hp_prime
      have htail := ih off _ (le_of_lt hcond.2) hnext_rank hrest
      intro pair hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hpr_k
      · exact htail pair hmem'
    · simp at hok

/-- Single-pass sorted divisibility verifier inside segment `[lo, lo + 16384)`. -/
def scanDivSeg (prTree : PrMap.PrTree) (lo curMask pos curRank : Nat) :
    List (Nat × Nat × Nat) → Nat → Bool
  | [], endRank =>
    decide (pos ≤ 16384 ∧ curRank + Pop.popPrefixFast curMask (16384 - pos) = endRank)
  | (n, k, off) :: rest, endRank =>
    if pos ≤ off ∧ off < 16384 then
      let delta := off - pos
      let nextRank := curRank + Pop.popPrefixFast curMask delta
      let nextMask := curMask >>> delta
      match prTree.lookup n with
      | none => false
      | some pn =>
        decide (0 < k ∧ k < pn ∧ lo + off = k * n + 1 ∧ nextRank % n = 0) &&
          scanDivSeg prTree lo nextMask off nextRank rest endRank
    else false

theorem scanDivSeg_sound {prTree : PrMap.PrTree}
    (hpr : ∀ pair ∈ prTree.toList, OMA.S_oeis_a237614.pr pair.1 = pair.2)
    {lo : Nat} (hlo : 2 ≤ lo) (hhi : lo + 16384 ≤ 6258690)
    (targets : List (Nat × Nat × Nat)) (pos curRank endRank : Nat)
    (hpos : pos ≤ 16384)
    (hcur : curRank = Nat.primeCounting' (lo + pos))
    (hok : scanDivSeg prTree lo (PrimeSieve.primeMask lo 16384 >>> pos) pos curRank targets endRank = true) :
    endRank = Nat.primeCounting' (lo + 16384) ∧
      ∀ t ∈ targets, ∃ k : Nat, 0 < k ∧ k < OMA.S_oeis_a237614.pr t.1 ∧
        t.1 ∣ Nat.primeCounting (k * t.1) := by
  induction targets generalizing pos curRank with
  | nil =>
    unfold scanDivSeg at hok
    simp only [decide_eq_true_eq] at hok
    refine ⟨?_, by simp⟩
    have hpc := primeCounting'_shift_prefix hlo hhi (show pos + (16384 - pos) ≤ 16384 by omega)
    have hsum : lo + pos + (16384 - pos) = lo + 16384 := by omega
    rw [hsum, ← hcur, hok.2] at hpc
    exact hpc.symm
  | cons hd rest ih =>
    rcases hd with ⟨n, k, off⟩
    unfold scanDivSeg at hok
    split at hok
    · next hcond =>
      cases hlook : prTree.lookup n with
      | none =>
        rw [hlook] at hok
        simp at hok
      | some pn =>
        rw [hlook] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hk0, hklt, heq, hmod⟩, hrest⟩ := hok
        have hshift :
            (PrimeSieve.primeMask lo 16384 >>> pos) >>> (off - pos) =
              PrimeSieve.primeMask lo 16384 >>> off := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
          congr 1; omega
        rw [hshift] at hrest
        have hnext_rank :
            curRank + Pop.popPrefixFast (PrimeSieve.primeMask lo 16384 >>> pos) (off - pos) =
              Nat.primeCounting' (lo + off) := by
          have hpc := primeCounting'_shift_prefix hlo hhi (show pos + (off - pos) ≤ 16384 by omega)
          have hsum : lo + pos + (off - pos) = lo + off := by omega
          rw [hsum, ← hcur] at hpc
          exact hpc.symm
        have hpn : OMA.S_oeis_a237614.pr n = pn := hpr (n, pn) (PrMap.PrTree.lookup_mem hlook)
        have hdiv : n ∣ Nat.primeCounting (k * n) := by
          change n ∣ Nat.primeCounting' (k * n + 1)
          rw [← heq, ← hnext_rank]
          exact Nat.dvd_of_mod_eq_zero hmod
        obtain ⟨hend, htail⟩ := ih off _ (le_of_lt hcond.2) hnext_rank hrest
        refine ⟨hend, ?_⟩
        intro t hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact ⟨k, hk0, hpn ▸ hklt, hdiv⟩
        · exact htail t hmem'
    · simp at hok

def checkOneSeg (prTree : PrMap.PrTree) (j startRank endRank : Nat)
    (targets : List (Nat × Nat × Nat)) : Bool :=
  let lo := 2 + 16384 * j
  let mask := PrimeSieve.primeMask lo 16384
  match targets with
  | [] => decide (startRank + Pop.popPow2 11 mask = endRank)
  | _ => scanDivSeg prTree lo mask 0 startRank targets endRank

theorem checkOneSeg_sound {prTree : PrMap.PrTree}
    (hpr : ∀ pair ∈ prTree.toList, OMA.S_oeis_a237614.pr pair.1 = pair.2)
    {j startRank endRank : Nat} {targets : List (Nat × Nat × Nat)}
    (hj : j < 382)
    (hstart : startRank = Nat.primeCounting' (2 + 16384 * j))
    (hok : checkOneSeg prTree j startRank endRank targets = true) :
    endRank = Nat.primeCounting' (2 + 16384 * (j + 1)) ∧
      ∀ t ∈ targets, ∃ k : Nat, 0 < k ∧ k < OMA.S_oeis_a237614.pr t.1 ∧
        t.1 ∣ Nat.primeCounting (k * t.1) := by
  have hlo : 2 ≤ 2 + 16384 * j := by omega
  have hhi : 2 + 16384 * j + 16384 ≤ 6258690 := by omega
  have hnext : 2 + 16384 * j + 16384 = 2 + 16384 * (j + 1) := by omega
  unfold checkOneSeg at hok
  dsimp only at hok
  cases targets with
  | nil =>
    simp only [decide_eq_true_eq] at hok
    refine ⟨?_, by simp⟩
    have hfull := primeCounting'_full hlo hhi
    rw [hnext, ← hstart, hok] at hfull
    exact hfull.symm
  | cons hd rest =>
    have hscan := scanDivSeg_sound hpr hlo hhi (hd :: rest) 0 startRank endRank (by omega)
      (by simpa using hstart) (by simpa using hok)
    rw [hnext] at hscan
    exact hscan

def checkSegsFrom (prTree : PrMap.PrTree) :
    Nat → Nat → List (Nat × List (Nat × Nat × Nat)) → Nat → Bool
  | _, curRank, [], finalRank => decide (curRank = finalRank)
  | j, curRank, (delta, targets) :: rest, finalRank =>
    let nextRank := curRank + delta
    checkOneSeg prTree j curRank nextRank targets &&
      checkSegsFrom prTree (j + 1) nextRank rest finalRank

def collectN : List (Nat × List (Nat × Nat × Nat)) → List Nat
  | [] => []
  | (_, targets) :: rest => targets.map Prod.fst ++ collectN rest

theorem checkSegsFrom_sound {prTree : PrMap.PrTree}
    (hpr : ∀ pair ∈ prTree.toList, OMA.S_oeis_a237614.pr pair.1 = pair.2)
    {j curRank finalRank : Nat}
    {batch : List (Nat × List (Nat × Nat × Nat))}
    (hbound : j + batch.length ≤ 382)
    (hstart : curRank = Nat.primeCounting' (2 + 16384 * j))
    (hok : checkSegsFrom prTree j curRank batch finalRank = true) :
    finalRank = Nat.primeCounting' (2 + 16384 * (j + batch.length)) ∧
      ∀ n ∈ collectN batch, ∃ k : Nat, 0 < k ∧ k < OMA.S_oeis_a237614.pr n ∧
        n ∣ Nat.primeCounting (k * n) := by
  induction batch generalizing j curRank with
  | nil =>
    unfold checkSegsFrom at hok
    simp only [decide_eq_true_eq] at hok
    refine ⟨?_, by simp [collectN]⟩
    simpa [hok] using hstart
  | cons hd rest ih =>
    rcases hd with ⟨delta, targets⟩
    unfold checkSegsFrom at hok
    simp only [Bool.and_eq_true] at hok
    have hj : j < 382 := by simp at hbound; omega
    obtain ⟨hnext, hlocal⟩ := checkOneSeg_sound hpr hj hstart hok.1
    have hbound' : (j + 1) + rest.length ≤ 382 := by simp at hbound; omega
    obtain ⟨hfinal, hrest⟩ := ih hbound' hnext hok.2
    have hlen : j + (List.cons (delta, targets) rest).length = (j + 1) + rest.length := by
      simp; omega
    rw [hlen]
    refine ⟨hfinal, ?_⟩
    intro n hmem
    unfold collectN at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1
      exact hlocal t ht
    · exact hrest n h2

def coverMask : List Nat → Nat
  | [] => 0
  | n :: rest => (1 <<< n) ||| coverMask rest

lemma mem_of_coverMask_testBit {l : List Nat} {n : Nat}
    (h : (coverMask l).testBit n = true) : n ∈ l := by
  induction l with
  | nil => simp [coverMask] at h
  | cons a rest ih =>
    simp only [coverMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with ⟨h1, h2⟩ | hrest
    · have : n = a := by omega
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih hrest)

end SegmentRank

namespace Certificate

private def prSeg0Targets : List (Nat × Nat) := [(1,0), (2,1), (3,3), (4,5), (5,9), (6,11), (7,15), (8,17), (9,21), (10,27), (11,29), (12,35), (13,39), (14,41), (15,45), (16,51), (17,57), (18,59), (19,65), (20,69), (21,71), (22,77), (23,81), (24,87), (25,95), (26,99), (27,101), (28,105), (29,107), (30,111), (31,125), (32,129), (33,135), (34,137), (35,147), (36,149), (37,155), (38,161), (39,165), (40,171), (41,177), (42,179), (43,189), (44,191), (45,195), (46,197), (47,209), (48,221), (49,225), (50,227), (51,231), (52,237), (53,239), (54,249), (55,255), (56,261), (57,267), (58,269), (59,275), (60,279), (61,281), (62,291), (63,305), (64,309), (65,311), (66,315), (67,329), (68,335), (69,345), (70,347), (71,351), (72,357), (73,365), (74,371), (75,377), (76,381), (77,387), (78,395), (79,399), (80,407), (81,417), (82,419), (83,429), (84,431), (85,437), (86,441), (87,447), (88,455), (89,459), (90,461), (91,465), (92,477), (93,485), (94,489), (95,497), (96,501), (97,507), (98,519), (99,521), (100,539), (101,545), (102,555), (103,561), (104,567), (105,569), (106,575), (107,585), (108,591), (109,597), (110,599), (111,605), (112,611), (113,615), (114,617), (115,629), (116,639), (117,641), (118,645), (119,651), (120,657), (121,659), (122,671), (123,675), (124,681), (125,689), (126,699), (127,707), (128,717), (129,725), (130,731), (131,737), (132,741), (133,749), (134,755), (135,759), (136,767), (137,771), (138,785), (139,795), (140,807), (141,809), (142,819), (143,821), (144,825), (145,827), (146,837), (147,851), (148,855), (149,857), (150,861), (151,875), (152,879), (153,881), (154,885), (155,905), (156,909), (157,917), (158,927), (159,935), (160,939), (161,945), (162,951), (163,965), (164,969), (165,975), (166,981), (167,989), (168,995), (169,1007), (170,1011), (171,1017), (172,1019), (173,1029), (174,1031), (175,1037), (176,1047), (177,1049), (178,1059), (179,1061), (180,1067), (181,1085), (182,1089), (183,1091), (184,1095), (185,1101), (186,1107), (187,1115), (188,1121), (189,1127), (190,1149), (191,1151), (192,1161), (193,1169), (194,1179), (195,1185), (196,1191), (197,1199), (198,1211), (199,1215), (200,1221), (201,1227), (202,1229), (203,1235), (204,1247), (205,1257), (206,1275), (207,1277), (208,1281), (209,1287), (210,1289), (211,1295), (212,1299), (213,1301), (214,1305), (215,1317), (216,1319), (217,1325), (218,1359), (219,1365), (220,1371), (221,1379), (222,1397), (223,1407), (224,1421), (225,1425), (226,1427), (227,1431), (228,1437), (229,1445), (230,1449), (231,1451), (232,1457), (233,1469), (234,1479), (235,1481), (236,1485), (237,1487), (238,1491), (239,1497), (240,1509), (241,1521), (242,1529), (243,1541), (244,1547), (245,1551), (246,1557), (247,1565), (248,1569), (249,1577), (250,1581), (251,1595), (252,1599), (253,1605), (254,1607), (255,1611), (256,1617), (257,1619), (258,1625), (259,1635), (260,1655), (261,1661), (262,1665), (263,1667), (264,1691), (265,1695), (266,1697), (267,1707), (268,1719), (269,1721), (270,1731), (271,1739), (272,1745), (273,1751), (274,1757), (275,1775), (276,1781), (277,1785), (278,1787), (279,1799), (280,1809), (281,1821), (282,1829), (283,1845), (284,1859), (285,1865), (286,1869), (287,1871), (288,1875), (289,1877), (290,1887), (291,1899), (292,1905), (293,1911), (294,1929), (295,1931), (296,1947), (297,1949), (298,1971), (299,1977), (300,1985), (301,1991), (302,1995), (303,1997), (304,2001), (305,2009), (306,2015), (307,2025), (308,2027), (309,2037), (310,2051), (311,2061), (312,2067), (313,2079), (314,2081), (315,2085), (316,2087), (317,2097), (318,2109), (319,2111), (320,2127), (321,2129), (322,2135), (323,2139), (324,2141), (325,2151), (326,2159), (327,2177), (328,2201), (329,2205), (330,2211), (331,2219), (332,2235), (333,2237), (334,2241), (335,2249), (336,2265), (337,2267), (338,2271), (339,2279), (340,2285), (341,2291), (342,2295), (343,2307), (344,2309), (345,2331), (346,2337), (347,2339), (348,2345), (349,2349), (350,2355), (351,2369), (352,2375), (353,2379), (354,2381), (355,2387), (356,2391), (357,2397), (358,2409), (359,2415), (360,2421), (361,2435), (362,2439), (363,2445), (364,2457), (365,2465), (366,2471), (367,2475), (368,2501), (369,2519), (370,2529), (371,2537), (372,2541), (373,2547), (374,2549), (375,2555), (376,2577), (377,2589), (378,2591), (379,2607), (380,2615), (381,2619), (382,2631), (383,2645), (384,2655), (385,2657), (386,2661), (387,2669), (388,2675), (389,2681), (390,2685), (391,2687), (392,2691), (393,2697), (394,2705), (395,2709), (396,2711), (397,2717), (398,2727), (399,2729), (400,2739), (401,2747), (402,2751), (403,2765), (404,2775), (405,2787), (406,2789), (407,2795), (408,2799), (409,2801), (410,2817), (411,2831), (412,2835), (413,2841), (414,2849), (415,2855), (416,2859), (417,2877), (418,2885), (419,2895), (420,2901), (421,2907), (422,2915), (423,2925), (424,2937), (425,2951), (426,2955), (427,2961), (428,2967), (429,2969), (430,2997), (431,2999), (432,3009), (433,3017), (434,3021), (435,3035), (436,3039), (437,3047), (438,3059), (439,3065), (440,3077), (441,3081), (442,3087), (443,3107), (444,3117), (445,3119), (446,3135), (447,3161), (448,3165), (449,3167), (450,3179), (451,3185), (452,3189), (453,3201), (454,3207), (455,3215), (456,3219), (457,3227), (458,3249), (459,3251), (460,3255), (461,3257), (462,3269), (463,3297), (464,3299), (465,3305), (466,3311), (467,3317), (468,3321), (469,3327), (470,3329), (471,3341), (472,3345), (473,3357), (474,3359), (475,3369), (476,3371), (477,3387), (478,3389), (479,3405), (480,3411), (481,3431), (482,3447), (483,3455), (484,3459), (485,3461), (486,3465), (487,3467), (488,3489), (489,3497), (490,3509), (491,3515), (492,3525), (493,3527), (494,3531), (495,3537), (496,3539), (497,3545), (498,3555), (499,3557), (500,3569), (501,3579), (502,3581), (503,3591), (504,3605), (505,3611), (506,3615), (507,3621), (508,3629), (509,3635), (510,3641), (511,3657), (512,3669), (513,3671), (514,3675), (515,3689), (516,3695), (517,3699), (518,3707), (519,3717), (520,3725), (521,3731), (522,3737), (523,3759), (524,3765), (525,3767), (526,3777), (527,3791), (528,3795), (529,3801), (530,3819), (531,3821), (532,3831), (533,3845), (534,3849), (535,3851), (536,3861), (537,3875), (538,3879), (539,3887), (540,3905), (541,3909), (542,3915), (543,3917), (544,3921), (545,3927), (546,3929), (547,3941), (548,3945), (549,3965), (550,3987), (551,3999), (552,4001), (553,4005), (554,4011), (555,4017), (556,4019), (557,4025), (558,4047), (559,4049), (560,4055), (561,4071), (562,4077), (563,4089), (564,4091), (565,4097), (566,4109), (567,4125), (568,4127), (569,4131), (570,4137), (571,4151), (572,4155), (573,4157), (574,4175), (575,4199), (576,4209), (577,4215), (578,4217), (579,4227), (580,4229), (581,4239), (582,4241), (583,4251), (584,4257), (585,4259), (586,4269), (587,4271), (588,4281), (589,4287), (590,4295), (591,4325), (592,4335), (593,4337), (594,4347), (595,4355), (596,4361), (597,4371), (598,4389), (599,4395), (600,4407), (601,4419), (602,4421), (603,4439), (604,4445), (605,4449), (606,4455), (607,4461), (608,4479), (609,4481), (610,4491), (611,4505), (612,4511), (613,4515), (614,4517), (615,4521), (616,4545), (617,4547), (618,4559), (619,4565), (620,4581), (621,4589), (622,4595), (623,4601), (624,4619), (625,4635), (626,4637), (627,4641), (628,4647), (629,4649), (630,4655), (631,4661), (632,4671), (633,4677), (634,4689), (635,4701), (636,4719), (637,4721), (638,4727), (639,4731), (640,4749), (641,4757), (642,4781), (643,4785), (644,4787), (645,4791), (646,4797), (647,4799), (648,4811), (649,4815), (650,4829), (651,4859), (652,4869), (653,4875), (654,4887), (655,4901), (656,4907), (657,4917), (658,4929), (659,4931), (660,4935), (661,4941), (662,4949), (663,4955), (664,4965), (665,4967), (666,4971), (667,4985), (668,4991), (669,4997), (670,5001), (671,5007), (672,5009), (673,5019), (674,5021), (675,5037), (676,5049), (677,5057), (678,5075), (679,5079), (680,5085), (681,5097), (682,5099), (683,5105), (684,5111), (685,5117), (686,5145), (687,5151), (688,5165), (689,5169), (690,5177), (691,5187), (692,5195), (693,5207), (694,5225), (695,5229), (696,5231), (697,5235), (698,5259), (699,5271), (700,5277), (701,5279), (702,5295), (703,5301), (704,5307), (705,5321), (706,5331), (707,5345), (708,5349), (709,5379), (710,5385), (711,5391), (712,5397), (713,5405), (714,5411), (715,5415), (716,5417), (717,5429), (718,5435), (719,5439), (720,5441), (721,5447), (722,5469), (723,5475), (724,5477), (725,5481), (726,5499), (727,5501), (728,5505), (729,5517), (730,5519), (731,5525), (732,5529), (733,5555), (734,5561), (735,5567), (736,5571), (737,5579), (738,5589), (739,5621), (740,5637), (741,5639), (742,5645), (743,5649), (744,5651), (745,5655), (746,5657), (747,5667), (748,5681), (749,5687), (750,5691), (751,5699), (752,5709), (753,5715), (754,5735), (755,5739), (756,5741), (757,5747), (758,5777), (759,5781), (760,5789), (761,5799), (762,5805), (763,5811), (764,5819), (765,5825), (766,5837), (767,5841), (768,5847), (769,5849), (770,5855), (771,5859), (772,5865), (773,5867), (774,5877), (775,5879), (776,5895), (777,5901), (778,5921), (779,5925), (780,5937), (781,5951), (782,5979), (783,5985), (784,6005), (785,6009), (786,6027), (787,6035), (788,6041), (789,6045), (790,6051), (791,6065), (792,6071), (793,6077), (794,6087), (795,6089), (796,6099), (797,6111), (798,6119), (799,6129), (800,6131), (801,6141), (802,6149), (803,6161), (804,6171), (805,6195), (806,6197), (807,6201), (808,6209), (809,6215), (810,6219), (811,6227), (812,6245), (813,6255), (814,6261), (815,6267), (816,6269), (817,6275), (818,6285), (819,6297), (820,6299), (821,6309), (822,6315), (823,6321), (824,6327), (825,6335), (826,6341), (827,6351), (828,6357), (829,6359), (830,6365), (831,6371), (832,6377), (833,6387), (834,6395), (835,6419), (836,6425), (837,6447), (838,6449), (839,6467), (840,6471), (841,6479), (842,6489), (843,6519), (844,6527), (845,6545), (846,6549), (847,6551), (848,6561), (849,6567), (850,6569), (851,6575), (852,6579), (853,6597), (854,6605), (855,6617), (856,6635), (857,6651), (858,6657), (859,6659), (860,6671), (861,6677), (862,6687), (863,6689), (864,6699), (865,6701), (866,6707), (867,6717), (868,6731), (869,6735), (870,6759), (871,6761), (872,6777), (873,6779), (874,6789), (875,6791), (876,6801), (877,6821), (878,6825), (879,6827), (880,6831), (881,6839), (882,6855), (883,6861), (884,6867), (885,6869), (886,6881), (887,6897), (888,6905), (889,6909), (890,6915), (891,6945), (892,6947), (893,6957), (894,6959), (895,6965), (896,6969), (897,6975), (898,6981), (899,6989), (900,6995), (901,6999), (902,7011), (903,7017), (904,7025), (905,7037), (906,7041), (907,7055), (908,7067), (909,7077), (910,7101), (911,7107), (912,7119), (913,7125), (914,7127), (915,7149), (916,7157), (917,7175), (918,7185), (919,7191), (920,7205), (921,7209), (922,7211), (923,7217), (924,7227), (925,7235), (926,7241), (927,7245), (928,7251), (929,7281), (930,7295), (931,7305), (932,7307), (933,7319), (934,7329), (935,7331), (936,7347), (937,7349), (938,7367), (939,7391), (940,7409), (941,7415), (942,7431), (943,7449), (944,7455), (945,7457), (946,7475), (947,7479), (948,7485), (949,7487), (950,7497), (951,7505), (952,7515), (953,7521), (954,7527), (955,7535), (956,7539), (957,7545), (958,7547), (959,7557), (960,7559), (961,7571), (962,7575), (963,7581), (964,7587), (965,7589), (966,7601), (967,7605), (968,7619), (969,7637), (970,7641), (971,7647), (972,7667), (973,7671), (974,7679), (975,7685), (976,7689), (977,7697), (978,7701), (979,7715), (980,7721), (981,7725), (982,7739), (983,7751), (984,7755), (985,7757), (986,7787), (987,7791), (988,7815), (989,7821), (990,7827), (991,7839), (992,7851), (993,7865), (994,7871), (995,7875), (996,7877), (997,7881), (998,7899), (999,7905), (1000,7917)]

private def prTree : PrMap.PrTree := (.node 501 3581 (.node 251 1597 (.node 126 701 (.node 63 307 (.node 32 131 (.node 16 53 (.node 8 19 (.node 4 7 (.node 2 3 (.node 1 2 .empty .empty) (.node 3 5 .empty .empty)) (.node 6 13 (.node 5 11 .empty .empty) (.node 7 17 .empty .empty))) (.node 12 37 (.node 10 29 (.node 9 23 .empty .empty) (.node 11 31 .empty .empty)) (.node 14 43 (.node 13 41 .empty .empty) (.node 15 47 .empty .empty)))) (.node 24 89 (.node 20 71 (.node 18 61 (.node 17 59 .empty .empty) (.node 19 67 .empty .empty)) (.node 22 79 (.node 21 73 .empty .empty) (.node 23 83 .empty .empty))) (.node 28 107 (.node 26 101 (.node 25 97 .empty .empty) (.node 27 103 .empty .empty)) (.node 30 113 (.node 29 109 .empty .empty) (.node 31 127 .empty .empty))))) (.node 48 223 (.node 40 173 (.node 36 151 (.node 34 139 (.node 33 137 .empty .empty) (.node 35 149 .empty .empty)) (.node 38 163 (.node 37 157 .empty .empty) (.node 39 167 .empty .empty))) (.node 44 193 (.node 42 181 (.node 41 179 .empty .empty) (.node 43 191 .empty .empty)) (.node 46 199 (.node 45 197 .empty .empty) (.node 47 211 .empty .empty)))) (.node 56 263 (.node 52 239 (.node 50 229 (.node 49 227 .empty .empty) (.node 51 233 .empty .empty)) (.node 54 251 (.node 53 241 .empty .empty) (.node 55 257 .empty .empty))) (.node 60 281 (.node 58 271 (.node 57 269 .empty .empty) (.node 59 277 .empty .empty)) (.node 62 293 (.node 61 283 .empty .empty) .empty))))) (.node 95 499 (.node 79 401 (.node 71 353 (.node 67 331 (.node 65 313 (.node 64 311 .empty .empty) (.node 66 317 .empty .empty)) (.node 69 347 (.node 68 337 .empty .empty) (.node 70 349 .empty .empty))) (.node 75 379 (.node 73 367 (.node 72 359 .empty .empty) (.node 74 373 .empty .empty)) (.node 77 389 (.node 76 383 .empty .empty) (.node 78 397 .empty .empty)))) (.node 87 449 (.node 83 431 (.node 81 419 (.node 80 409 .empty .empty) (.node 82 421 .empty .empty)) (.node 85 439 (.node 84 433 .empty .empty) (.node 86 443 .empty .empty))) (.node 91 467 (.node 89 461 (.node 88 457 .empty .empty) (.node 90 463 .empty .empty)) (.node 93 487 (.node 92 479 .empty .empty) (.node 94 491 .empty .empty))))) (.node 111 607 (.node 103 563 (.node 99 523 (.node 97 509 (.node 96 503 .empty .empty) (.node 98 521 .empty .empty)) (.node 101 547 (.node 100 541 .empty .empty) (.node 102 557 .empty .empty))) (.node 107 587 (.node 105 571 (.node 104 569 .empty .empty) (.node 106 577 .empty .empty)) (.node 109 599 (.node 108 593 .empty .empty) (.node 110 601 .empty .empty)))) (.node 119 653 (.node 115 631 (.node 113 617 (.node 112 613 .empty .empty) (.node 114 619 .empty .empty)) (.node 117 643 (.node 116 641 .empty .empty) (.node 118 647 .empty .empty))) (.node 123 677 (.node 121 661 (.node 120 659 .empty .empty) (.node 122 673 .empty .empty)) (.node 125 691 (.node 124 683 .empty .empty) .empty)))))) (.node 189 1129 (.node 158 929 (.node 142 821 (.node 134 757 (.node 130 733 (.node 128 719 (.node 127 709 .empty .empty) (.node 129 727 .empty .empty)) (.node 132 743 (.node 131 739 .empty .empty) (.node 133 751 .empty .empty))) (.node 138 787 (.node 136 769 (.node 135 761 .empty .empty) (.node 137 773 .empty .empty)) (.node 140 809 (.node 139 797 .empty .empty) (.node 141 811 .empty .empty)))) (.node 150 863 (.node 146 839 (.node 144 827 (.node 143 823 .empty .empty) (.node 145 829 .empty .empty)) (.node 148 857 (.node 147 853 .empty .empty) (.node 149 859 .empty .empty))) (.node 154 887 (.node 152 881 (.node 151 877 .empty .empty) (.node 153 883 .empty .empty)) (.node 156 911 (.node 155 907 .empty .empty) (.node 157 919 .empty .empty))))) (.node 174 1033 (.node 166 983 (.node 162 953 (.node 160 941 (.node 159 937 .empty .empty) (.node 161 947 .empty .empty)) (.node 164 971 (.node 163 967 .empty .empty) (.node 165 977 .empty .empty))) (.node 170 1013 (.node 168 997 (.node 167 991 .empty .empty) (.node 169 1009 .empty .empty)) (.node 172 1021 (.node 171 1019 .empty .empty) (.node 173 1031 .empty .empty)))) (.node 182 1091 (.node 178 1061 (.node 176 1049 (.node 175 1039 .empty .empty) (.node 177 1051 .empty .empty)) (.node 180 1069 (.node 179 1063 .empty .empty) (.node 181 1087 .empty .empty))) (.node 186 1109 (.node 184 1097 (.node 183 1093 .empty .empty) (.node 185 1103 .empty .empty)) (.node 188 1123 (.node 187 1117 .empty .empty) .empty))))) (.node 220 1373 (.node 205 1259 (.node 197 1201 (.node 193 1171 (.node 191 1153 (.node 190 1151 .empty .empty) (.node 192 1163 .empty .empty)) (.node 195 1187 (.node 194 1181 .empty .empty) (.node 196 1193 .empty .empty))) (.node 201 1229 (.node 199 1217 (.node 198 1213 .empty .empty) (.node 200 1223 .empty .empty)) (.node 203 1237 (.node 202 1231 .empty .empty) (.node 204 1249 .empty .empty)))) (.node 213 1303 (.node 209 1289 (.node 207 1279 (.node 206 1277 .empty .empty) (.node 208 1283 .empty .empty)) (.node 211 1297 (.node 210 1291 .empty .empty) (.node 212 1301 .empty .empty))) (.node 217 1327 (.node 215 1319 (.node 214 1307 .empty .empty) (.node 216 1321 .empty .empty)) (.node 219 1367 (.node 218 1361 .empty .empty) .empty)))) (.node 236 1487 (.node 228 1439 (.node 224 1423 (.node 222 1399 (.node 221 1381 .empty .empty) (.node 223 1409 .empty .empty)) (.node 226 1429 (.node 225 1427 .empty .empty) (.node 227 1433 .empty .empty))) (.node 232 1459 (.node 230 1451 (.node 229 1447 .empty .empty) (.node 231 1453 .empty .empty)) (.node 234 1481 (.node 233 1471 .empty .empty) (.node 235 1483 .empty .empty)))) (.node 244 1549 (.node 240 1511 (.node 238 1493 (.node 237 1489 .empty .empty) (.node 239 1499 .empty .empty)) (.node 242 1531 (.node 241 1523 .empty .empty) (.node 243 1543 .empty .empty))) (.node 248 1571 (.node 246 1559 (.node 245 1553 .empty .empty) (.node 247 1567 .empty .empty)) (.node 250 1583 (.node 249 1579 .empty .empty) .empty))))))) (.node 376 2579 (.node 314 2083 (.node 283 1847 (.node 267 1709 (.node 259 1637 (.node 255 1613 (.node 253 1607 (.node 252 1601 .empty .empty) (.node 254 1609 .empty .empty)) (.node 257 1621 (.node 256 1619 .empty .empty) (.node 258 1627 .empty .empty))) (.node 263 1669 (.node 261 1663 (.node 260 1657 .empty .empty) (.node 262 1667 .empty .empty)) (.node 265 1697 (.node 264 1693 .empty .empty) (.node 266 1699 .empty .empty)))) (.node 275 1777 (.node 271 1741 (.node 269 1723 (.node 268 1721 .empty .empty) (.node 270 1733 .empty .empty)) (.node 273 1753 (.node 272 1747 .empty .empty) (.node 274 1759 .empty .empty))) (.node 279 1801 (.node 277 1787 (.node 276 1783 .empty .empty) (.node 278 1789 .empty .empty)) (.node 281 1823 (.node 280 1811 .empty .empty) (.node 282 1831 .empty .empty))))) (.node 299 1979 (.node 291 1901 (.node 287 1873 (.node 285 1867 (.node 284 1861 .empty .empty) (.node 286 1871 .empty .empty)) (.node 289 1879 (.node 288 1877 .empty .empty) (.node 290 1889 .empty .empty))) (.node 295 1933 (.node 293 1913 (.node 292 1907 .empty .empty) (.node 294 1931 .empty .empty)) (.node 297 1951 (.node 296 1949 .empty .empty) (.node 298 1973 .empty .empty)))) (.node 307 2027 (.node 303 1999 (.node 301 1993 (.node 300 1987 .empty .empty) (.node 302 1997 .empty .empty)) (.node 305 2011 (.node 304 2003 .empty .empty) (.node 306 2017 .empty .empty))) (.node 311 2063 (.node 309 2039 (.node 308 2029 .empty .empty) (.node 310 2053 .empty .empty)) (.node 313 2081 (.node 312 2069 .empty .empty) .empty))))) (.node 345 2333 (.node 330 2213 (.node 322 2137 (.node 318 2111 (.node 316 2089 (.node 315 2087 .empty .empty) (.node 317 2099 .empty .empty)) (.node 320 2129 (.node 319 2113 .empty .empty) (.node 321 2131 .empty .empty))) (.node 326 2161 (.node 324 2143 (.node 323 2141 .empty .empty) (.node 325 2153 .empty .empty)) (.node 328 2203 (.node 327 2179 .empty .empty) (.node 329 2207 .empty .empty)))) (.node 338 2273 (.node 334 2243 (.node 332 2237 (.node 331 2221 .empty .empty) (.node 333 2239 .empty .empty)) (.node 336 2267 (.node 335 2251 .empty .empty) (.node 337 2269 .empty .empty))) (.node 342 2297 (.node 340 2287 (.node 339 2281 .empty .empty) (.node 341 2293 .empty .empty)) (.node 344 2311 (.node 343 2309 .empty .empty) .empty)))) (.node 361 2437 (.node 353 2381 (.node 349 2351 (.node 347 2341 (.node 346 2339 .empty .empty) (.node 348 2347 .empty .empty)) (.node 351 2371 (.node 350 2357 .empty .empty) (.node 352 2377 .empty .empty))) (.node 357 2399 (.node 355 2389 (.node 354 2383 .empty .empty) (.node 356 2393 .empty .empty)) (.node 359 2417 (.node 358 2411 .empty .empty) (.node 360 2423 .empty .empty)))) (.node 369 2521 (.node 365 2467 (.node 363 2447 (.node 362 2441 .empty .empty) (.node 364 2459 .empty .empty)) (.node 367 2477 (.node 366 2473 .empty .empty) (.node 368 2503 .empty .empty))) (.node 373 2549 (.node 371 2539 (.node 370 2531 .empty .empty) (.node 372 2543 .empty .empty)) (.node 375 2557 (.node 374 2551 .empty .empty) .empty)))))) (.node 439 3067 (.node 408 2801 (.node 392 2693 (.node 384 2657 (.node 380 2617 (.node 378 2593 (.node 377 2591 .empty .empty) (.node 379 2609 .empty .empty)) (.node 382 2633 (.node 381 2621 .empty .empty) (.node 383 2647 .empty .empty))) (.node 388 2677 (.node 386 2663 (.node 385 2659 .empty .empty) (.node 387 2671 .empty .empty)) (.node 390 2687 (.node 389 2683 .empty .empty) (.node 391 2689 .empty .empty)))) (.node 400 2741 (.node 396 2713 (.node 394 2707 (.node 393 2699 .empty .empty) (.node 395 2711 .empty .empty)) (.node 398 2729 (.node 397 2719 .empty .empty) (.node 399 2731 .empty .empty))) (.node 404 2777 (.node 402 2753 (.node 401 2749 .empty .empty) (.node 403 2767 .empty .empty)) (.node 406 2791 (.node 405 2789 .empty .empty) (.node 407 2797 .empty .empty))))) (.node 424 2939 (.node 416 2861 (.node 412 2837 (.node 410 2819 (.node 409 2803 .empty .empty) (.node 411 2833 .empty .empty)) (.node 414 2851 (.node 413 2843 .empty .empty) (.node 415 2857 .empty .empty))) (.node 420 2903 (.node 418 2887 (.node 417 2879 .empty .empty) (.node 419 2897 .empty .empty)) (.node 422 2917 (.node 421 2909 .empty .empty) (.node 423 2927 .empty .empty)))) (.node 432 3011 (.node 428 2969 (.node 426 2957 (.node 425 2953 .empty .empty) (.node 427 2963 .empty .empty)) (.node 430 2999 (.node 429 2971 .empty .empty) (.node 431 3001 .empty .empty))) (.node 436 3041 (.node 434 3023 (.node 433 3019 .empty .empty) (.node 435 3037 .empty .empty)) (.node 438 3061 (.node 437 3049 .empty .empty) .empty))))) (.node 470 3331 (.node 455 3217 (.node 447 3163 (.node 443 3109 (.node 441 3083 (.node 440 3079 .empty .empty) (.node 442 3089 .empty .empty)) (.node 445 3121 (.node 444 3119 .empty .empty) (.node 446 3137 .empty .empty))) (.node 451 3187 (.node 449 3169 (.node 448 3167 .empty .empty) (.node 450 3181 .empty .empty)) (.node 453 3203 (.node 452 3191 .empty .empty) (.node 454 3209 .empty .empty)))) (.node 463 3299 (.node 459 3253 (.node 457 3229 (.node 456 3221 .empty .empty) (.node 458 3251 .empty .empty)) (.node 461 3259 (.node 460 3257 .empty .empty) (.node 462 3271 .empty .empty))) (.node 467 3319 (.node 465 3307 (.node 464 3301 .empty .empty) (.node 466 3313 .empty .empty)) (.node 469 3329 (.node 468 3323 .empty .empty) .empty)))) (.node 486 3467 (.node 478 3391 (.node 474 3361 (.node 472 3347 (.node 471 3343 .empty .empty) (.node 473 3359 .empty .empty)) (.node 476 3373 (.node 475 3371 .empty .empty) (.node 477 3389 .empty .empty))) (.node 482 3449 (.node 480 3413 (.node 479 3407 .empty .empty) (.node 481 3433 .empty .empty)) (.node 484 3461 (.node 483 3457 .empty .empty) (.node 485 3463 .empty .empty)))) (.node 494 3533 (.node 490 3511 (.node 488 3491 (.node 487 3469 .empty .empty) (.node 489 3499 .empty .empty)) (.node 492 3527 (.node 491 3517 .empty .empty) (.node 493 3529 .empty .empty))) (.node 498 3557 (.node 496 3541 (.node 495 3539 .empty .empty) (.node 497 3547 .empty .empty)) (.node 500 3571 (.node 499 3559 .empty .empty) .empty)))))))) (.node 751 5701 (.node 626 4639 (.node 564 4093 (.node 533 3847 (.node 517 3701 (.node 509 3637 (.node 505 3613 (.node 503 3593 (.node 502 3583 .empty .empty) (.node 504 3607 .empty .empty)) (.node 507 3623 (.node 506 3617 .empty .empty) (.node 508 3631 .empty .empty))) (.node 513 3673 (.node 511 3659 (.node 510 3643 .empty .empty) (.node 512 3671 .empty .empty)) (.node 515 3691 (.node 514 3677 .empty .empty) (.node 516 3697 .empty .empty)))) (.node 525 3769 (.node 521 3733 (.node 519 3719 (.node 518 3709 .empty .empty) (.node 520 3727 .empty .empty)) (.node 523 3761 (.node 522 3739 .empty .empty) (.node 524 3767 .empty .empty))) (.node 529 3803 (.node 527 3793 (.node 526 3779 .empty .empty) (.node 528 3797 .empty .empty)) (.node 531 3823 (.node 530 3821 .empty .empty) (.node 532 3833 .empty .empty))))) (.node 549 3967 (.node 541 3911 (.node 537 3877 (.node 535 3853 (.node 534 3851 .empty .empty) (.node 536 3863 .empty .empty)) (.node 539 3889 (.node 538 3881 .empty .empty) (.node 540 3907 .empty .empty))) (.node 545 3929 (.node 543 3919 (.node 542 3917 .empty .empty) (.node 544 3923 .empty .empty)) (.node 547 3943 (.node 546 3931 .empty .empty) (.node 548 3947 .empty .empty)))) (.node 557 4027 (.node 553 4007 (.node 551 4001 (.node 550 3989 .empty .empty) (.node 552 4003 .empty .empty)) (.node 555 4019 (.node 554 4013 .empty .empty) (.node 556 4021 .empty .empty))) (.node 561 4073 (.node 559 4051 (.node 558 4049 .empty .empty) (.node 560 4057 .empty .empty)) (.node 563 4091 (.node 562 4079 .empty .empty) .empty))))) (.node 595 4357 (.node 580 4231 (.node 572 4157 (.node 568 4129 (.node 566 4111 (.node 565 4099 .empty .empty) (.node 567 4127 .empty .empty)) (.node 570 4139 (.node 569 4133 .empty .empty) (.node 571 4153 .empty .empty))) (.node 576 4211 (.node 574 4177 (.node 573 4159 .empty .empty) (.node 575 4201 .empty .empty)) (.node 578 4219 (.node 577 4217 .empty .empty) (.node 579 4229 .empty .empty)))) (.node 588 4283 (.node 584 4259 (.node 582 4243 (.node 581 4241 .empty .empty) (.node 583 4253 .empty .empty)) (.node 586 4271 (.node 585 4261 .empty .empty) (.node 587 4273 .empty .empty))) (.node 592 4337 (.node 590 4297 (.node 589 4289 .empty .empty) (.node 591 4327 .empty .empty)) (.node 594 4349 (.node 593 4339 .empty .empty) .empty)))) (.node 611 4507 (.node 603 4441 (.node 599 4397 (.node 597 4373 (.node 596 4363 .empty .empty) (.node 598 4391 .empty .empty)) (.node 601 4421 (.node 600 4409 .empty .empty) (.node 602 4423 .empty .empty))) (.node 607 4463 (.node 605 4451 (.node 604 4447 .empty .empty) (.node 606 4457 .empty .empty)) (.node 609 4483 (.node 608 4481 .empty .empty) (.node 610 4493 .empty .empty)))) (.node 619 4567 (.node 615 4523 (.node 613 4517 (.node 612 4513 .empty .empty) (.node 614 4519 .empty .empty)) (.node 617 4549 (.node 616 4547 .empty .empty) (.node 618 4561 .empty .empty))) (.node 623 4603 (.node 621 4591 (.node 620 4583 .empty .empty) (.node 622 4597 .empty .empty)) (.node 625 4637 (.node 624 4621 .empty .empty) .empty)))))) (.node 689 5171 (.node 658 4931 (.node 642 4783 (.node 634 4691 (.node 630 4657 (.node 628 4649 (.node 627 4643 .empty .empty) (.node 629 4651 .empty .empty)) (.node 632 4673 (.node 631 4663 .empty .empty) (.node 633 4679 .empty .empty))) (.node 638 4729 (.node 636 4721 (.node 635 4703 .empty .empty) (.node 637 4723 .empty .empty)) (.node 640 4751 (.node 639 4733 .empty .empty) (.node 641 4759 .empty .empty)))) (.node 650 4831 (.node 646 4799 (.node 644 4789 (.node 643 4787 .empty .empty) (.node 645 4793 .empty .empty)) (.node 648 4813 (.node 647 4801 .empty .empty) (.node 649 4817 .empty .empty))) (.node 654 4889 (.node 652 4871 (.node 651 4861 .empty .empty) (.node 653 4877 .empty .empty)) (.node 656 4909 (.node 655 4903 .empty .empty) (.node 657 4919 .empty .empty))))) (.node 674 5023 (.node 666 4973 (.node 662 4951 (.node 660 4937 (.node 659 4933 .empty .empty) (.node 661 4943 .empty .empty)) (.node 664 4967 (.node 663 4957 .empty .empty) (.node 665 4969 .empty .empty))) (.node 670 5003 (.node 668 4993 (.node 667 4987 .empty .empty) (.node 669 4999 .empty .empty)) (.node 672 5011 (.node 671 5009 .empty .empty) (.node 673 5021 .empty .empty)))) (.node 682 5101 (.node 678 5077 (.node 676 5051 (.node 675 5039 .empty .empty) (.node 677 5059 .empty .empty)) (.node 680 5087 (.node 679 5081 .empty .empty) (.node 681 5099 .empty .empty))) (.node 686 5147 (.node 684 5113 (.node 683 5107 .empty .empty) (.node 685 5119 .empty .empty)) (.node 688 5167 (.node 687 5153 .empty .empty) .empty))))) (.node 720 5443 (.node 705 5323 (.node 697 5237 (.node 693 5209 (.node 691 5189 (.node 690 5179 .empty .empty) (.node 692 5197 .empty .empty)) (.node 695 5231 (.node 694 5227 .empty .empty) (.node 696 5233 .empty .empty))) (.node 701 5281 (.node 699 5273 (.node 698 5261 .empty .empty) (.node 700 5279 .empty .empty)) (.node 703 5303 (.node 702 5297 .empty .empty) (.node 704 5309 .empty .empty)))) (.node 713 5407 (.node 709 5381 (.node 707 5347 (.node 706 5333 .empty .empty) (.node 708 5351 .empty .empty)) (.node 711 5393 (.node 710 5387 .empty .empty) (.node 712 5399 .empty .empty))) (.node 717 5431 (.node 715 5417 (.node 714 5413 .empty .empty) (.node 716 5419 .empty .empty)) (.node 719 5441 (.node 718 5437 .empty .empty) .empty)))) (.node 736 5573 (.node 728 5507 (.node 724 5479 (.node 722 5471 (.node 721 5449 .empty .empty) (.node 723 5477 .empty .empty)) (.node 726 5501 (.node 725 5483 .empty .empty) (.node 727 5503 .empty .empty))) (.node 732 5531 (.node 730 5521 (.node 729 5519 .empty .empty) (.node 731 5527 .empty .empty)) (.node 734 5563 (.node 733 5557 .empty .empty) (.node 735 5569 .empty .empty)))) (.node 744 5653 (.node 740 5639 (.node 738 5591 (.node 737 5581 .empty .empty) (.node 739 5623 .empty .empty)) (.node 742 5647 (.node 741 5641 .empty .empty) (.node 743 5651 .empty .empty))) (.node 748 5683 (.node 746 5659 (.node 745 5657 .empty .empty) (.node 747 5669 .empty .empty)) (.node 750 5693 (.node 749 5689 .empty .empty) .empty))))))) (.node 876 6803 (.node 814 6263 (.node 783 5987 (.node 767 5843 (.node 759 5783 (.node 755 5741 (.node 753 5717 (.node 752 5711 .empty .empty) (.node 754 5737 .empty .empty)) (.node 757 5749 (.node 756 5743 .empty .empty) (.node 758 5779 .empty .empty))) (.node 763 5813 (.node 761 5801 (.node 760 5791 .empty .empty) (.node 762 5807 .empty .empty)) (.node 765 5827 (.node 764 5821 .empty .empty) (.node 766 5839 .empty .empty)))) (.node 775 5881 (.node 771 5861 (.node 769 5851 (.node 768 5849 .empty .empty) (.node 770 5857 .empty .empty)) (.node 773 5869 (.node 772 5867 .empty .empty) (.node 774 5879 .empty .empty))) (.node 779 5927 (.node 777 5903 (.node 776 5897 .empty .empty) (.node 778 5923 .empty .empty)) (.node 781 5953 (.node 780 5939 .empty .empty) (.node 782 5981 .empty .empty))))) (.node 799 6131 (.node 791 6067 (.node 787 6037 (.node 785 6011 (.node 784 6007 .empty .empty) (.node 786 6029 .empty .empty)) (.node 789 6047 (.node 788 6043 .empty .empty) (.node 790 6053 .empty .empty))) (.node 795 6091 (.node 793 6079 (.node 792 6073 .empty .empty) (.node 794 6089 .empty .empty)) (.node 797 6113 (.node 796 6101 .empty .empty) (.node 798 6121 .empty .empty)))) (.node 807 6203 (.node 803 6163 (.node 801 6143 (.node 800 6133 .empty .empty) (.node 802 6151 .empty .empty)) (.node 805 6197 (.node 804 6173 .empty .empty) (.node 806 6199 .empty .empty))) (.node 811 6229 (.node 809 6217 (.node 808 6211 .empty .empty) (.node 810 6221 .empty .empty)) (.node 813 6257 (.node 812 6247 .empty .empty) .empty))))) (.node 845 6547 (.node 830 6367 (.node 822 6317 (.node 818 6287 (.node 816 6271 (.node 815 6269 .empty .empty) (.node 817 6277 .empty .empty)) (.node 820 6301 (.node 819 6299 .empty .empty) (.node 821 6311 .empty .empty))) (.node 826 6343 (.node 824 6329 (.node 823 6323 .empty .empty) (.node 825 6337 .empty .empty)) (.node 828 6359 (.node 827 6353 .empty .empty) (.node 829 6361 .empty .empty)))) (.node 838 6451 (.node 834 6397 (.node 832 6379 (.node 831 6373 .empty .empty) (.node 833 6389 .empty .empty)) (.node 836 6427 (.node 835 6421 .empty .empty) (.node 837 6449 .empty .empty))) (.node 842 6491 (.node 840 6473 (.node 839 6469 .empty .empty) (.node 841 6481 .empty .empty)) (.node 844 6529 (.node 843 6521 .empty .empty) .empty)))) (.node 861 6679 (.node 853 6599 (.node 849 6569 (.node 847 6553 (.node 846 6551 .empty .empty) (.node 848 6563 .empty .empty)) (.node 851 6577 (.node 850 6571 .empty .empty) (.node 852 6581 .empty .empty))) (.node 857 6653 (.node 855 6619 (.node 854 6607 .empty .empty) (.node 856 6637 .empty .empty)) (.node 859 6661 (.node 858 6659 .empty .empty) (.node 860 6673 .empty .empty)))) (.node 869 6737 (.node 865 6703 (.node 863 6691 (.node 862 6689 .empty .empty) (.node 864 6701 .empty .empty)) (.node 867 6719 (.node 866 6709 .empty .empty) (.node 868 6733 .empty .empty))) (.node 873 6781 (.node 871 6763 (.node 870 6761 .empty .empty) (.node 872 6779 .empty .empty)) (.node 875 6793 (.node 874 6791 .empty .empty) .empty)))))) (.node 939 7393 (.node 908 7069 (.node 892 6949 (.node 884 6869 (.node 880 6833 (.node 878 6827 (.node 877 6823 .empty .empty) (.node 879 6829 .empty .empty)) (.node 882 6857 (.node 881 6841 .empty .empty) (.node 883 6863 .empty .empty))) (.node 888 6907 (.node 886 6883 (.node 885 6871 .empty .empty) (.node 887 6899 .empty .empty)) (.node 890 6917 (.node 889 6911 .empty .empty) (.node 891 6947 .empty .empty)))) (.node 900 6997 (.node 896 6971 (.node 894 6961 (.node 893 6959 .empty .empty) (.node 895 6967 .empty .empty)) (.node 898 6983 (.node 897 6977 .empty .empty) (.node 899 6991 .empty .empty))) (.node 904 7027 (.node 902 7013 (.node 901 7001 .empty .empty) (.node 903 7019 .empty .empty)) (.node 906 7043 (.node 905 7039 .empty .empty) (.node 907 7057 .empty .empty))))) (.node 924 7229 (.node 916 7159 (.node 912 7121 (.node 910 7103 (.node 909 7079 .empty .empty) (.node 911 7109 .empty .empty)) (.node 914 7129 (.node 913 7127 .empty .empty) (.node 915 7151 .empty .empty))) (.node 920 7207 (.node 918 7187 (.node 917 7177 .empty .empty) (.node 919 7193 .empty .empty)) (.node 922 7213 (.node 921 7211 .empty .empty) (.node 923 7219 .empty .empty)))) (.node 932 7309 (.node 928 7253 (.node 926 7243 (.node 925 7237 .empty .empty) (.node 927 7247 .empty .empty)) (.node 930 7297 (.node 929 7283 .empty .empty) (.node 931 7307 .empty .empty))) (.node 936 7349 (.node 934 7331 (.node 933 7321 .empty .empty) (.node 935 7333 .empty .empty)) (.node 938 7369 (.node 937 7351 .empty .empty) .empty))))) (.node 970 7643 (.node 955 7537 (.node 947 7481 (.node 943 7451 (.node 941 7417 (.node 940 7411 .empty .empty) (.node 942 7433 .empty .empty)) (.node 945 7459 (.node 944 7457 .empty .empty) (.node 946 7477 .empty .empty))) (.node 951 7507 (.node 949 7489 (.node 948 7487 .empty .empty) (.node 950 7499 .empty .empty)) (.node 953 7523 (.node 952 7517 .empty .empty) (.node 954 7529 .empty .empty)))) (.node 963 7583 (.node 959 7559 (.node 957 7547 (.node 956 7541 .empty .empty) (.node 958 7549 .empty .empty)) (.node 961 7573 (.node 960 7561 .empty .empty) (.node 962 7577 .empty .empty))) (.node 967 7607 (.node 965 7591 (.node 964 7589 .empty .empty) (.node 966 7603 .empty .empty)) (.node 969 7639 (.node 968 7621 .empty .empty) .empty)))) (.node 986 7789 (.node 978 7703 (.node 974 7681 (.node 972 7669 (.node 971 7649 .empty .empty) (.node 973 7673 .empty .empty)) (.node 976 7691 (.node 975 7687 .empty .empty) (.node 977 7699 .empty .empty))) (.node 982 7741 (.node 980 7723 (.node 979 7717 .empty .empty) (.node 981 7727 .empty .empty)) (.node 984 7757 (.node 983 7753 .empty .empty) (.node 985 7759 .empty .empty)))) (.node 994 7873 (.node 990 7829 (.node 988 7817 (.node 987 7793 .empty .empty) (.node 989 7823 .empty .empty)) (.node 992 7853 (.node 991 7841 .empty .empty) (.node 993 7867 .empty .empty))) (.node 998 7901 (.node 996 7879 (.node 995 7877 .empty .empty) (.node 997 7883 .empty .empty)) (.node 1000 7919 (.node 999 7907 .empty .empty) .empty)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def hPrSeg0 : PLift (SegmentRank.scanPrSeg0 (PrimeSieve.primeMask 2 16384) 0 0 prSeg0Targets = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def hPrTreeEq : PLift (prTree.toList = prSeg0Targets.map (fun p => (p.1, 2 + p.2))) :=
  ⟨by decide +kernel⟩

private theorem hPrTree :
    ∀ pair ∈ prTree.toList, OMA.S_oeis_a237614.pr pair.1 = pair.2 := by
  have h0 : (0 : Nat) = Nat.primeCounting' (2 + 0) := by decide
  have hseg := SegmentRank.scanPrSeg0_sound prSeg0Targets 0 0 (by omega) h0 (by simpa using hPrSeg0.down)
  intro pair hmem
  rw [hPrTreeEq.down, List.mem_map] at hmem
  rcases hmem with ⟨orig, horig, rfl⟩
  exact hseg orig horig

private def batchData0 : List (Nat × List (Nat × Nat × Nat)) := [(1900, [(1,1,0), (2,2,3), (3,2,5), (4,2,7), (9,3,26), (5,6,29), (10,3,29), (11,3,32), (8,7,55), (6,11,65), (7,11,76), (12,8,95), (24,4,95), (25,4,99), (15,8,119), (30,4,119), (13,13,168), (14,13,181), (21,9,188), (23,9,206), (16,14,223), (17,14,237), (18,14,251), (22,15,329), (33,10,329), (66,5,329), (67,5,334), (34,10,339), (68,5,339), (35,10,349), (70,5,349), (71,5,354), (36,10,359), (72,5,359), (51,11,560), (53,11,582), (27,22,593), (54,11,593), (55,11,604), (28,22,615), (56,11,615), (19,33,626), (57,11,626), (59,11,648), (20,33,659), (60,11,659), (43,17,730), (44,17,747), (45,17,764), (42,24,1007), (84,12,1007), (168,6,1007), (90,12,1079), (180,6,1079), (26,42,1091), (91,12,1091), (182,6,1091), (31,36,1115), (62,18,1115), (93,12,1115), (186,6,1115), (187,6,1121), (47,24,1127), (94,12,1127), (188,6,1127), (63,18,1133), (189,6,1133), (29,43,1246), (41,31,1270), (37,38,1405), (74,19,1405), (38,38,1443), (76,19,1443), (39,38,1481), (78,19,1481), (40,38,1519), (80,19,1519), (85,19,1614), (86,19,1633), (140,13,1819), (141,13,1832), (61,33,2012), (52,40,2079), (104,20,2079), (109,20,2179), (87,27,2348), (49,55,2694), (46,62,2851), (437,7,3058), (73,42,3065), (146,21,3065), (219,14,3065), (438,7,3065), (439,7,3072), (88,35,3079), (110,28,3079), (220,14,3079), (440,7,3079), (147,21,3086), (441,7,3086), (221,14,3093), (442,7,3093), (32,99,3167), (58,57,3305), (50,80,3999), (82,51,4181), (197,22,4333), (99,44,4355), (198,22,4355), (199,22,4377), (124,37,4587), (126,37,4661), (64,83,5311), (103,53,5458), (75,76,5699), (150,38,5699), (95,61,5794), (155,38,5889), (261,23,6002), (263,23,6048), (265,23,6094), (120,54,6479), (211,31,6540), (97,70,6789), (98,70,6859), (89,78,6941), (178,39,6941), (100,70,6999), (153,47,7190), (134,55,7369), (121,63,7622), (77,103,7930), (81,104,8423), (117,72,8423), (351,24,8423), (151,56,8455), (529,16,8463), (353,24,8471), (48,194,9311), (96,97,9311), (119,81,9638), (133,73,9708), (135,73,9854), (209,49,10240), (106,98,10387), (212,49,10387), (129,82,10577), (258,41,10577), (259,41,10618), (65,164,10659), (130,82,10659), (260,41,10659), (131,82,10741), (262,41,10741), (69,156,10763), (167,66,11021), (334,33,11021), (112,99,11087), (336,33,11087), (337,33,11120), (196,58,11367), (139,83,11536), (156,75,11699), (234,50,11699), (468,25,11699), (469,25,11724), (92,134,12327), (184,67,12327), (154,84,12935), (308,42,12935), (309,42,12977), (311,42,13061), (157,84,13187), (314,42,13187), (83,160,13279), (125,110,13749), (208,68,14143), (416,34,14143), (832,17,14143), (159,94,14945), (195,77,15014), (127,120,15239), (254,60,15239), (113,137,15480), (373,43,16038), (79,207,16352), (237,69,16352)]), (1612, [(174,95,145), (108,156,463), (162,104,463), (216,78,463), (324,52,463), (648,26,463), (164,104,671), (328,52,671), (656,26,671), (101,174,1189), (202,87,1189), (190,96,1855), (191,96,1951), (111,166,2041), (128,150,2815), (122,159,3013), (183,106,3013), (366,53,3013), (371,53,3278), (176,115,3855), (165,124,4075), (330,62,4075), (105,195,4090), (137,151,4302), (203,107,5336), (102,214,5443), (204,107,5443), (166,134,5859), (523,45,7150), (225,108,7915), (270,90,7915), (300,81,7915), (450,54,7915), (540,45,7915), (675,36,7915), (900,27,7915), (145,172,8555), (138,181,8593), (173,145,8700), (200,127,9015), (118,218,9339), (236,109,9339), (144,182,9823), (288,91,9823), (289,91,9914), (372,73,10771), (427,64,10943), (251,110,11225), (502,55,11225), (160,174,11455), (509,55,11610), (511,55,11720), (181,156,11851), (142,202,12299), (284,101,12299), (318,92,12871), (636,46,12871), (249,120,13495), (116,259,13659), (406,74,13659), (812,37,13659), (409,74,13881), (818,37,13881), (301,102,14317), (158,205,16005)]), (1539, [(235,140,131), (294,112,159), (392,84,159), (588,56,159), (107,308,187), (395,84,411), (224,160,3071), (132,273,3267), (169,217,3904), (280,132,4191), (560,66,4191), (561,66,4257), (171,217,4338), (123,302,4377), (246,151,4377), (257,152,6295), (514,76,6295), (229,171,6390), (687,57,6390), (172,228,6447), (344,114,6447), (516,76,6447), (688,57,6447), (115,342,6561), (207,190,6561), (230,171,6561), (345,114,6561), (414,95,6561), (690,57,6561), (148,266,6599), (296,133,6599), (518,76,6599), (415,95,6656), (346,114,6675), (519,76,6675), (692,57,6675), (327,124,7779), (213,191,7914), (214,191,8105), (477,86,8253), (479,86,8425), (271,153,8694), (136,306,8847), (272,153,8847), (275,153,9306), (276,153,9459), (266,163,10589), (907,48,10767), (227,192,10815), (454,96,10815), (908,48,10815), (911,48,10959), (163,269,11078), (355,125,11606), (583,77,12122), (292,154,12199), (584,77,12199), (278,164,12823), (177,261,13428), (531,87,13428), (244,194,14567), (488,97,14567), (245,194,14761), (490,97,14761), (492,97,14955), (493,97,15052), (709,68,15443), (279,175,16056)]), (1492, [(460,107,67), (338,146,195), (339,146,341), (222,224,575), (223,224,799), (185,273,1352), (432,117,1391), (201,254,1901), (402,127,1901), (238,215,2017), (591,88,2855), (360,147,3767), (541,98,3865), (114,471,4541), (342,157,4541), (250,216,4847), (500,108,4847), (461,118,5245), (922,59,5245), (295,187,6012), (210,266,6707), (813,69,6944), (161,355,8002), (367,158,8833), (734,79,8833), (735,79,8912), (370,158,9307), (740,79,9307), (349,168,9479), (333,178,10121), (666,89,10121), (317,188,10443), (605,99,10742), (553,109,11124), (179,337,11170), (470,129,11477), (364,169,12363), (194,318,12539), (388,159,12539), (233,269,13524), (152,419,14535), (497,130,15457), (923,70,15457), (359,180,15467), (718,90,15467), (431,150,15497), (647,100,15547), (719,90,15557), (809,80,15567)]), (1466, [(247,271,1400), (231,291,1684), (428,161,3371), (457,151,3470), (491,141,3694), (629,111,4282), (315,222,4393), (630,111,4393), (217,323,4554), (218,323,4877), (226,313,5201), (701,101,5264), (702,101,5365), (352,202,5567), (704,101,5567), (228,313,5827), (374,192,6271), (357,202,6577), (714,101,6577), (149,485,6728), (797,91,6990), (799,91,7172), (206,354,7387), (905,81,7768), (302,243,7849), (453,162,7849), (906,81,7849), (332,223,8499), (252,294,8551), (143,528,9967), (286,264,9967), (572,132,9967), (628,122,11079), (215,367,13368), (325,245,14088), (326,245,14333), (876,92,15055)]), (1430, [(681,123,1842), (304,277,2287), (434,195,2709), (243,349,2886), (551,154,2933), (232,370,3919), (464,185,3919), (399,216,4263), (401,216,4695), (192,453,5055), (847,103,5320), (853,103,5938), (854,103,6041), (329,268,6251), (658,134,6251), (585,155,8754), (975,93,8754), (253,362,9665), (287,321,10206), (527,176,10831), (291,321,11490), (240,394,12639), (480,197,12639), (383,249,13446), (384,249,13695), (576,166,13695), (273,353,14448), (375,260,15579), (625,156,15579), (268,364,15631), (938,104,15631), (205,479,16274)]), (1408, [(789,125,320), (790,125,445), (306,323,533), (793,125,820), (290,344,1455), (321,313,2168), (285,355,2870), (545,188,4155), (546,188,4343), (193,533,4564), (358,305,10885), (175,632,12295), (350,316,12295), (700,158,12295), (811,137,12802), (481,232,13287), (962,116,13287), (343,327,13856), (323,348,14099), (969,116,14099), (397,285,14840), (773,148,16099)]), (1404, [(418,275,261), (573,201,484), (574,201,685), (255,455,1336), (914,127,1389), (379,307,1664), (623,191,4304), (312,382,4495), (624,191,4495), (537,223,5062), (269,446,5285), (538,223,5285), (475,255,6436), (297,415,8566), (298,415,8981), (686,181,9477), (310,405,10861), (277,459,12454), (322,395,12501), (385,331,12746), (293,438,13645), (241,534,14005), (482,267,14005), (635,203,14216), (549,235,14326), (637,203,14622), (347,374,15089), (313,417,15832), (939,139,15832), (408,321,16279), (612,214,16279)]), (1381, [(723,182,513), (725,182,877), (589,225,1452), (889,150,2277), (483,279,3684), (419,322,3845), (838,161,3845), (663,204,4179), (281,483,4650), (843,161,4650), (552,247,5271), (669,204,5403), (335,408,5607), (670,204,5607), (671,204,5811), (473,290,6097), (393,355,8442), (619,226,8821), (766,183,9105), (505,280,10327), (274,517,10585), (506,280,10607), (508,280,11167), (949,151,12226), (256,561,12543), (435,335,14652), (520,281,15047), (413,357,16368)]), (1368, [(248,595,103), (620,238,103), (621,238,341), (463,325,3018), (376,401,3319), (559,271,4032), (562,271,4845), (741,206,5189), (742,206,5395), (651,239,8132), (600,261,9143), (601,261,9404), (581,272,10575), (522,305,11753), (170,937,11833), (305,523,12058), (507,316,12755), (368,436,12991), (736,218,12991), (599,273,16070)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB0 : PLift (SegmentRank.checkSegsFrom prTree 0 0 batchData0 15000 = true) := ⟨by decide +kernel⟩

private def batchData1 : List (Nat × List (Nat × Nat × Nat)) := [(1357, [(578,284,311), (386,426,595), (579,284,595), (558,295,769), (422,394,2427), (844,197,2427), (264,635,3799), (615,274,4669), (498,340,5479), (456,373,6247), (348,494,8071)]), (1347, [(568,320,1535), (592,309,2703), (639,287,3168), (389,475,4550), (839,221,5194), (940,199,6835), (458,409,7097), (303,619,7332), (242,786,9987), (664,288,11007), (363,532,12891), (484,399,12891), (726,266,12891), (567,344,14823), (882,222,15579)]), (1341, [(377,522,185), (633,311,254), (407,489,2414), (316,634,3735), (603,334,4793), (404,501,5795), (606,334,5795), (424,479,6487), (390,524,7751), (707,290,8421), (354,580,8711), (472,435,8711), (708,290,8711), (299,692,10299), (598,346,10299), (448,469,13503), (784,268,13503), (524,402,14039), (786,268,14039), (365,581,15456), (679,313,15918)]), (1334, [(772,280,3167), (965,224,3167), (697,314,5865), (425,516,6307), (850,258,6307), (391,573,11050), (587,382,11241), (609,371,12946), (411,551,13468), (380,596,13487), (721,315,14122), (631,360,14167), (459,495,14212), (632,360,14527)]), (1316, [(893,259,1910), (267,867,2112), (627,372,3867), (650,361,5273), (361,655,7078), (617,384,7551), (489,486,8277), (398,599,9025), (918,260,9303), (282,848,9759), (815,294,10233), (443,543,11172), (564,430,13143)]), (1305, [(659,374,705), (403,612,875), (806,306,875), (382,646,1011), (501,499,4238), (761,329,4608), (796,318,7367), (396,648,10847), (594,432,10847), (471,546,11405), (942,273,11405), (943,273,11678), (782,330,12299), (239,1081,12598), (783,330,12629), (785,330,13289), (485,535,13714), (737,353,14400), (819,319,15500), (695,376,15559)]), (1318, [(445,593,1740), (597,445,3520), (319,833,3582), (283,947,5856), (913,297,9016), (720,377,9295), (378,720,10015), (486,560,10015), (341,800,10655), (682,400,10655), (569,480,10975), (683,400,11055), (320,858,12415), (960,286,12415), (836,332,15407), (476,584,15839)]), (1289, [(941,298,1889), (356,791,3067), (452,631,6683), (542,528,7647), (430,666,7851), (860,333,7851), (925,310,8221), (642,448,9087), (667,437,12950), (691,426,15837)]), (1292, [(487,611,2644), (760,392,3007), (999,300,4787), (848,358,8671), (986,312,12719), (400,775,15087), (340,914,15847)]), (1324, [(369,845,508), (543,579,3100), (749,429,10024), (534,603,10705), (652,499,14051), (739,441,14602), (575,569,15878)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB1 : PLift (SegmentRank.checkSegsFrom prTree 10 15000 batchData1 28223 = true) := ⟨by decide +kernel⟩

private def batchData2 : List (Nat × List (Nat × Nat × Nat)) := [(1281, [(577,569,632), (604,546,2103), (678,488,3183), (499,675,9144), (616,547,9271), (917,373,14360), (626,548,15367)]), (1285, [(495,700,2435), (550,630,2435), (660,525,2435), (825,420,2435), (990,350,2435), (381,910,2645), (762,455,2645), (610,572,4855), (602,584,7503), (685,514,8025), (595,596,10555), (699,515,15920), (362,995,16125)]), (1266, [(751,480,31), (881,410,761), (724,504,4447), (433,844,5003), (866,422,5003), (867,422,5425), (449,821,8180), (517,716,9723), (794,470,12731)]), (1280, [(387,976,879), (950,400,3167), (539,706,3701), (654,589,8373), (798,483,8601), (756,519,15531)]), (1244, [(565,696,23), (521,755,138), (515,767,1788), (957,413,2024), (582,685,5453), (423,945,6518), (705,567,6518), (394,1016,7087), (788,508,7087), (771,520,7703), (727,556,10995), (645,627,11198), (429,947,13046)]), (1272, [(887,462,193), (533,770,809), (754,545,1329), (655,628,1739), (712,581,4071), (548,759,6331), (817,510,7069), (689,605,7244), (677,617,8108), (646,653,12237)]), (1275, [(513,832,831), (768,559,3327), (547,785,3410), (953,452,4771), (478,904,6127), (956,452,6127), (774,559,6681), (959,452,7483), (544,797,7583), (421,1035,9750), (593,738,11649), (410,1072,13535), (820,536,13535), (821,536,14071), (822,536,14607), (447,989,16098)]), (1242, [(792,560,1151), (763,584,3223), (937,477,4580), (496,907,7503), (859,525,8606), (823,549,9458), (933,490,14801), (426,1076,16007), (852,538,16007), (417,1100,16331), (556,825,16331), (834,550,16331)]), (1259, [(973,479,7314), (780,599,8467), (851,551,10148), (753,623,10366), (580,815,13947)]), (1256, [(446,1067,745), (703,684,5715), (590,816,6303), (680,708,6303), (757,636,6315), (444,1106,15927), (888,553,15927)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB2 : PLift (SegmentRank.checkSegsFrom prTree 20 28223 batchData2 40883 = true) := ⟨by decide +kernel⟩

private def batchData3 : List (Nat × List (Nat × Nat × Nat)) := [(1249, [(869,578,10761), (307,1638,11345), (614,819,11345), (996,506,12455)]), (1258, [(828,615,1315), (845,603,1630), (884,579,3931), (638,809,8237), (710,737,15365)]), (1232, [(862,617,7565), (722,738,8547), (901,593,10004), (791,678,12009)]), (1237, [(936,582,4079), (466,1177,7809), (871,631,8928)]), (1229, [(649,863,3030), (467,1204,5211), (693,815,7738), (745,767,14358)]), (1252, [(530,1084,1079), (897,646,6021), (991,585,6294), (898,646,6667), (878,671,15697)]), (1229, [(512,1160,4095), (640,928,4095), (462,1295,8465), (891,672,8927), (672,892,9599), (571,1051,10296), (849,709,12116), (420,1443,16235)]), (1236, [(465,1309,2476), (746,820,5511), (634,967,6869), (928,661,7199), (865,710,7941), (644,955,8811), (586,1053,10849), (886,698,12219), (777,796,12283), (436,1421,13347), (744,833,13543), (474,1311,15205)]), (1195, [(525,1189,1632), (879,711,2376), (765,822,6237), (829,761,8276), (405,1559,8802), (731,872,14839), (504,1265,14967)]), (1228, [(992,652,7807), (331,1956,8459), (993,652,8459), (716,911,13299)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB3 : PLift (SegmentRank.checkSegsFrom prTree 30 40883 batchData3 53228 = true) := ⟨by decide +kernel⟩

private def batchData4 : List (Nat × List (Nat × Nat × Nat)) := [(1211, [(661,998,4317), (980,678,9079)]), (1233, [(896,753,2943), (570,1185,3705), (855,790,3705), (566,1198,6323), (526,1297,10477), (778,877,10561)]), (1212, [(961,717,908), (808,853,1095), (613,1125,1496), (981,705,3476), (528,1311,4079), (983,705,4886), (769,903,6278), (954,730,8291), (955,730,9021), (841,829,9060), (764,916,11695), (674,1040,12831)]), (1212, [(715,991,4052)]), (1228, [(673,1080,5943), (775,944,10703), (776,944,11647)]), (1185, [(916,808,2847), (827,895,2884), (963,771,5192), (951,784,8303), (872,859,11767), (972,772,13103)]), (1228, [(711,1072,8527), (510,1496,9295), (816,935,9295)]), (1210, [(801,974,10125), (728,1074,11823)]), (1215, [(412,1912,1311), (755,1050,6317), (451,1763,8680), (563,1413,9086)]), (1186, [(503,1602,2989), (730,1115,11133), (929,877,11916), (920,890,15983)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB4 : PLift (SegmentRank.checkSegsFrom prTree 40 53228 batchData4 65348 = true) := ⟨by decide +kernel⟩

private def batchData5 : List (Nat × List (Nat × Nat × Nat)) := [(1222, [(944,878,9631), (684,1217,13227), (622,1343,16145)]), (1193, [(455,1846,4345), (536,1570,5935), (555,1520,8015), (611,1382,8817), (833,1018,12409)]), (1207, [(987,868,4747), (842,1019,6029), (770,1120,10431)]), (1199, [(831,1045,42), (657,1322,201)]), (1188, [(607,1463,3304), (837,1073,13364)]), (1190, [(795,1137,2794), (874,1036,4343)]), (1200, [(750,1227,2745), (653,1417,7796), (662,1405,12605)]), (1181, [(554,1698,6803), (978,963,7925), (830,1141,13141)]), (1186, [(676,1422,10999), (743,1295,11912), (696,1384,12991)]), (1165, [(875,1105,218), (979,991,3532), (804,1207,3771), (926,1055,10273)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB5 : PLift (SegmentRank.checkSegsFrom prTree 50 65348 batchData5 77279 = true) := ⟨by decide +kernel⟩

private def batchData6 : List (Nat × List (Nat × Nat × Nat)) := [(1181, [(668,1476,2927), (767,1299,13292)]), (1207, [(787,1274,3213)]), (1178, [(968,1059,9303), (924,1110,9831)]), (1180, [(494,2094,2243), (988,1047,2243), (608,1712,8703)]), (1159, [(890,1190,10523)]), (1195, []), (1179, [(970,1115,205), (863,1270,14665), (807,1360,16175)]), (1198, [(535,2053,626)]), (1162, [(976,1143,1455), (966,1156,2583), (733,1529,6644)]), (1165, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB6 : PLift (SegmentRank.checkSegsFrom prTree 60 77279 batchData6 89083 = true) := ⟨by decide +kernel⟩

private def batchData7 : List (Nat × List (Nat × Nat × Nat)) := [(1205, [(835,1378,3749), (643,1790,4089), (964,1198,7991), (706,1636,8135), (858,1353,13993)]), (1178, [(781,1509,15264)]), (1189, [(748,1587,7427)]), (1139, [(868,1396,15695)]), (1170, []), (1149, [(904,1373,12391)]), (1178, []), (1169, [(997,1271,5618), (532,2401,15763)]), (1167, [(948,1350,1847), (985,1312,14367)]), (1159, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB7 : PLift (SegmentRank.checkSegsFrom prTree 70 89083 batchData7 100786 = true) := ⟨by decide +kernel⟩

private def batchData8 : List (Nat × List (Nat × Nat × Nat)) := [(1167, [(856,1549,15223)]), (1156, [(892,1498,9111)]), (1139, [(800,1681,1311), (826,1629,2065), (557,2439,15034)]), (1160, [(732,1866,6039)]), (1157, [(857,1606,85), (994,1398,13355)]), (1173, [(931,1503,6652)]), (1132, []), (1186, []), (1157, [(883,1638,4561), (803,1809,10834)]), (1150, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB8 : PLift (SegmentRank.checkSegsFrom prTree 80 100786 batchData8 112363 = true) := ⟨by decide +kernel⟩

private def batchData9 : List (Nat × List (Nat × Nat × Nat)) := [(1165, []), (1172, [(694,2154,3931), (814,1839,6001), (895,1682,14445)]), (1142, [(902,1683,10737)]), (1131, [(947,1619,9480)]), (1147, [(909,1699,4294), (885,1752,10423), (952,1634,15471)]), (1148, []), (1123, []), (1159, []), (1132, []), (1159, [(877,1865,13588)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB9 : PLift (SegmentRank.checkSegsFrom prTree 90 112363 batchData9 123841 = true) := ⟨by decide +kernel⟩

private def batchData10 : List (Nat × List (Nat × Nat × Nat)) := [(1131, []), (1157, [(641,2582,277), (665,2504,10375), (919,1815,13200)]), (1136, [(935,1789,1546)]), (1148, []), (1137, [(779,2204,12979)]), (1116, [(596,2896,5695), (946,1834,14643)]), (1170, []), (1102, []), (1148, [(802,2210,2947)]), (1141, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB10 : PLift (SegmentRank.checkSegsFrom prTree 100 123841 batchData10 135227 = true) := ⟨by decide +kernel⟩

private def batchData11 : List (Nat × List (Nat × Nat × Nat)) := [(1134, []), (1163, []), (1106, [(618,2991,13429), (729,2537,14464)]), (1172, []), (1128, [(864,2179,14879)]), (1141, []), (1139, [(873,2181,3468)]), (1138, []), (1133, [(759,2559,8968)]), (1124, [(910,2159,14993)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB11 : PLift (SegmentRank.checkSegsFrom prTree 110 135227 batchData11 146605 = true) := ⟨by decide +kernel⟩

private def batchData12 : List (Nat × List (Nat × Nat × Nat)) := [(1100, []), (1153, [(805,2470,5885)]), (1147, []), (1123, [(932,2163,683)]), (1124, []), (1132, [(698,2947,9005)]), (1115, [(713,2908,9019)]), (1112, [(974,2142,5539)]), (1131, [(934,2251,5281), (738,2858,12051), (998,2117,15613)]), (1138, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB12 : PLift (SegmentRank.checkSegsFrom prTree 120 146605 batchData12 157880 = true) := ⟨by decide +kernel⟩

private def batchData13 : List (Nat × List (Nat × Nat × Nat)) := [(1125, [(840,2551,12919)]), (1139, [(967,2228,8171)]), (1117, [(921,2350,1661), (995,2189,15366)]), (1112, []), (1115, []), (1110, []), (1106, [(758,2952,9391), (870,2573,10285)]), (1145, [(846,2655,1521)]), (1138, []), (1097, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB13 : PLift (SegmentRank.checkSegsFrom prTree 130 157880 batchData13 169084 = true) := ⟨by decide +kernel⟩

private def batchData14 : List (Nat × List (Nat × Nat × Nat)) := [(1124, [(899,2565,12174)]), (1084, []), (1118, []), (1104, []), (1107, [(927,2557,11042)]), (1140, []), (1100, []), (1114, []), (1107, [(894,2726,12211)]), (1115, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB14 : PLift (SegmentRank.checkSegsFrom prTree 140 169084 batchData14 180197 = true) := ⟨by decide +kernel⟩

private def batchData15 : List (Nat × List (Nat × Nat × Nat)) := [(1114, []), (1109, [(971,2552,4007)]), (1116, []), (1098, []), (1132, []), (1100, []), (1109, [(989,2600,15495)]), (1136, []), (1099, []), (1098, [(747,3493,4214)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB15 : PLift (SegmentRank.checkSegsFrom prTree 150 180197 batchData15 191308 = true) := ⟨by decide +kernel⟩

private def batchData16 : List (Nat × List (Nat × Nat × Nat)) := [(1118, []), (1115, []), (1101, []), (1104, []), (1115, []), (1146, []), (1055, []), (1106, []), (1110, [(915,3012,3467), (880,3136,7167)]), (1098, [(717,3866,3025)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB16 : PLift (SegmentRank.checkSegsFrom prTree 160 191308 batchData16 202376 = true) := ⟨by decide +kernel⟩

private def batchData17 : List (Nat × List (Nat × Nat × Nat)) := [(1094, [(810,3456,14079)]), (1143, []), (1118, []), (1112, []), (1094, []), (1077, []), (1092, []), (1099, []), (1100, []), (1085, [(958,3067,5449)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB17 : PLift (SegmentRank.checkSegsFrom prTree 170 202376 batchData17 213390 = true) := ⟨by decide +kernel⟩

private def batchData18 : List (Nat × List (Nat × Nat × Nat)) := [(1102, []), (1102, [(903,3291,6268)]), (1109, []), (1104, []), (1075, []), (1091, []), (1078, []), (1114, [(945,3258,15001), (861,3577,15988)]), (1119, []), (1074, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB18 : PLift (SegmentRank.checkSegsFrom prTree 180 213390 batchData18 224358 = true) := ⟨by decide +kernel⟩

private def batchData19 : List (Nat × List (Nat × Nat × Nat)) := [(1106, []), (1085, []), (1092, []), (1113, []), (1108, []), (1122, []), (1093, []), (1105, []), (1093, []), (1095, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB19 : PLift (SegmentRank.checkSegsFrom prTree 190 224358 batchData19 235370 = true) := ⟨by decide +kernel⟩

private def batchData20 : List (Nat × List (Nat × Nat × Nat)) := [(1096, []), (1078, []), (1092, []), (1089, []), (1052, []), (1096, [(930,3628,15319)]), (1105, []), (1091, []), (1098, []), (1115, [(982,3492,4887)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB20 : PLift (SegmentRank.checkSegsFrom prTree 200 235370 batchData20 246282 = true) := ⟨by decide +kernel⟩

private def batchData21 : List (Nat × List (Nat × Nat × Nat)) := [(1083, []), (1064, []), (1039, []), (1094, []), (1066, []), (1059, []), (1077, []), (1103, []), (1077, [(752,4751,1039)]), (1081, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB21 : PLift (SegmentRank.checkSegsFrom prTree 210 246282 batchData21 257025 = true) := ⟨by decide +kernel⟩

private def batchData22 : List (Nat × List (Nat × Nat × Nat)) := [(1117, []), (1102, [(912,3984,12543)]), (1041, []), (1093, []), (1102, []), (1102, []), (1079, []), (1112, []), (1083, []), (1052, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB22 : PLift (SegmentRank.checkSegsFrom prTree 220 257025 batchData22 267908 = true) := ⟨by decide +kernel⟩

private def batchData23 : List (Nat × List (Nat × Nat × Nat)) := [(1076, []), (1071, []), (1103, []), (1086, []), (1093, []), (1057, []), (1073, []), (1103, [(977,3975,566)]), (1069, []), (1098, [(824,4768,13055)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB23 : PLift (SegmentRank.checkSegsFrom prTree 230 267908 batchData23 278737 = true) := ⟨by decide +kernel⟩

private def batchData24 : List (Nat × List (Nat × Nat × Nat)) := [(1084, []), (1061, []), (1073, []), (1037, []), (1081, []), (1089, []), (1122, []), (1062, []), (1084, []), (1081, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB24 : PLift (SegmentRank.checkSegsFrom prTree 240 278737 batchData24 289511 = true) := ⟨by decide +kernel⟩

private def batchData25 : List (Nat × List (Nat × Nat × Nat)) := [(1083, []), (1046, []), (1050, []), (1087, []), (1070, []), (1100, []), (1085, []), (1069, []), (1060, []), (1075, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB25 : PLift (SegmentRank.checkSegsFrom prTree 250 289511 batchData25 300236 = true) := ⟨by decide +kernel⟩

private def batchData26 : List (Nat × List (Nat × Nat × Nat)) := [(1062, []), (1053, []), (1070, []), (1052, []), (1089, []), (1045, []), (1090, []), (1061, []), (1049, []), (1096, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB26 : PLift (SegmentRank.checkSegsFrom prTree 260 300236 batchData26 310903 = true) := ⟨by decide +kernel⟩

private def batchData27 : List (Nat × List (Nat × Nat × Nat)) := [(1098, []), (1084, []), (1076, []), (1099, []), (1064, []), (1044, []), (1040, []), (1085, []), (1076, []), (1065, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB27 : PLift (SegmentRank.checkSegsFrom prTree 270 310903 batchData27 321634 = true) := ⟨by decide +kernel⟩

private def batchData28 : List (Nat × List (Nat × Nat × Nat)) := [(1065, []), (1079, []), (1058, []), (1056, []), (1060, []), (1089, []), (1075, []), (1061, []), (1080, []), (1052, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB28 : PLift (SegmentRank.checkSegsFrom prTree 280 321634 batchData28 332309 = true) := ⟨by decide +kernel⟩

private def batchData29 : List (Nat × List (Nat × Nat × Nat)) := [(1059, []), (1053, []), (1050, []), (1066, []), (1063, []), (1077, []), (1065, []), (1073, []), (1096, []), (1067, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB29 : PLift (SegmentRank.checkSegsFrom prTree 290 332309 batchData29 342978 = true) := ⟨by decide +kernel⟩

private def batchData30 : List (Nat × List (Nat × Nat × Nat)) := [(1054, []), (1074, []), (1068, []), (1085, []), (1067, []), (1047, []), (1071, []), (1043, []), (1065, []), (1058, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB30 : PLift (SegmentRank.checkSegsFrom prTree 300 342978 batchData30 353610 = true) := ⟨by decide +kernel⟩

private def batchData31 : List (Nat × List (Nat × Nat × Nat)) := [(1068, [(1000,5085,5959)]), (1042, []), (1061, []), (1073, []), (1053, []), (1045, []), (1043, []), (1080, []), (1065, []), (1055, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB31 : PLift (SegmentRank.checkSegsFrom prTree 310 353610 batchData31 364195 = true) := ⟨by decide +kernel⟩

private def batchData32 : List (Nat × List (Nat × Nat × Nat)) := [(1073, []), (1070, []), (1052, []), (1067, []), (1036, []), (1071, []), (1053, []), (1046, []), (1082, []), (1033, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB32 : PLift (SegmentRank.checkSegsFrom prTree 320 364195 batchData32 374778 = true) := ⟨by decide +kernel⟩

private def batchData33 : List (Nat × List (Nat × Nat × Nat)) := [(1062, []), (1063, []), (1054, []), (1057, []), (1047, []), (1052, []), (1045, []), (1060, []), (1032, []), (1061, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB33 : PLift (SegmentRank.checkSegsFrom prTree 330 374778 batchData33 385311 = true) := ⟨by decide +kernel⟩

private def batchData34 : List (Nat × List (Nat × Nat × Nat)) := [(1049, []), (1048, []), (1052, []), (1053, []), (1031, []), (1037, []), (1045, []), (1084, []), (1062, []), (1045, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB34 : PLift (SegmentRank.checkSegsFrom prTree 340 385311 batchData34 395817 = true) := ⟨by decide +kernel⟩

private def batchData35 : List (Nat × List (Nat × Nat × Nat)) := [(1051, []), (1039, []), (1042, []), (1039, []), (1064, []), (1042, []), (1053, []), (1032, []), (1059, []), (1077, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB35 : PLift (SegmentRank.checkSegsFrom prTree 350 395817 batchData35 406315 = true) := ⟨by decide +kernel⟩

private def batchData36 : List (Nat × List (Nat × Nat × Nat)) := [(1077, []), (1067, []), (1048, []), (1047, []), (1035, []), (1040, []), (1066, []), (1076, []), (1010, []), (1044, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB36 : PLift (SegmentRank.checkSegsFrom prTree 360 406315 batchData36 416825 = true) := ⟨by decide +kernel⟩

private def batchData37 : List (Nat × List (Nat × Nat × Nat)) := [(1048, []), (1026, []), (1078, []), (1039, []), (1047, []), (1056, []), (1053, []), (1013, []), (1074, []), (1017, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB37 : PLift (SegmentRank.checkSegsFrom prTree 370 416825 batchData37 427276 = true) := ⟨by decide +kernel⟩

private def batchData38 : List (Nat × List (Nat × Nat × Nat)) := [(1059, []), (1052, [(984,6355,11015)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB38 : PLift (SegmentRank.checkSegsFrom prTree 380 427276 batchData38 429387 = true) := ⟨by decide +kernel⟩

private def allCollectedN : List Nat :=
  SegmentRank.collectN batchData0 ++
  SegmentRank.collectN batchData1 ++
  SegmentRank.collectN batchData2 ++
  SegmentRank.collectN batchData3 ++
  SegmentRank.collectN batchData4 ++
  SegmentRank.collectN batchData5 ++
  SegmentRank.collectN batchData6 ++
  SegmentRank.collectN batchData7 ++
  SegmentRank.collectN batchData8 ++
  SegmentRank.collectN batchData9 ++
  SegmentRank.collectN batchData10 ++
  SegmentRank.collectN batchData11 ++
  SegmentRank.collectN batchData12 ++
  SegmentRank.collectN batchData13 ++
  SegmentRank.collectN batchData14 ++
  SegmentRank.collectN batchData15 ++
  SegmentRank.collectN batchData16 ++
  SegmentRank.collectN batchData17 ++
  SegmentRank.collectN batchData18 ++
  SegmentRank.collectN batchData20 ++
  SegmentRank.collectN batchData21 ++
  SegmentRank.collectN batchData22 ++
  SegmentRank.collectN batchData23 ++
  SegmentRank.collectN batchData31 ++
  SegmentRank.collectN batchData38

private theorem hAllN :
    ∀ n ∈ allCollectedN, ∃ k : Nat, 0 < k ∧ k < OMA.S_oeis_a237614.pr n ∧
      n ∣ Nat.primeCounting (k * n) := by
  have hR0 : (0 : Nat) = Nat.primeCounting' (2 + 16384 * 0) := by decide
  have ⟨hR1, hT0⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 0) (curRank := 0) (batch := batchData0) (finalRank := 15000) (by decide) hR0 segB0.down
  have ⟨hR2, hT1⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 10) (curRank := 15000) (batch := batchData1) (finalRank := 28223) (by decide) hR1 segB1.down
  have ⟨hR3, hT2⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 20) (curRank := 28223) (batch := batchData2) (finalRank := 40883) (by decide) hR2 segB2.down
  have ⟨hR4, hT3⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 30) (curRank := 40883) (batch := batchData3) (finalRank := 53228) (by decide) hR3 segB3.down
  have ⟨hR5, hT4⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 40) (curRank := 53228) (batch := batchData4) (finalRank := 65348) (by decide) hR4 segB4.down
  have ⟨hR6, hT5⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 50) (curRank := 65348) (batch := batchData5) (finalRank := 77279) (by decide) hR5 segB5.down
  have ⟨hR7, hT6⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 60) (curRank := 77279) (batch := batchData6) (finalRank := 89083) (by decide) hR6 segB6.down
  have ⟨hR8, hT7⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 70) (curRank := 89083) (batch := batchData7) (finalRank := 100786) (by decide) hR7 segB7.down
  have ⟨hR9, hT8⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 80) (curRank := 100786) (batch := batchData8) (finalRank := 112363) (by decide) hR8 segB8.down
  have ⟨hR10, hT9⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 90) (curRank := 112363) (batch := batchData9) (finalRank := 123841) (by decide) hR9 segB9.down
  have ⟨hR11, hT10⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 100) (curRank := 123841) (batch := batchData10) (finalRank := 135227) (by decide) hR10 segB10.down
  have ⟨hR12, hT11⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 110) (curRank := 135227) (batch := batchData11) (finalRank := 146605) (by decide) hR11 segB11.down
  have ⟨hR13, hT12⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 120) (curRank := 146605) (batch := batchData12) (finalRank := 157880) (by decide) hR12 segB12.down
  have ⟨hR14, hT13⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 130) (curRank := 157880) (batch := batchData13) (finalRank := 169084) (by decide) hR13 segB13.down
  have ⟨hR15, hT14⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 140) (curRank := 169084) (batch := batchData14) (finalRank := 180197) (by decide) hR14 segB14.down
  have ⟨hR16, hT15⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 150) (curRank := 180197) (batch := batchData15) (finalRank := 191308) (by decide) hR15 segB15.down
  have ⟨hR17, hT16⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 160) (curRank := 191308) (batch := batchData16) (finalRank := 202376) (by decide) hR16 segB16.down
  have ⟨hR18, hT17⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 170) (curRank := 202376) (batch := batchData17) (finalRank := 213390) (by decide) hR17 segB17.down
  have ⟨hR19, hT18⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 180) (curRank := 213390) (batch := batchData18) (finalRank := 224358) (by decide) hR18 segB18.down
  have ⟨hR20, hT19⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 190) (curRank := 224358) (batch := batchData19) (finalRank := 235370) (by decide) hR19 segB19.down
  have ⟨hR21, hT20⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 200) (curRank := 235370) (batch := batchData20) (finalRank := 246282) (by decide) hR20 segB20.down
  have ⟨hR22, hT21⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 210) (curRank := 246282) (batch := batchData21) (finalRank := 257025) (by decide) hR21 segB21.down
  have ⟨hR23, hT22⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 220) (curRank := 257025) (batch := batchData22) (finalRank := 267908) (by decide) hR22 segB22.down
  have ⟨hR24, hT23⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 230) (curRank := 267908) (batch := batchData23) (finalRank := 278737) (by decide) hR23 segB23.down
  have ⟨hR25, hT24⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 240) (curRank := 278737) (batch := batchData24) (finalRank := 289511) (by decide) hR24 segB24.down
  have ⟨hR26, hT25⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 250) (curRank := 289511) (batch := batchData25) (finalRank := 300236) (by decide) hR25 segB25.down
  have ⟨hR27, hT26⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 260) (curRank := 300236) (batch := batchData26) (finalRank := 310903) (by decide) hR26 segB26.down
  have ⟨hR28, hT27⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 270) (curRank := 310903) (batch := batchData27) (finalRank := 321634) (by decide) hR27 segB27.down
  have ⟨hR29, hT28⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 280) (curRank := 321634) (batch := batchData28) (finalRank := 332309) (by decide) hR28 segB28.down
  have ⟨hR30, hT29⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 290) (curRank := 332309) (batch := batchData29) (finalRank := 342978) (by decide) hR29 segB29.down
  have ⟨hR31, hT30⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 300) (curRank := 342978) (batch := batchData30) (finalRank := 353610) (by decide) hR30 segB30.down
  have ⟨hR32, hT31⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 310) (curRank := 353610) (batch := batchData31) (finalRank := 364195) (by decide) hR31 segB31.down
  have ⟨hR33, hT32⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 320) (curRank := 364195) (batch := batchData32) (finalRank := 374778) (by decide) hR32 segB32.down
  have ⟨hR34, hT33⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 330) (curRank := 374778) (batch := batchData33) (finalRank := 385311) (by decide) hR33 segB33.down
  have ⟨hR35, hT34⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 340) (curRank := 385311) (batch := batchData34) (finalRank := 395817) (by decide) hR34 segB34.down
  have ⟨hR36, hT35⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 350) (curRank := 395817) (batch := batchData35) (finalRank := 406315) (by decide) hR35 segB35.down
  have ⟨hR37, hT36⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 360) (curRank := 406315) (batch := batchData36) (finalRank := 416825) (by decide) hR36 segB36.down
  have ⟨hR38, hT37⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 370) (curRank := 416825) (batch := batchData37) (finalRank := 427276) (by decide) hR37 segB37.down
  have ⟨hR39, hT38⟩ := SegmentRank.checkSegsFrom_sound hPrTree (j := 380) (curRank := 427276) (batch := batchData38) (finalRank := 429387) (by decide) hR38 segB38.down
  have _ := hR39
  intro n hmem
  unfold allCollectedN at hmem
  simp only [List.mem_append, or_assoc] at hmem
  rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24
  · exact hT0 n h0
  · exact hT1 n h1
  · exact hT2 n h2
  · exact hT3 n h3
  · exact hT4 n h4
  · exact hT5 n h5
  · exact hT6 n h6
  · exact hT7 n h7
  · exact hT8 n h8
  · exact hT9 n h9
  · exact hT10 n h10
  · exact hT11 n h11
  · exact hT12 n h12
  · exact hT13 n h13
  · exact hT14 n h14
  · exact hT15 n h15
  · exact hT16 n h16
  · exact hT17 n h17
  · exact hT18 n h18
  · exact hT20 n h19
  · exact hT21 n h20
  · exact hT22 n h21
  · exact hT23 n h22
  · exact hT31 n h23
  · exact hT38 n h24

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def hCoverMask : PLift (SegmentRank.coverMask allCollectedN = (2 ^ 1000 - 1) <<< 1) :=
  ⟨by decide +kernel⟩

theorem h1_proved : OMA.R_oeis_a237614_R1.H1 := by
  intro n hn1 hn1000
  have hbit : (SegmentRank.coverMask allCollectedN).testBit n = true := by
    rw [hCoverMask.down, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  exact hAllN n (SegmentRank.mem_of_coverMask_testBit hbit)

end Certificate

end A237614H1

theorem OMA.solution : OMA.R_oeis_a237614_R1.H1 :=
  A237614H1.Certificate.h1_proved
