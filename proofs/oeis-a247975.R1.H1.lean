import OMAReductions.R_oeis_a247975_R1

-- Step oeis-a247975.R1.H1: hypothesis H1 of reduction oeis-a247975.R1
-- Credit: @bdolan02 (solver)
-- Reduction credit: @goldjoshua81-dev (PR #140561, kit/search/b24.py)
-- Statement credit: @eltociear
-- Conjecture and witness table source: Zhi-Wei Sun, OEIS A247975 (b247975.txt)
-- Segmented bitset sieve architecture adapted from @Genbox
-- (OeisA111291.colton_conjecture.R2.H1.lean) and our verified oeis-a247278.R1.H1 /
-- oeis-a242802.R1.H1 prime-rank certificates, extended with balanced divide-and-conquer
-- popcount (popPow2 / popTreeAux), single-pass sorted target scanning (scanSeg), and
-- balanced BST prime lookup across 616 segments of 16384 integers up to 10092546.

namespace A247975H1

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
  (List.range 3177).filter (fun p =>
    decide (2 ≤ p ∧ (p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] ∨ Nat.Coprime p (Nat.factorial 57))))

private def smallDivisors : List Nat := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 3177 ∧ 2 ≤ p ∧
      (p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] ∨ Nat.Coprime p (Nat.factorial 57)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_le_57_mem {p : Nat} (hp : p.Prime) (h57 : p ≤ 57) :
    p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] := by
  have h := hp.two_le
  interval_cases p <;> first | decide | (exfalso; revert hp; decide)

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 3177) :
    p ∈ smallDivisors := by
  refine mem_smallDivisors.mpr ⟨hb, hp.two_le, ?_⟩
  by_cases h : p ≤ 57
  · exact Or.inl (prime_le_57_mem hp h)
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
    (hhi : limit ≤ 10092546) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 3177 := by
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

theorem primeMask_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo + len ≤ 10092546)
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

/-- Balanced binary-tree popcount of `8 * 2^d` bits in `O(L log L)` GMP work. -/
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

/-- Balanced binary-tree popcount of arbitrary `len ≤ 8 * 2^d` bits. -/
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
    (hlo : 2 ≤ lo) (hhi : lo + 16384 ≤ 10092546) (hbound : pos + delta ≤ 16384) :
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

theorem primeCounting'_full {lo : Nat} (hlo : 2 ≤ lo) (hhi : lo + 16384 ≤ 10092546) :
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

/-- Single-pass sorted target verifier inside a segment `[lo, lo + 16384)`. -/
def scanSeg (curMask pos curRank : Nat) : List (Nat × Nat) → Nat → Bool
  | [], endRank =>
    decide (pos ≤ 16384 ∧ curRank + Pop.popPrefixFast curMask (16384 - pos) = endRank)
  | (k, off) :: rest, endRank =>
    if pos ≤ off ∧ off < 16384 then
      let delta := off - pos
      let nextRank := curRank + Pop.popPrefixFast curMask delta
      let nextMask := curMask >>> delta
      nextMask.testBit 0 && decide (nextRank = k - 1) &&
        scanSeg nextMask off nextRank rest endRank
    else false

theorem scanSeg_sound {lo : Nat} (hlo : 2 ≤ lo) (hhi : lo + 16384 ≤ 10092546)
    (targets : List (Nat × Nat)) (pos curRank endRank : Nat)
    (hpos : pos ≤ 16384)
    (hcur : curRank = Nat.primeCounting' (lo + pos))
    (hok : scanSeg (PrimeSieve.primeMask lo 16384 >>> pos) pos curRank targets endRank = true) :
    endRank = Nat.primeCounting' (lo + 16384) ∧
      ∀ pair ∈ targets, OMA.S_oeis_a247975.prime pair.1 = lo + pair.2 := by
  induction targets generalizing pos curRank with
  | nil =>
    unfold scanSeg at hok
    simp only [decide_eq_true_eq] at hok
    refine ⟨?_, by simp⟩
    have hpc := primeCounting'_shift_prefix hlo hhi (show pos + (16384 - pos) ≤ 16384 by omega)
    have hsum : lo + pos + (16384 - pos) = lo + 16384 := by omega
    rw [hsum, ← hcur, hok.2] at hpc
    exact hpc.symm
  | cons hd rest ih =>
    rcases hd with ⟨k, off⟩
    unfold scanSeg at hok
    split at hok
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hbit, hrank⟩, hrest⟩ := hok
      have hshift :
          (PrimeSieve.primeMask lo 16384 >>> pos) >>> (off - pos) =
            PrimeSieve.primeMask lo 16384 >>> off := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
        congr 1
        omega
      rw [hshift] at hbit hrest
      have hmaskbit : (PrimeSieve.primeMask lo 16384).testBit off = true := by
        simpa [Nat.testBit_shiftRight] using hbit
      have hp_prime : (lo + off).Prime := (PrimeSieve.primeMask_bit hlo hhi hcond.2).mp hmaskbit
      have hnext_rank :
          curRank + Pop.popPrefixFast (PrimeSieve.primeMask lo 16384 >>> pos) (off - pos) =
            Nat.primeCounting' (lo + off) := by
        have hpc := primeCounting'_shift_prefix hlo hhi (show pos + (off - pos) ≤ 16384 by omega)
        have hsum : lo + pos + (off - pos) = lo + off := by omega
        rw [hsum, ← hcur] at hpc
        exact hpc.symm
      have hprime_k : OMA.S_oeis_a247975.prime k = lo + off := by
        unfold OMA.S_oeis_a247975.prime
        have hcnt : Nat.count Nat.Prime (lo + off) = k - 1 := by
          change Nat.primeCounting' (lo + off) = k - 1
          rw [← hnext_rank, hrank]
        rw [← hcnt]
        exact Nat.nth_count hp_prime
      obtain ⟨hend, hrest_primes⟩ := ih off _ (le_of_lt hcond.2) hnext_rank hrest
      refine ⟨hend, ?_⟩
      intro pair hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hprime_k
      · exact hrest_primes pair htail
    · simp at hok

def checkOneSeg (j startRank endRank : Nat) (targets : List (Nat × Nat)) : Bool :=
  let mask := PrimeSieve.primeMask (2 + 16384 * j) 16384
  match targets with
  | [] => decide (startRank + Pop.popPow2 11 mask = endRank)
  | _ => scanSeg mask 0 startRank targets endRank

theorem checkOneSeg_sound {j startRank endRank : Nat} {targets : List (Nat × Nat)}
    (hj : j < 616)
    (hstart : startRank = Nat.primeCounting' (2 + 16384 * j))
    (hok : checkOneSeg j startRank endRank targets = true) :
    endRank = Nat.primeCounting' (2 + 16384 * (j + 1)) ∧
      ∀ pair ∈ targets, OMA.S_oeis_a247975.prime pair.1 = 2 + 16384 * j + pair.2 := by
  have hlo : 2 ≤ 2 + 16384 * j := by omega
  have hhi : 2 + 16384 * j + 16384 ≤ 10092546 := by omega
  have hnext : 2 + 16384 * j + 16384 = 2 + 16384 * (j + 1) := by omega
  unfold checkOneSeg at hok
  cases targets with
  | nil =>
    simp only [decide_eq_true_eq] at hok
    refine ⟨?_, by simp⟩
    have hfull := primeCounting'_full hlo hhi
    rw [hnext, ← hstart, hok] at hfull
    exact hfull.symm
  | cons hd rest =>
    have hscan := scanSeg_sound hlo hhi (hd :: rest) 0 startRank endRank (by omega)
      (by simpa using hstart) (by simpa using hok)
    rw [hnext] at hscan
    exact hscan

def checkSegsFrom : Nat → Nat → List (Nat × List (Nat × Nat)) → Nat → Bool
  | _, curRank, [], finalRank => decide (curRank = finalRank)
  | j, curRank, (delta, targets) :: rest, finalRank =>
    let nextRank := curRank + delta
    checkOneSeg j curRank nextRank targets &&
      checkSegsFrom (j + 1) nextRank rest finalRank

def collectTargets : Nat → List (Nat × List (Nat × Nat)) → List (Nat × Nat)
  | _, [] => []
  | j, (_, targets) :: rest =>
    targets.map (fun pair => (pair.1, 2 + 16384 * j + pair.2)) ++ collectTargets (j + 1) rest

theorem checkSegsFrom_sound {j curRank finalRank : Nat}
    {batch : List (Nat × List (Nat × Nat))}
    (hbound : j + batch.length ≤ 616)
    (hstart : curRank = Nat.primeCounting' (2 + 16384 * j))
    (hok : checkSegsFrom j curRank batch finalRank = true) :
    finalRank = Nat.primeCounting' (2 + 16384 * (j + batch.length)) ∧
      ∀ pair ∈ collectTargets j batch, OMA.S_oeis_a247975.prime pair.1 = pair.2 := by
  induction batch generalizing j curRank with
  | nil =>
    unfold checkSegsFrom at hok
    simp only [decide_eq_true_eq] at hok
    refine ⟨?_, by simp [collectTargets]⟩
    simpa [hok] using hstart
  | cons hd rest ih =>
    rcases hd with ⟨delta, targets⟩
    unfold checkSegsFrom at hok
    simp only [Bool.and_eq_true] at hok
    have hj : j < 616 := by simp at hbound; omega
    obtain ⟨hnext, hlocal⟩ := checkOneSeg_sound hj hstart hok.1
    have hbound' : (j + 1) + rest.length ≤ 616 := by simp at hbound; omega
    obtain ⟨hfinal, hrest⟩ := ih hbound' hnext hok.2
    have hlen : j + (List.cons (delta, targets) rest).length = (j + 1) + rest.length := by
      simp; omega
    rw [hlen]
    refine ⟨hfinal, ?_⟩
    intro pair hmem
    unfold collectTargets at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp h1
      exact hlocal orig horig
    · exact hrest pair h2

end SegmentRank

namespace PrimeMap

inductive PrimeTree where
  | empty : PrimeTree
  | node : Nat → Nat → PrimeTree → PrimeTree → PrimeTree

def PrimeTree.lookup (key : Nat) : PrimeTree → Option Nat
  | .empty => none
  | .node k p l r =>
    if key < k then l.lookup key
    else if k < key then r.lookup key
    else some p

def PrimeTree.toList : PrimeTree → List (Nat × Nat)
  | .empty => []
  | .node k p l r => l.toList ++ (k, p) :: r.toList

theorem PrimeTree.lookup_mem {key val : Nat} {t : PrimeTree}
    (h : t.lookup key = some val) : (key, val) ∈ t.toList := by
  induction t with
  | empty => simp [PrimeTree.lookup] at h
  | node k p l r ihl ihr =>
    unfold PrimeTree.lookup at h
    split at h
    · exact List.mem_append_left _ (ihl h)
    · split at h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihr h))
      · have hk : key = k := by omega
        have hp : p = val := Option.some.inj h
        subst hk; subst hp
        exact List.mem_append_right _ List.mem_cons_self

def rowsOK (t : PrimeTree) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | n, (m, pn, pm) :: rest =>
    decide (0 < m ∧ (pm * pm + pn * pn) % (m + n) = 0) &&
      (t.lookup n == some pn) &&
      (t.lookup m == some pm) &&
      rowsOK t (n + 1) rest

theorem rowsOK_sound {t : PrimeTree}
    (hprime : ∀ pair ∈ t.toList, OMA.S_oeis_a247975.prime pair.1 = pair.2)
    {start : Nat} {rows : List (Nat × Nat × Nat)}
    (hok : rowsOK t start rows = true) :
    ∀ n, start ≤ n → n < start + rows.length →
      ∃ m : Nat, 0 < m ∧ m + n ∣ OMA.S_oeis_a247975.prime m ^ 2 + OMA.S_oeis_a247975.prime n ^ 2 := by
  induction rows generalizing start with
  | nil => intro n h1 h2; simp at h2; omega
  | cons hd rest ih =>
    rcases hd with ⟨m, pn, pm⟩
    unfold rowsOK at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hm0, hmod⟩, hln⟩, hlm⟩, hrest⟩ := hok
    intro n hge hlt
    by_cases heq : n = start
    · subst heq
      have hpn : OMA.S_oeis_a247975.prime n = pn := hprime (n, pn) (PrimeTree.lookup_mem hln)
      have hpm : OMA.S_oeis_a247975.prime m = pm := hprime (m, pm) (PrimeTree.lookup_mem hlm)
      refine ⟨m, hm0, ?_⟩
      rw [hpm, hpn, pow_two, pow_two, Nat.dvd_iff_mod_eq_zero]
      exact hmod
    · exact ih hrest n (by omega) (by simp at hlt; omega)

end PrimeMap

namespace Certificate

private def batchData0 : List (Nat × List (Nat × Nat)) := [(1900, [(1,0), (2,1), (3,3), (4,5), (5,9), (6,11), (7,15), (8,17), (9,21), (10,27), (11,29), (12,35), (13,39), (14,41), (15,45), (16,51), (17,57), (18,59), (19,65), (20,69), (21,71), (22,77), (23,81), (24,87), (25,95), (26,99), (27,101), (28,105), (29,107), (30,111), (31,125), (32,129), (33,135), (34,137), (35,147), (36,149), (37,155), (38,161), (39,165), (40,171), (41,177), (42,179), (43,189), (44,191), (45,195), (46,197), (47,209), (48,221), (49,225), (50,227), (51,231), (52,237), (53,239), (54,249), (55,255), (56,261), (57,267), (58,269), (59,275), (60,279), (61,281), (62,291), (63,305), (64,309), (65,311), (66,315), (67,329), (68,335), (69,345), (70,347), (71,351), (72,357), (73,365), (74,371), (75,377), (76,381), (77,387), (78,395), (79,399), (80,407), (81,417), (82,419), (83,429), (84,431), (85,437), (86,441), (87,447), (88,455), (89,459), (90,461), (91,465), (92,477), (93,485), (94,489), (95,497), (96,501), (97,507), (98,519), (99,521), (100,539), (101,545), (102,555), (103,561), (104,567), (105,569), (106,575), (107,585), (108,591), (109,597), (110,599), (111,605), (112,611), (113,615), (114,617), (115,629), (116,639), (117,641), (118,645), (119,651), (120,657), (121,659), (122,671), (123,675), (124,681), (125,689), (126,699), (127,707), (128,717), (129,725), (130,731), (131,737), (132,741), (133,749), (134,755), (135,759), (136,767), (137,771), (138,785), (139,795), (140,807), (141,809), (142,819), (143,821), (144,825), (145,827), (146,837), (147,851), (148,855), (149,857), (150,861), (151,875), (152,879), (153,881), (154,885), (155,905), (156,909), (157,917), (158,927), (159,935), (160,939), (161,945), (162,951), (163,965), (164,969), (165,975), (166,981), (167,989), (168,995), (169,1007), (170,1011), (171,1017), (172,1019), (173,1029), (174,1031), (175,1037), (176,1047), (177,1049), (178,1059), (179,1061), (180,1067), (181,1085), (182,1089), (183,1091), (184,1095), (185,1101), (186,1107), (187,1115), (188,1121), (189,1127), (190,1149), (191,1151), (192,1161), (193,1169), (194,1179), (195,1185), (196,1191), (197,1199), (198,1211), (199,1215), (200,1221), (201,1227), (202,1229), (203,1235), (204,1247), (205,1257), (206,1275), (207,1277), (208,1281), (209,1287), (210,1289), (211,1295), (212,1299), (213,1301), (214,1305), (215,1317), (216,1319), (217,1325), (218,1359), (219,1365), (220,1371), (221,1379), (222,1397), (223,1407), (224,1421), (225,1425), (226,1427), (227,1431), (228,1437), (229,1445), (230,1449), (231,1451), (232,1457), (233,1469), (234,1479), (235,1481), (236,1485), (237,1487), (238,1491), (239,1497), (240,1509), (241,1521), (242,1529), (243,1541), (244,1547), (245,1551), (246,1557), (247,1565), (248,1569), (249,1577), (250,1581), (251,1595), (252,1599), (253,1605), (254,1607), (255,1611), (256,1617), (257,1619), (258,1625), (259,1635), (260,1655), (261,1661), (262,1665), (263,1667), (264,1691), (265,1695), (266,1697), (267,1707), (268,1719), (269,1721), (270,1731), (271,1739), (272,1745), (273,1751), (274,1757), (275,1775), (276,1781), (277,1785), (278,1787), (279,1799), (280,1809), (281,1821), (282,1829), (283,1845), (284,1859), (285,1865), (286,1869), (287,1871), (288,1875), (289,1877), (290,1887), (291,1899), (292,1905), (293,1911), (294,1929), (295,1931), (296,1947), (297,1949), (298,1971), (299,1977), (300,1985), (301,1991), (302,1995), (303,1997), (304,2001), (305,2009), (306,2015), (307,2025), (308,2027), (309,2037), (310,2051), (311,2061), (312,2067), (313,2079), (314,2081), (315,2085), (316,2087), (317,2097), (318,2109), (319,2111), (320,2127), (321,2129), (322,2135), (323,2139), (324,2141), (325,2151), (326,2159), (327,2177), (328,2201), (329,2205), (330,2211), (331,2219), (332,2235), (333,2237), (334,2241), (335,2249), (336,2265), (337,2267), (338,2271), (339,2279), (340,2285), (341,2291), (342,2295), (343,2307), (344,2309), (345,2331), (346,2337), (347,2339), (348,2345), (349,2349), (350,2355), (351,2369), (352,2375), (353,2379), (354,2381), (355,2387), (356,2391), (357,2397), (358,2409), (359,2415), (360,2421), (361,2435), (362,2439), (363,2445), (364,2457), (365,2465), (366,2471), (367,2475), (368,2501), (369,2519), (370,2529), (371,2537), (372,2541), (373,2547), (374,2549), (375,2555), (376,2577), (377,2589), (378,2591), (379,2607), (380,2615), (381,2619), (382,2631), (383,2645), (384,2655), (385,2657), (386,2661), (387,2669), (388,2675), (389,2681), (390,2685), (391,2687), (392,2691), (393,2697), (394,2705), (395,2709), (396,2711), (397,2717), (398,2727), (399,2729), (400,2739), (401,2747), (402,2751), (403,2765), (404,2775), (405,2787), (406,2789), (407,2795), (408,2799), (409,2801), (410,2817), (411,2831), (412,2835), (413,2841), (414,2849), (415,2855), (416,2859), (417,2877), (418,2885), (419,2895), (420,2901), (421,2907), (422,2915), (423,2925), (424,2937), (425,2951), (426,2955), (427,2961), (428,2967), (429,2969), (430,2997), (431,2999), (432,3009), (433,3017), (434,3021), (435,3035), (436,3039), (437,3047), (438,3059), (439,3065), (440,3077), (441,3081), (442,3087), (443,3107), (444,3117), (445,3119), (446,3135), (447,3161), (448,3165), (449,3167), (450,3179), (451,3185), (452,3189), (453,3201), (454,3207), (455,3215), (456,3219), (457,3227), (458,3249), (459,3251), (460,3255), (461,3257), (462,3269), (463,3297), (464,3299), (465,3305), (466,3311), (467,3317), (468,3321), (469,3327), (470,3329), (471,3341), (472,3345), (473,3357), (474,3359), (475,3369), (476,3371), (477,3387), (478,3389), (479,3405), (480,3411), (481,3431), (482,3447), (483,3455), (484,3459), (485,3461), (486,3465), (487,3467), (488,3489), (489,3497), (490,3509), (491,3515), (492,3525), (493,3527), (494,3531), (495,3537), (496,3539), (497,3545), (498,3555), (499,3557), (500,3569), (501,3579), (502,3581), (503,3591), (504,3605), (505,3611), (506,3615), (507,3621), (508,3629), (509,3635), (510,3641), (511,3657), (512,3669), (513,3671), (514,3675), (515,3689), (516,3695), (517,3699), (518,3707), (519,3717), (520,3725), (521,3731), (522,3737), (523,3759), (524,3765), (525,3767), (526,3777), (527,3791), (528,3795), (529,3801), (530,3819), (531,3821), (532,3831), (533,3845), (534,3849), (535,3851), (536,3861), (537,3875), (538,3879), (539,3887), (540,3905), (541,3909), (542,3915), (543,3917), (544,3921), (545,3927), (546,3929), (547,3941), (548,3945), (549,3965), (550,3987), (551,3999), (552,4001), (553,4005), (554,4011), (555,4017), (556,4019), (557,4025), (558,4047), (559,4049), (560,4055), (561,4071), (562,4077), (563,4089), (564,4091), (565,4097), (566,4109), (567,4125), (568,4127), (569,4131), (570,4137), (571,4151), (572,4155), (573,4157), (574,4175), (575,4199), (576,4209), (577,4215), (578,4217), (579,4227), (580,4229), (581,4239), (582,4241), (583,4251), (584,4257), (585,4259), (586,4269), (587,4271), (588,4281), (589,4287), (590,4295), (591,4325), (592,4335), (593,4337), (594,4347), (595,4355), (596,4361), (597,4371), (598,4389), (599,4395), (600,4407), (601,4419), (602,4421), (603,4439), (604,4445), (605,4449), (606,4455), (607,4461), (608,4479), (609,4481), (610,4491), (611,4505), (612,4511), (613,4515), (614,4517), (615,4521), (616,4545), (617,4547), (618,4559), (619,4565), (620,4581), (621,4589), (622,4595), (623,4601), (624,4619), (625,4635), (626,4637), (627,4641), (628,4647), (629,4649), (630,4655), (631,4661), (632,4671), (633,4677), (634,4689), (635,4701), (636,4719), (637,4721), (638,4727), (639,4731), (640,4749), (641,4757), (642,4781), (643,4785), (644,4787), (645,4791), (646,4797), (647,4799), (648,4811), (649,4815), (650,4829), (651,4859), (652,4869), (653,4875), (654,4887), (655,4901), (656,4907), (657,4917), (658,4929), (659,4931), (660,4935), (661,4941), (662,4949), (663,4955), (664,4965), (665,4967), (666,4971), (667,4985), (668,4991), (669,4997), (670,5001), (671,5007), (672,5009), (673,5019), (674,5021), (675,5037), (676,5049), (677,5057), (678,5075), (679,5079), (680,5085), (681,5097), (682,5099), (683,5105), (684,5111), (685,5117), (686,5145), (687,5151), (688,5165), (689,5169), (690,5177), (691,5187), (692,5195), (693,5207), (694,5225), (695,5229), (696,5231), (697,5235), (698,5259), (699,5271), (700,5277), (701,5279), (702,5295), (703,5301), (704,5307), (705,5321), (706,5331), (707,5345), (708,5349), (709,5379), (710,5385), (711,5391), (712,5397), (713,5405), (714,5411), (715,5415), (716,5417), (717,5429), (718,5435), (719,5439), (720,5441), (721,5447), (722,5469), (723,5475), (724,5477), (725,5481), (726,5499), (727,5501), (728,5505), (729,5517), (730,5519), (731,5525), (732,5529), (733,5555), (734,5561), (735,5567), (736,5571), (737,5579), (738,5589), (739,5621), (740,5637), (741,5639), (742,5645), (743,5649), (744,5651), (745,5655), (746,5657), (747,5667), (748,5681), (749,5687), (750,5691), (751,5699), (752,5709), (753,5715), (754,5735), (755,5739), (756,5741), (757,5747), (758,5777), (759,5781), (760,5789), (761,5799), (762,5805), (763,5811), (764,5819), (765,5825), (766,5837), (767,5841), (768,5847), (769,5849), (770,5855), (771,5859), (772,5865), (773,5867), (774,5877), (775,5879), (776,5895), (777,5901), (778,5921), (779,5925), (780,5937), (781,5951), (782,5979), (783,5985), (784,6005), (785,6009), (786,6027), (787,6035), (788,6041), (789,6045), (790,6051), (791,6065), (792,6071), (793,6077), (794,6087), (795,6089), (796,6099), (797,6111), (798,6119), (799,6129), (800,6131), (805,6195), (810,6219), (814,6261), (816,6269), (843,6519), (846,6549), (852,6579), (858,6657), (869,6735), (882,6855), (888,6905), (893,6957), (897,6975), (903,7017), (911,7107), (914,7127), (916,7157), (924,7227), (938,7367), (945,7457), (947,7479), (955,7535), (959,7557), (961,7571), (962,7575), (971,7647), (984,7755), (985,7757), (995,7875), (996,7877), (998,7899), (999,7905), (1029,8207), (1038,8271), (1075,8627), (1076,8639), (1091,8745), (1104,8859), (1107,8885), (1111,8931), (1113,8949), (1116,8969), (1136,9159), (1140,9197), (1144,9225), (1152,9309), (1165,9417), (1183,9549), (1187,9617), (1203,9747), (1212,9827), (1219,9881), (1227,9947), (1254,10221), (1265,10311), (1268,10331), (1282,10475), (1290,10565), (1292,10595), (1299,10649), (1312,10769), (1322,10865), (1323,10881), (1332,10971), (1414,11799), (1417,11819), (1429,11925), (1430,11931), (1434,11957), (1450,12107), (1463,12239), (1466,12261), (1471,12299), (1475,12345), (1492,12495), (1520,12737), (1524,12779), (1537,12909), (1546,12977), (1547,12981), (1552,13031), (1557,13091), (1577,13265), (1584,13335), (1588,13395), (1589,13397), (1612,13631), (1615,13677), (1632,13797), (1641,13881), (1647,13929), (1677,14291), (1678,14301), (1680,14321), (1721,14711), (1725,14735), (1783,15269), (1784,15275), (1788,15305), (1814,15549), (1830,15677), (1851,15885), (1854,15905), (1873,16089), (1874,16095), (1879,16139)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB0 : PLift (SegmentRank.checkSegsFrom 0 0 batchData0 1900 = true) := ⟨by decide +kernel⟩

private def batchData1 : List (Nat × List (Nat × Nat)) := [(1612, [(1901,25), (1908,67), (1919,187), (1944,457), (2003,1031), (2008,1081), (2040,1397), (2048,1477), (2059,1573), (2061,1591), (2089,1843), (2098,1921), (2133,2293), (2166,2687), (2170,2735), (2173,2771), (2174,2777), (2175,2795), (2181,2845), (2229,3311), (2241,3415), (2246,3467), (2297,3955), (2300,3971), (2393,4931), (2402,5011), (2461,5575), (2462,5591), (2490,5843), (2522,6181), (2549,6425), (2551,6467), (2594,6883), (2619,7171), (2634,7285), (2641,7361), (2643,7375), (2668,7607), (2682,7717), (2705,7985), (2716,8087), (2727,8225), (2728,8237), (2798,8981), (2822,9235), (2825,9257), (2848,9503), (2858,9595), (2872,9733), (2912,10127), (2975,10741), (3020,11305), (3043,11497), (3064,11701), (3081,11903), (3120,12263), (3146,12515), (3188,12953), (3208,13181), (3233,13465), (3310,14303), (3326,14465), (3398,15187), (3450,15773)]), (1539, [(3514,9), (3643,1287), (3660,1491), (3809,3081), (3839,3381), (3983,4821), (4025,5349), (4051,5607), (4114,6319), (4155,6729), (4172,6909), (4238,7657), (4264,7939), (4308,8407), (4315,8451), (4327,8581), (4330,8617), (4331,8619), (4423,9537), (4509,10407), (4573,11191), (4604,11479), (4633,11793), (4668,12157), (4721,12771), (4736,12927), (4798,13669), (4854,14281), (4911,14869)]), (1492, [(5291,2537), (5526,5169), (5680,6795), (5694,6959), (5709,7115), (5835,8439), (5910,9225), (5990,10079), (6118,11535), (6148,11873), (6220,12707), (6397,14639), (6407,14747), (6510,15993)]), (1466, [(6794,2723), (6853,3425), (6933,4421), (7146,6673), (7248,7841), (7320,8659), (7373,9223), (7386,9353), (7431,9865), (7634,12149), (7725,13241), (8007,16361)]), (1430, [(8119,1215), (8171,1815), (8268,2947), (8412,4579), (8610,6951), (8638,7267), (8644,7315), (8712,8061), (8768,8661), (8815,9229), (9021,11485), (9195,13471), (9396,15849)]), (1408, [(9773,3753), (9967,6075), (10141,8067), (10231,9143), (10257,9485), (10389,10973), (10558,12963)]), (1404, [(11095,2887), (11130,3269), (11213,4277), (11334,5707), (11561,8267), (11789,10961), (11840,11537), (12000,13499), (12090,14479)]), (1381, [(12613,4335), (13006,8895), (13167,10719), (13212,11253), (13607,16135)]), (1368, [(13649,213), (14527,10613), (14559,11049), (14629,11945)]), (1357, [(15248,3077), (15327,4021), (15479,5947)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB1 : PLift (SegmentRank.checkSegsFrom 1 1900 batchData1 16357 = true) := ⟨by decide +kernel⟩

private def batchData2 : List (Nat × List (Nat × Nat)) := [(1347, [(16670,3847), (16732,4611), (16833,5733), (17019,8055), (17261,10947), (17279,11233), (17328,11787)]), (1341, [(18291,7247), (19018,15983)]), (1334, [(19520,5947)]), (1316, [(21191,10233), (21367,12393), (21528,14391)]), (1305, [(22638,11735)]), (1318, []), (1289, [(24617,3613)]), (1292, [(25701,1215), (26158,7019), (26644,13055), (26892,16269)]), (1324, [(27197,3713)]), (1281, [(28931,9007), (29011,9999), (29059,10587)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB2 : PLift (SegmentRank.checkSegsFrom 11 16357 batchData2 29504 = true) := ⟨by decide +kernel⟩

private def batchData3 : List (Nat × List (Nat × Nat)) := [(1285, [(30440,11717)]), (1266, []), (1280, []), (1244, [(33361,339), (34021,9045)]), (1272, [(35673,14065)]), (1275, [(36548,8845)]), (1242, []), (1259, []), (1256, []), (1249, [(41679,10299)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB3 : PLift (SegmentRank.checkSegsFrom 21 29504 batchData3 42132 = true) := ⟨by decide +kernel⟩

private def batchData4 : List (Nat × List (Nat × Nat)) := [(1258, [(42288,2041)]), (1232, []), (1237, [(44912,3813)]), (1229, [(45961,1471)]), (1252, []), (1229, []), (1236, [(50401,10909)]), (1195, []), (1228, []), (1211, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB4 : PLift (SegmentRank.checkSegsFrom 31 42132 batchData4 54439 = true) := ⟨by decide +kernel⟩

private def batchData5 : List (Nat × List (Nat × Nat)) := [(1233, []), (1212, []), (1212, [(57677,10559)]), (1228, []), (1185, []), (1228, []), (1210, []), (1215, []), (1186, [(65032,11929)]), (1222, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB5 : PLift (SegmentRank.checkSegsFrom 41 54439 batchData5 66570 = true) := ⟨by decide +kernel⟩

private def batchData6 : List (Nat × List (Nat × Nat)) := [(1193, []), (1207, []), (1199, []), (1188, []), (1190, []), (1200, []), (1181, []), (1186, []), (1165, [(77169,14781)]), (1181, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB6 : PLift (SegmentRank.checkSegsFrom 51 66570 batchData6 78460 = true) := ⟨by decide +kernel⟩

private def batchData7 : List (Nat × List (Nat × Nat)) := [(1207, []), (1178, []), (1180, []), (1159, []), (1195, []), (1179, [(85416,14387)]), (1198, []), (1162, []), (1165, []), (1205, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB7 : PLift (SegmentRank.checkSegsFrom 61 78460 batchData7 90288 = true) := ⟨by decide +kernel⟩

private def batchData8 : List (Nat × List (Nat × Nat)) := [(1178, []), (1189, []), (1139, []), (1170, []), (1149, []), (1178, []), (1169, [(97828,7359)]), (1167, [(98801,4695)]), (1159, []), (1167, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB8 : PLift (SegmentRank.checkSegsFrom 71 90288 batchData8 101953 = true) := ⟨by decide +kernel⟩

private def batchData9 : List (Nat × List (Nat × Nat)) := [(1156, []), (1139, []), (1160, []), (1157, []), (1173, []), (1132, []), (1186, []), (1157, []), (1150, [(111898,9595)]), (1165, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB9 : PLift (SegmentRank.checkSegsFrom 81 101953 batchData9 113528 = true) := ⟨by decide +kernel⟩

private def batchData10 : List (Nat × List (Nat × Nat)) := [(1172, []), (1142, []), (1131, []), (1147, []), (1148, [(118767,9255)]), (1123, []), (1159, []), (1132, []), (1159, []), (1131, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB10 : PLift (SegmentRank.checkSegsFrom 91 113528 batchData10 124972 = true) := ⟨by decide +kernel⟩

private def batchData11 : List (Nat × List (Nat × Nat)) := [(1157, []), (1136, []), (1148, []), (1137, []), (1116, []), (1170, []), (1102, []), (1148, []), (1141, []), (1134, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB11 : PLift (SegmentRank.checkSegsFrom 101 124972 batchData11 136361 = true) := ⟨by decide +kernel⟩

private def batchData12 : List (Nat × List (Nat × Nat)) := [(1163, []), (1106, []), (1172, []), (1128, []), (1141, []), (1139, []), (1138, []), (1133, []), (1124, []), (1100, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB12 : PLift (SegmentRank.checkSegsFrom 111 136361 batchData12 147705 = true) := ⟨by decide +kernel⟩

private def batchData13 : List (Nat × List (Nat × Nat)) := [(1153, [(148815,15811)]), (1147, []), (1123, []), (1124, []), (1132, [(152894,9439)]), (1115, []), (1112, []), (1131, [(155624,229)]), (1138, [(157333,8613)]), (1125, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB13 : PLift (SegmentRank.checkSegsFrom 121 147705 batchData13 159005 = true) := ⟨by decide +kernel⟩

private def batchData14 : List (Nat × List (Nat × Nat)) := [(1139, []), (1117, []), (1112, []), (1115, []), (1110, []), (1106, []), (1145, []), (1138, []), (1097, []), (1124, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB14 : PLift (SegmentRank.checkSegsFrom 131 159005 batchData14 170208 = true) := ⟨by decide +kernel⟩

private def batchData15 : List (Nat × List (Nat × Nat)) := [(1084, []), (1118, []), (1104, []), (1107, []), (1140, []), (1100, []), (1114, []), (1107, []), (1115, []), (1114, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB15 : PLift (SegmentRank.checkSegsFrom 141 170208 batchData15 181311 = true) := ⟨by decide +kernel⟩

private def batchData16 : List (Nat × List (Nat × Nat)) := [(1109, []), (1116, []), (1098, []), (1132, []), (1100, []), (1109, []), (1136, []), (1099, []), (1098, []), (1118, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB16 : PLift (SegmentRank.checkSegsFrom 151 181311 batchData16 192426 = true) := ⟨by decide +kernel⟩

private def batchData17 : List (Nat × List (Nat × Nat)) := [(1115, []), (1101, []), (1104, []), (1115, []), (1146, []), (1055, []), (1106, []), (1110, []), (1098, []), (1094, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB17 : PLift (SegmentRank.checkSegsFrom 161 192426 batchData17 203470 = true) := ⟨by decide +kernel⟩

private def batchData18 : List (Nat × List (Nat × Nat)) := [(1143, []), (1118, []), (1112, []), (1094, []), (1077, []), (1092, []), (1099, []), (1100, []), (1085, []), (1102, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB18 : PLift (SegmentRank.checkSegsFrom 171 203470 batchData18 214492 = true) := ⟨by decide +kernel⟩

private def batchData19 : List (Nat × List (Nat × Nat)) := [(1102, []), (1109, []), (1104, []), (1075, []), (1091, []), (1078, []), (1114, []), (1119, []), (1074, []), (1106, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB19 : PLift (SegmentRank.checkSegsFrom 181 214492 batchData19 225464 = true) := ⟨by decide +kernel⟩

private def batchData20 : List (Nat × List (Nat × Nat)) := [(1085, []), (1092, []), (1113, []), (1108, []), (1122, []), (1093, []), (1105, []), (1093, []), (1095, []), (1096, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB20 : PLift (SegmentRank.checkSegsFrom 191 225464 batchData20 236466 = true) := ⟨by decide +kernel⟩

private def batchData21 : List (Nat × List (Nat × Nat)) := [(1078, []), (1092, []), (1089, []), (1052, []), (1096, []), (1105, []), (1091, []), (1098, []), (1115, []), (1083, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB21 : PLift (SegmentRank.checkSegsFrom 201 236466 batchData21 247365 = true) := ⟨by decide +kernel⟩

private def batchData22 : List (Nat × List (Nat × Nat)) := [(1064, []), (1039, [(248932,7831)]), (1094, []), (1066, []), (1059, []), (1077, []), (1103, []), (1077, []), (1081, []), (1117, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB22 : PLift (SegmentRank.checkSegsFrom 211 247365 batchData22 258142 = true) := ⟨by decide +kernel⟩

private def batchData23 : List (Nat × List (Nat × Nat)) := [(1102, []), (1041, []), (1093, []), (1102, []), (1102, []), (1079, []), (1112, []), (1083, []), (1052, []), (1076, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB23 : PLift (SegmentRank.checkSegsFrom 221 258142 batchData23 268984 = true) := ⟨by decide +kernel⟩

private def batchData24 : List (Nat × List (Nat × Nat)) := [(1071, []), (1103, []), (1086, []), (1093, []), (1057, []), (1073, []), (1103, []), (1069, []), (1098, []), (1084, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB24 : PLift (SegmentRank.checkSegsFrom 231 268984 batchData24 279821 = true) := ⟨by decide +kernel⟩

private def batchData25 : List (Nat × List (Nat × Nat)) := [(1061, []), (1073, []), (1037, []), (1081, []), (1089, []), (1122, []), (1062, []), (1084, []), (1081, []), (1083, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB25 : PLift (SegmentRank.checkSegsFrom 241 279821 batchData25 290594 = true) := ⟨by decide +kernel⟩

private def batchData26 : List (Nat × List (Nat × Nat)) := [(1046, []), (1050, []), (1087, []), (1070, []), (1100, []), (1085, []), (1069, []), (1060, []), (1075, []), (1062, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB26 : PLift (SegmentRank.checkSegsFrom 251 290594 batchData26 301298 = true) := ⟨by decide +kernel⟩

private def batchData27 : List (Nat × List (Nat × Nat)) := [(1053, []), (1070, []), (1052, []), (1089, []), (1045, []), (1090, []), (1061, []), (1049, []), (1096, []), (1098, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB27 : PLift (SegmentRank.checkSegsFrom 261 301298 batchData27 312001 = true) := ⟨by decide +kernel⟩

private def batchData28 : List (Nat × List (Nat × Nat)) := [(1084, []), (1076, []), (1099, []), (1064, []), (1044, []), (1040, []), (1085, []), (1076, []), (1065, []), (1065, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB28 : PLift (SegmentRank.checkSegsFrom 271 312001 batchData28 322699 = true) := ⟨by decide +kernel⟩

private def batchData29 : List (Nat × List (Nat × Nat)) := [(1079, []), (1058, []), (1056, []), (1060, []), (1089, []), (1075, []), (1061, []), (1080, []), (1052, []), (1059, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB29 : PLift (SegmentRank.checkSegsFrom 281 322699 batchData29 333368 = true) := ⟨by decide +kernel⟩

private def batchData30 : List (Nat × List (Nat × Nat)) := [(1053, []), (1050, []), (1066, []), (1063, []), (1077, []), (1065, []), (1073, []), (1096, []), (1067, []), (1054, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB30 : PLift (SegmentRank.checkSegsFrom 291 333368 batchData30 344032 = true) := ⟨by decide +kernel⟩

private def batchData31 : List (Nat × List (Nat × Nat)) := [(1074, []), (1068, []), (1085, []), (1067, []), (1047, []), (1071, []), (1043, [(351227,12281)]), (1065, []), (1058, []), (1068, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB31 : PLift (SegmentRank.checkSegsFrom 301 344032 batchData31 354678 = true) := ⟨by decide +kernel⟩

private def batchData32 : List (Nat × List (Nat × Nat)) := [(1042, []), (1061, []), (1073, []), (1053, []), (1045, []), (1043, []), (1080, []), (1065, []), (1055, []), (1073, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB32 : PLift (SegmentRank.checkSegsFrom 311 354678 batchData32 365268 = true) := ⟨by decide +kernel⟩

private def batchData33 : List (Nat × List (Nat × Nat)) := [(1070, []), (1052, []), (1067, []), (1036, []), (1071, []), (1053, []), (1046, []), (1082, []), (1033, []), (1062, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB33 : PLift (SegmentRank.checkSegsFrom 321 365268 batchData33 375840 = true) := ⟨by decide +kernel⟩

private def batchData34 : List (Nat × List (Nat × Nat)) := [(1063, []), (1054, []), (1057, []), (1047, []), (1052, []), (1045, []), (1060, []), (1032, []), (1061, []), (1049, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB34 : PLift (SegmentRank.checkSegsFrom 331 375840 batchData34 386360 = true) := ⟨by decide +kernel⟩

private def batchData35 : List (Nat × List (Nat × Nat)) := [(1048, []), (1052, []), (1053, []), (1031, []), (1037, []), (1045, []), (1084, []), (1062, []), (1045, []), (1051, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB35 : PLift (SegmentRank.checkSegsFrom 341 386360 batchData35 396868 = true) := ⟨by decide +kernel⟩

private def batchData36 : List (Nat × List (Nat × Nat)) := [(1039, []), (1042, []), (1039, []), (1064, []), (1042, []), (1053, []), (1032, []), (1059, []), (1077, []), (1077, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB36 : PLift (SegmentRank.checkSegsFrom 351 396868 batchData36 407392 = true) := ⟨by decide +kernel⟩

private def batchData37 : List (Nat × List (Nat × Nat)) := [(1067, []), (1048, []), (1047, []), (1035, []), (1040, []), (1066, []), (1076, []), (1010, []), (1044, []), (1048, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB37 : PLift (SegmentRank.checkSegsFrom 361 407392 batchData37 417873 = true) := ⟨by decide +kernel⟩

private def batchData38 : List (Nat × List (Nat × Nat)) := [(1026, []), (1078, []), (1039, []), (1047, []), (1056, []), (1053, []), (1013, []), (1074, []), (1017, []), (1059, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB38 : PLift (SegmentRank.checkSegsFrom 371 417873 batchData38 428335 = true) := ⟨by decide +kernel⟩

private def batchData39 : List (Nat × List (Nat × Nat)) := [(1052, []), (1050, []), (1065, []), (1088, []), (1038, []), (1041, [(434276,10107)]), (1042, []), (1019, []), (1014, []), (1056, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB39 : PLift (SegmentRank.checkSegsFrom 381 428335 batchData39 438800 = true) := ⟨by decide +kernel⟩

private def batchData40 : List (Nat × List (Nat × Nat)) := [(1039, []), (1023, []), (1060, []), (1041, []), (1024, []), (1074, []), (1034, []), (1045, []), (1042, []), (1044, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB40 : PLift (SegmentRank.checkSegsFrom 391 438800 batchData40 449226 = true) := ⟨by decide +kernel⟩

private def batchData41 : List (Nat × List (Nat × Nat)) := [(1071, []), (1042, []), (1073, []), (1004, []), (1035, []), (1035, []), (1032, []), (1046, []), (1072, []), (1043, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB41 : PLift (SegmentRank.checkSegsFrom 401 449226 batchData41 459679 = true) := ⟨by decide +kernel⟩

private def batchData42 : List (Nat × List (Nat × Nat)) := [(1039, []), (1056, []), (1032, []), (1024, []), (1051, []), (1044, []), (1044, []), (1075, []), (1045, []), (1053, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB42 : PLift (SegmentRank.checkSegsFrom 411 459679 batchData42 470142 = true) := ⟨by decide +kernel⟩

private def batchData43 : List (Nat × List (Nat × Nat)) := [(1030, []), (1031, []), (1045, []), (1068, []), (1040, []), (1032, []), (1027, []), (1065, []), (1063, []), (1042, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB43 : PLift (SegmentRank.checkSegsFrom 421 470142 batchData43 480585 = true) := ⟨by decide +kernel⟩

private def batchData44 : List (Nat × List (Nat × Nat)) := [(1030, []), (1044, []), (1056, []), (1016, []), (1024, []), (1039, []), (1026, []), (1037, []), (1030, []), (1039, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB44 : PLift (SegmentRank.checkSegsFrom 431 480585 batchData44 490926 = true) := ⟨by decide +kernel⟩

private def batchData45 : List (Nat × List (Nat × Nat)) := [(1034, []), (1042, []), (1049, []), (1038, []), (1029, []), (1038, []), (1022, []), (1035, []), (1029, []), (1052, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB45 : PLift (SegmentRank.checkSegsFrom 441 490926 batchData45 501294 = true) := ⟨by decide +kernel⟩

private def batchData46 : List (Nat × List (Nat × Nat)) := [(1010, []), (1042, []), (1033, []), (1054, []), (1006, []), (1054, []), (1003, []), (1031, []), (1026, []), (1066, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB46 : PLift (SegmentRank.checkSegsFrom 451 501294 batchData46 511619 = true) := ⟨by decide +kernel⟩

private def batchData47 : List (Nat × List (Nat × Nat)) := [(1013, []), (1013, []), (1060, []), (1044, []), (1038, []), (1031, []), (1037, []), (1029, []), (1055, []), (1025, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB47 : PLift (SegmentRank.checkSegsFrom 461 511619 batchData47 521964 = true) := ⟨by decide +kernel⟩

private def batchData48 : List (Nat × List (Nat × Nat)) := [(1024, []), (1019, []), (1027, []), (1034, []), (1004, []), (1065, []), (1011, []), (1069, []), (1035, []), (1034, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB48 : PLift (SegmentRank.checkSegsFrom 471 521964 batchData48 532286 = true) := ⟨by decide +kernel⟩

private def batchData49 : List (Nat × List (Nat × Nat)) := [(1042, []), (1021, []), (1026, []), (1042, []), (1014, []), (1043, []), (1019, []), (1023, []), (1026, []), (1016, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB49 : PLift (SegmentRank.checkSegsFrom 481 532286 batchData49 542558 = true) := ⟨by decide +kernel⟩

private def batchData50 : List (Nat × List (Nat × Nat)) := [(1047, []), (1025, []), (1007, []), (1009, []), (1066, []), (999, []), (1042, []), (1019, []), (1042, []), (1044, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB50 : PLift (SegmentRank.checkSegsFrom 491 542558 batchData50 552858 = true) := ⟨by decide +kernel⟩

private def batchData51 : List (Nat × List (Nat × Nat)) := [(1025, []), (1042, []), (1017, []), (1016, []), (1033, []), (1044, []), (1024, []), (1011, []), (1059, []), (996, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB51 : PLift (SegmentRank.checkSegsFrom 501 552858 batchData51 563125 = true) := ⟨by decide +kernel⟩

private def batchData52 : List (Nat × List (Nat × Nat)) := [(1038, []), (1021, []), (1030, []), (1014, []), (1006, []), (1017, []), (1053, []), (1030, []), (1032, []), (1048, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB52 : PLift (SegmentRank.checkSegsFrom 511 563125 batchData52 573414 = true) := ⟨by decide +kernel⟩

private def batchData53 : List (Nat × List (Nat × Nat)) := [(1028, []), (1018, []), (1060, []), (1021, []), (1039, []), (1011, []), (1029, []), (1037, []), (1010, []), (1039, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB53 : PLift (SegmentRank.checkSegsFrom 521 573414 batchData53 583706 = true) := ⟨by decide +kernel⟩

private def batchData54 : List (Nat × List (Nat × Nat)) := [(1046, []), (1039, []), (1008, []), (1046, []), (1022, []), (1029, []), (1014, []), (1023, []), (1004, []), (1021, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB54 : PLift (SegmentRank.checkSegsFrom 531 583706 batchData54 593958 = true) := ⟨by decide +kernel⟩

private def batchData55 : List (Nat × List (Nat × Nat)) := [(1022, [(594164,3547)]), (1022, []), (1014, []), (1055, []), (1015, []), (1014, []), (1008, []), (1047, []), (988, []), (1012, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB55 : PLift (SegmentRank.checkSegsFrom 541 593958 batchData55 604155 = true) := ⟨by decide +kernel⟩

private def batchData56 : List (Nat × List (Nat × Nat)) := [(1015, []), (1012, []), (1016, []), (1046, []), (1024, []), (994, []), (1044, []), (1006, []), (1022, []), (1040, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB56 : PLift (SegmentRank.checkSegsFrom 551 604155 batchData56 614374 = true) := ⟨by decide +kernel⟩

private def batchData57 : List (Nat × List (Nat × Nat)) := [(1019, []), (1045, []), (1026, []), (1028, []), (1019, []), (1014, []), (1034, []), (1001, []), (1041, []), (1023, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB57 : PLift (SegmentRank.checkSegsFrom 561 614374 batchData57 624624 = true) := ⟨by decide +kernel⟩

private def batchData58 : List (Nat × List (Nat × Nat)) := [(1032, []), (1003, []), (1011, []), (1018, []), (998, []), (1019, []), (1015, []), (1012, []), (1023, []), (1016, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB58 : PLift (SegmentRank.checkSegsFrom 571 624624 batchData58 634771 = true) := ⟨by decide +kernel⟩

private def batchData59 : List (Nat × List (Nat × Nat)) := [(1033, []), (1000, []), (1016, []), (1066, [(638568,11661)]), (1029, []), (1012, []), (1012, []), (1034, []), (1018, []), (1029, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB59 : PLift (SegmentRank.checkSegsFrom 581 634771 batchData59 645020 = true) := ⟨by decide +kernel⟩

private def batchData60 : List (Nat × List (Nat × Nat)) := [(985, []), (1020, []), (1028, []), (1031, []), (998, []), (1006, []), (1026, []), (1015, []), (1041, []), (990, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB60 : PLift (SegmentRank.checkSegsFrom 591 645020 batchData60 655160 = true) := ⟨by decide +kernel⟩

private def batchData61 : List (Nat × List (Nat × Nat)) := [(1020, []), (995, []), (1022, []), (1000, []), (999, []), (1031, []), (999, []), (1013, []), (989, []), (1008, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB61 : PLift (SegmentRank.checkSegsFrom 601 655160 batchData61 665236 = true) := ⟨by decide +kernel⟩

private def batchData62 : List (Nat × List (Nat × Nat)) := [(1034, []), (1022, []), (1031, []), (1009, []), (1020, [(669915,9149), (670295,15467)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def segB62 : PLift (SegmentRank.checkSegsFrom 611 665236 batchData62 670352 = true) := ⟨by decide +kernel⟩

private def allCollected : List (Nat × Nat) :=
  SegmentRank.collectTargets 0 batchData0 ++
  SegmentRank.collectTargets 1 batchData1 ++
  SegmentRank.collectTargets 11 batchData2 ++
  SegmentRank.collectTargets 21 batchData3 ++
  SegmentRank.collectTargets 31 batchData4 ++
  SegmentRank.collectTargets 41 batchData5 ++
  SegmentRank.collectTargets 51 batchData6 ++
  SegmentRank.collectTargets 61 batchData7 ++
  SegmentRank.collectTargets 71 batchData8 ++
  SegmentRank.collectTargets 81 batchData9 ++
  SegmentRank.collectTargets 91 batchData10 ++
  SegmentRank.collectTargets 121 batchData13 ++
  SegmentRank.collectTargets 211 batchData22 ++
  SegmentRank.collectTargets 301 batchData31 ++
  SegmentRank.collectTargets 381 batchData39 ++
  SegmentRank.collectTargets 541 batchData55 ++
  SegmentRank.collectTargets 581 batchData59 ++
  SegmentRank.collectTargets 611 batchData62

private def primeTree : PrimeMap.PrimeTree :=
  (.node 560 4057 (.node 280 1811 (.node 140 809 (.node 70 349 (.node 35 149 (.node 18 61 (.node 9 23 (.node 5 11 (.node 3 5 (.node 2 3 (.node 1 2 .empty .empty) .empty) (.node 4 7 .empty .empty)) (.node 7 17 (.node 6 13 .empty .empty) (.node 8 19 .empty .empty))) (.node 14 43 (.node 12 37 (.node 11 31 (.node 10 29 .empty .empty) .empty) (.node 13 41 .empty .empty)) (.node 16 53 (.node 15 47 .empty .empty) (.node 17 59 .empty .empty)))) (.node 27 103 (.node 23 83 (.node 21 73 (.node 20 71 (.node 19 67 .empty .empty) .empty) (.node 22 79 .empty .empty)) (.node 25 97 (.node 24 89 .empty .empty) (.node 26 101 .empty .empty))) (.node 31 127 (.node 29 109 (.node 28 107 .empty .empty) (.node 30 113 .empty .empty)) (.node 33 137 (.node 32 131 .empty .empty) (.node 34 139 .empty .empty))))) (.node 53 241 (.node 44 193 (.node 40 173 (.node 38 163 (.node 37 157 (.node 36 151 .empty .empty) .empty) (.node 39 167 .empty .empty)) (.node 42 181 (.node 41 179 .empty .empty) (.node 43 191 .empty .empty))) (.node 49 227 (.node 47 211 (.node 46 199 (.node 45 197 .empty .empty) .empty) (.node 48 223 .empty .empty)) (.node 51 233 (.node 50 229 .empty .empty) (.node 52 239 .empty .empty)))) (.node 62 293 (.node 58 271 (.node 56 263 (.node 55 257 (.node 54 251 .empty .empty) .empty) (.node 57 269 .empty .empty)) (.node 60 281 (.node 59 277 .empty .empty) (.node 61 283 .empty .empty))) (.node 66 317 (.node 64 311 (.node 63 307 .empty .empty) (.node 65 313 .empty .empty)) (.node 68 337 (.node 67 331 .empty .empty) (.node 69 347 .empty .empty)))))) (.node 105 571 (.node 88 457 (.node 79 401 (.node 75 379 (.node 73 367 (.node 72 359 (.node 71 353 .empty .empty) .empty) (.node 74 373 .empty .empty)) (.node 77 389 (.node 76 383 .empty .empty) (.node 78 397 .empty .empty))) (.node 84 433 (.node 82 421 (.node 81 419 (.node 80 409 .empty .empty) .empty) (.node 83 431 .empty .empty)) (.node 86 443 (.node 85 439 .empty .empty) (.node 87 449 .empty .empty)))) (.node 97 509 (.node 93 487 (.node 91 467 (.node 90 463 (.node 89 461 .empty .empty) .empty) (.node 92 479 .empty .empty)) (.node 95 499 (.node 94 491 .empty .empty) (.node 96 503 .empty .empty))) (.node 101 547 (.node 99 523 (.node 98 521 .empty .empty) (.node 100 541 .empty .empty)) (.node 103 563 (.node 102 557 .empty .empty) (.node 104 569 .empty .empty))))) (.node 123 677 (.node 114 619 (.node 110 601 (.node 108 593 (.node 107 587 (.node 106 577 .empty .empty) .empty) (.node 109 599 .empty .empty)) (.node 112 613 (.node 111 607 .empty .empty) (.node 113 617 .empty .empty))) (.node 119 653 (.node 117 643 (.node 116 641 (.node 115 631 .empty .empty) .empty) (.node 118 647 .empty .empty)) (.node 121 661 (.node 120 659 .empty .empty) (.node 122 673 .empty .empty)))) (.node 132 743 (.node 128 719 (.node 126 701 (.node 125 691 (.node 124 683 .empty .empty) .empty) (.node 127 709 .empty .empty)) (.node 130 733 (.node 129 727 .empty .empty) (.node 131 739 .empty .empty))) (.node 136 769 (.node 134 757 (.node 133 751 .empty .empty) (.node 135 761 .empty .empty)) (.node 138 787 (.node 137 773 .empty .empty) (.node 139 797 .empty .empty))))))) (.node 210 1291 (.node 175 1039 (.node 158 929 (.node 149 859 (.node 145 829 (.node 143 823 (.node 142 821 (.node 141 811 .empty .empty) .empty) (.node 144 827 .empty .empty)) (.node 147 853 (.node 146 839 .empty .empty) (.node 148 857 .empty .empty))) (.node 154 887 (.node 152 881 (.node 151 877 (.node 150 863 .empty .empty) .empty) (.node 153 883 .empty .empty)) (.node 156 911 (.node 155 907 .empty .empty) (.node 157 919 .empty .empty)))) (.node 167 991 (.node 163 967 (.node 161 947 (.node 160 941 (.node 159 937 .empty .empty) .empty) (.node 162 953 .empty .empty)) (.node 165 977 (.node 164 971 .empty .empty) (.node 166 983 .empty .empty))) (.node 171 1019 (.node 169 1009 (.node 168 997 .empty .empty) (.node 170 1013 .empty .empty)) (.node 173 1031 (.node 172 1021 .empty .empty) (.node 174 1033 .empty .empty))))) (.node 193 1171 (.node 184 1097 (.node 180 1069 (.node 178 1061 (.node 177 1051 (.node 176 1049 .empty .empty) .empty) (.node 179 1063 .empty .empty)) (.node 182 1091 (.node 181 1087 .empty .empty) (.node 183 1093 .empty .empty))) (.node 189 1129 (.node 187 1117 (.node 186 1109 (.node 185 1103 .empty .empty) .empty) (.node 188 1123 .empty .empty)) (.node 191 1153 (.node 190 1151 .empty .empty) (.node 192 1163 .empty .empty)))) (.node 202 1231 (.node 198 1213 (.node 196 1193 (.node 195 1187 (.node 194 1181 .empty .empty) .empty) (.node 197 1201 .empty .empty)) (.node 200 1223 (.node 199 1217 .empty .empty) (.node 201 1229 .empty .empty))) (.node 206 1277 (.node 204 1249 (.node 203 1237 .empty .empty) (.node 205 1259 .empty .empty)) (.node 208 1283 (.node 207 1279 .empty .empty) (.node 209 1289 .empty .empty)))))) (.node 245 1553 (.node 228 1439 (.node 219 1367 (.node 215 1319 (.node 213 1303 (.node 212 1301 (.node 211 1297 .empty .empty) .empty) (.node 214 1307 .empty .empty)) (.node 217 1327 (.node 216 1321 .empty .empty) (.node 218 1361 .empty .empty))) (.node 224 1423 (.node 222 1399 (.node 221 1381 (.node 220 1373 .empty .empty) .empty) (.node 223 1409 .empty .empty)) (.node 226 1429 (.node 225 1427 .empty .empty) (.node 227 1433 .empty .empty)))) (.node 237 1489 (.node 233 1471 (.node 231 1453 (.node 230 1451 (.node 229 1447 .empty .empty) .empty) (.node 232 1459 .empty .empty)) (.node 235 1483 (.node 234 1481 .empty .empty) (.node 236 1487 .empty .empty))) (.node 241 1523 (.node 239 1499 (.node 238 1493 .empty .empty) (.node 240 1511 .empty .empty)) (.node 243 1543 (.node 242 1531 .empty .empty) (.node 244 1549 .empty .empty))))) (.node 263 1669 (.node 254 1609 (.node 250 1583 (.node 248 1571 (.node 247 1567 (.node 246 1559 .empty .empty) .empty) (.node 249 1579 .empty .empty)) (.node 252 1601 (.node 251 1597 .empty .empty) (.node 253 1607 .empty .empty))) (.node 259 1637 (.node 257 1621 (.node 256 1619 (.node 255 1613 .empty .empty) .empty) (.node 258 1627 .empty .empty)) (.node 261 1663 (.node 260 1657 .empty .empty) (.node 262 1667 .empty .empty)))) (.node 272 1747 (.node 268 1721 (.node 266 1699 (.node 265 1697 (.node 264 1693 .empty .empty) .empty) (.node 267 1709 .empty .empty)) (.node 270 1733 (.node 269 1723 .empty .empty) (.node 271 1741 .empty .empty))) (.node 276 1783 (.node 274 1759 (.node 273 1753 .empty .empty) (.node 275 1777 .empty .empty)) (.node 278 1789 (.node 277 1787 .empty .empty) (.node 279 1801 .empty .empty)))))))) (.node 420 2903 (.node 350 2357 (.node 315 2087 (.node 298 1973 (.node 289 1879 (.node 285 1867 (.node 283 1847 (.node 282 1831 (.node 281 1823 .empty .empty) .empty) (.node 284 1861 .empty .empty)) (.node 287 1873 (.node 286 1871 .empty .empty) (.node 288 1877 .empty .empty))) (.node 294 1931 (.node 292 1907 (.node 291 1901 (.node 290 1889 .empty .empty) .empty) (.node 293 1913 .empty .empty)) (.node 296 1949 (.node 295 1933 .empty .empty) (.node 297 1951 .empty .empty)))) (.node 307 2027 (.node 303 1999 (.node 301 1993 (.node 300 1987 (.node 299 1979 .empty .empty) .empty) (.node 302 1997 .empty .empty)) (.node 305 2011 (.node 304 2003 .empty .empty) (.node 306 2017 .empty .empty))) (.node 311 2063 (.node 309 2039 (.node 308 2029 .empty .empty) (.node 310 2053 .empty .empty)) (.node 313 2081 (.node 312 2069 .empty .empty) (.node 314 2083 .empty .empty))))) (.node 333 2239 (.node 324 2143 (.node 320 2129 (.node 318 2111 (.node 317 2099 (.node 316 2089 .empty .empty) .empty) (.node 319 2113 .empty .empty)) (.node 322 2137 (.node 321 2131 .empty .empty) (.node 323 2141 .empty .empty))) (.node 329 2207 (.node 327 2179 (.node 326 2161 (.node 325 2153 .empty .empty) .empty) (.node 328 2203 .empty .empty)) (.node 331 2221 (.node 330 2213 .empty .empty) (.node 332 2237 .empty .empty)))) (.node 342 2297 (.node 338 2273 (.node 336 2267 (.node 335 2251 (.node 334 2243 .empty .empty) .empty) (.node 337 2269 .empty .empty)) (.node 340 2287 (.node 339 2281 .empty .empty) (.node 341 2293 .empty .empty))) (.node 346 2339 (.node 344 2311 (.node 343 2309 .empty .empty) (.node 345 2333 .empty .empty)) (.node 348 2347 (.node 347 2341 .empty .empty) (.node 349 2351 .empty .empty)))))) (.node 385 2659 (.node 368 2503 (.node 359 2417 (.node 355 2389 (.node 353 2381 (.node 352 2377 (.node 351 2371 .empty .empty) .empty) (.node 354 2383 .empty .empty)) (.node 357 2399 (.node 356 2393 .empty .empty) (.node 358 2411 .empty .empty))) (.node 364 2459 (.node 362 2441 (.node 361 2437 (.node 360 2423 .empty .empty) .empty) (.node 363 2447 .empty .empty)) (.node 366 2473 (.node 365 2467 .empty .empty) (.node 367 2477 .empty .empty)))) (.node 377 2591 (.node 373 2549 (.node 371 2539 (.node 370 2531 (.node 369 2521 .empty .empty) .empty) (.node 372 2543 .empty .empty)) (.node 375 2557 (.node 374 2551 .empty .empty) (.node 376 2579 .empty .empty))) (.node 381 2621 (.node 379 2609 (.node 378 2593 .empty .empty) (.node 380 2617 .empty .empty)) (.node 383 2647 (.node 382 2633 .empty .empty) (.node 384 2657 .empty .empty))))) (.node 403 2767 (.node 394 2707 (.node 390 2687 (.node 388 2677 (.node 387 2671 (.node 386 2663 .empty .empty) .empty) (.node 389 2683 .empty .empty)) (.node 392 2693 (.node 391 2689 .empty .empty) (.node 393 2699 .empty .empty))) (.node 399 2731 (.node 397 2719 (.node 396 2713 (.node 395 2711 .empty .empty) .empty) (.node 398 2729 .empty .empty)) (.node 401 2749 (.node 400 2741 .empty .empty) (.node 402 2753 .empty .empty)))) (.node 412 2837 (.node 408 2801 (.node 406 2791 (.node 405 2789 (.node 404 2777 .empty .empty) .empty) (.node 407 2797 .empty .empty)) (.node 410 2819 (.node 409 2803 .empty .empty) (.node 411 2833 .empty .empty))) (.node 416 2861 (.node 414 2851 (.node 413 2843 .empty .empty) (.node 415 2857 .empty .empty)) (.node 418 2887 (.node 417 2879 .empty .empty) (.node 419 2897 .empty .empty))))))) (.node 490 3511 (.node 455 3217 (.node 438 3061 (.node 429 2971 (.node 425 2953 (.node 423 2927 (.node 422 2917 (.node 421 2909 .empty .empty) .empty) (.node 424 2939 .empty .empty)) (.node 427 2963 (.node 426 2957 .empty .empty) (.node 428 2969 .empty .empty))) (.node 434 3023 (.node 432 3011 (.node 431 3001 (.node 430 2999 .empty .empty) .empty) (.node 433 3019 .empty .empty)) (.node 436 3041 (.node 435 3037 .empty .empty) (.node 437 3049 .empty .empty)))) (.node 447 3163 (.node 443 3109 (.node 441 3083 (.node 440 3079 (.node 439 3067 .empty .empty) .empty) (.node 442 3089 .empty .empty)) (.node 445 3121 (.node 444 3119 .empty .empty) (.node 446 3137 .empty .empty))) (.node 451 3187 (.node 449 3169 (.node 448 3167 .empty .empty) (.node 450 3181 .empty .empty)) (.node 453 3203 (.node 452 3191 .empty .empty) (.node 454 3209 .empty .empty))))) (.node 473 3359 (.node 464 3301 (.node 460 3257 (.node 458 3251 (.node 457 3229 (.node 456 3221 .empty .empty) .empty) (.node 459 3253 .empty .empty)) (.node 462 3271 (.node 461 3259 .empty .empty) (.node 463 3299 .empty .empty))) (.node 469 3329 (.node 467 3319 (.node 466 3313 (.node 465 3307 .empty .empty) .empty) (.node 468 3323 .empty .empty)) (.node 471 3343 (.node 470 3331 .empty .empty) (.node 472 3347 .empty .empty)))) (.node 482 3449 (.node 478 3391 (.node 476 3373 (.node 475 3371 (.node 474 3361 .empty .empty) .empty) (.node 477 3389 .empty .empty)) (.node 480 3413 (.node 479 3407 .empty .empty) (.node 481 3433 .empty .empty))) (.node 486 3467 (.node 484 3461 (.node 483 3457 .empty .empty) (.node 485 3463 .empty .empty)) (.node 488 3491 (.node 487 3469 .empty .empty) (.node 489 3499 .empty .empty)))))) (.node 525 3769 (.node 508 3631 (.node 499 3559 (.node 495 3539 (.node 493 3529 (.node 492 3527 (.node 491 3517 .empty .empty) .empty) (.node 494 3533 .empty .empty)) (.node 497 3547 (.node 496 3541 .empty .empty) (.node 498 3557 .empty .empty))) (.node 504 3607 (.node 502 3583 (.node 501 3581 (.node 500 3571 .empty .empty) .empty) (.node 503 3593 .empty .empty)) (.node 506 3617 (.node 505 3613 .empty .empty) (.node 507 3623 .empty .empty)))) (.node 517 3701 (.node 513 3673 (.node 511 3659 (.node 510 3643 (.node 509 3637 .empty .empty) .empty) (.node 512 3671 .empty .empty)) (.node 515 3691 (.node 514 3677 .empty .empty) (.node 516 3697 .empty .empty))) (.node 521 3733 (.node 519 3719 (.node 518 3709 .empty .empty) (.node 520 3727 .empty .empty)) (.node 523 3761 (.node 522 3739 .empty .empty) (.node 524 3767 .empty .empty))))) (.node 543 3919 (.node 534 3851 (.node 530 3821 (.node 528 3797 (.node 527 3793 (.node 526 3779 .empty .empty) .empty) (.node 529 3803 .empty .empty)) (.node 532 3833 (.node 531 3823 .empty .empty) (.node 533 3847 .empty .empty))) (.node 539 3889 (.node 537 3877 (.node 536 3863 (.node 535 3853 .empty .empty) .empty) (.node 538 3881 .empty .empty)) (.node 541 3911 (.node 540 3907 .empty .empty) (.node 542 3917 .empty .empty)))) (.node 552 4003 (.node 548 3947 (.node 546 3931 (.node 545 3929 (.node 544 3923 .empty .empty) .empty) (.node 547 3943 .empty .empty)) (.node 550 3989 (.node 549 3967 .empty .empty) (.node 551 4001 .empty .empty))) (.node 556 4021 (.node 554 4013 (.node 553 4007 .empty .empty) (.node 555 4019 .empty .empty)) (.node 558 4049 (.node 557 4027 .empty .empty) (.node 559 4051 .empty .empty))))))))) (.node 1111 8933 (.node 700 5279 (.node 630 4657 (.node 595 4357 (.node 578 4219 (.node 569 4133 (.node 565 4099 (.node 563 4091 (.node 562 4079 (.node 561 4073 .empty .empty) .empty) (.node 564 4093 .empty .empty)) (.node 567 4127 (.node 566 4111 .empty .empty) (.node 568 4129 .empty .empty))) (.node 574 4177 (.node 572 4157 (.node 571 4153 (.node 570 4139 .empty .empty) .empty) (.node 573 4159 .empty .empty)) (.node 576 4211 (.node 575 4201 .empty .empty) (.node 577 4217 .empty .empty)))) (.node 587 4273 (.node 583 4253 (.node 581 4241 (.node 580 4231 (.node 579 4229 .empty .empty) .empty) (.node 582 4243 .empty .empty)) (.node 585 4261 (.node 584 4259 .empty .empty) (.node 586 4271 .empty .empty))) (.node 591 4327 (.node 589 4289 (.node 588 4283 .empty .empty) (.node 590 4297 .empty .empty)) (.node 593 4339 (.node 592 4337 .empty .empty) (.node 594 4349 .empty .empty))))) (.node 613 4517 (.node 604 4447 (.node 600 4409 (.node 598 4391 (.node 597 4373 (.node 596 4363 .empty .empty) .empty) (.node 599 4397 .empty .empty)) (.node 602 4423 (.node 601 4421 .empty .empty) (.node 603 4441 .empty .empty))) (.node 609 4483 (.node 607 4463 (.node 606 4457 (.node 605 4451 .empty .empty) .empty) (.node 608 4481 .empty .empty)) (.node 611 4507 (.node 610 4493 .empty .empty) (.node 612 4513 .empty .empty)))) (.node 622 4597 (.node 618 4561 (.node 616 4547 (.node 615 4523 (.node 614 4519 .empty .empty) .empty) (.node 617 4549 .empty .empty)) (.node 620 4583 (.node 619 4567 .empty .empty) (.node 621 4591 .empty .empty))) (.node 626 4639 (.node 624 4621 (.node 623 4603 .empty .empty) (.node 625 4637 .empty .empty)) (.node 628 4649 (.node 627 4643 .empty .empty) (.node 629 4651 .empty .empty)))))) (.node 665 4969 (.node 648 4813 (.node 639 4733 (.node 635 4703 (.node 633 4679 (.node 632 4673 (.node 631 4663 .empty .empty) .empty) (.node 634 4691 .empty .empty)) (.node 637 4723 (.node 636 4721 .empty .empty) (.node 638 4729 .empty .empty))) (.node 644 4789 (.node 642 4783 (.node 641 4759 (.node 640 4751 .empty .empty) .empty) (.node 643 4787 .empty .empty)) (.node 646 4799 (.node 645 4793 .empty .empty) (.node 647 4801 .empty .empty)))) (.node 657 4919 (.node 653 4877 (.node 651 4861 (.node 650 4831 (.node 649 4817 .empty .empty) .empty) (.node 652 4871 .empty .empty)) (.node 655 4903 (.node 654 4889 .empty .empty) (.node 656 4909 .empty .empty))) (.node 661 4943 (.node 659 4933 (.node 658 4931 .empty .empty) (.node 660 4937 .empty .empty)) (.node 663 4957 (.node 662 4951 .empty .empty) (.node 664 4967 .empty .empty))))) (.node 683 5107 (.node 674 5023 (.node 670 5003 (.node 668 4993 (.node 667 4987 (.node 666 4973 .empty .empty) .empty) (.node 669 4999 .empty .empty)) (.node 672 5011 (.node 671 5009 .empty .empty) (.node 673 5021 .empty .empty))) (.node 679 5081 (.node 677 5059 (.node 676 5051 (.node 675 5039 .empty .empty) .empty) (.node 678 5077 .empty .empty)) (.node 681 5099 (.node 680 5087 .empty .empty) (.node 682 5101 .empty .empty)))) (.node 692 5197 (.node 688 5167 (.node 686 5147 (.node 685 5119 (.node 684 5113 .empty .empty) .empty) (.node 687 5153 .empty .empty)) (.node 690 5179 (.node 689 5171 .empty .empty) (.node 691 5189 .empty .empty))) (.node 696 5233 (.node 694 5227 (.node 693 5209 .empty .empty) (.node 695 5231 .empty .empty)) (.node 698 5261 (.node 697 5237 .empty .empty) (.node 699 5273 .empty .empty))))))) (.node 770 5857 (.node 735 5569 (.node 718 5437 (.node 709 5381 (.node 705 5323 (.node 703 5303 (.node 702 5297 (.node 701 5281 .empty .empty) .empty) (.node 704 5309 .empty .empty)) (.node 707 5347 (.node 706 5333 .empty .empty) (.node 708 5351 .empty .empty))) (.node 714 5413 (.node 712 5399 (.node 711 5393 (.node 710 5387 .empty .empty) .empty) (.node 713 5407 .empty .empty)) (.node 716 5419 (.node 715 5417 .empty .empty) (.node 717 5431 .empty .empty)))) (.node 727 5503 (.node 723 5477 (.node 721 5449 (.node 720 5443 (.node 719 5441 .empty .empty) .empty) (.node 722 5471 .empty .empty)) (.node 725 5483 (.node 724 5479 .empty .empty) (.node 726 5501 .empty .empty))) (.node 731 5527 (.node 729 5519 (.node 728 5507 .empty .empty) (.node 730 5521 .empty .empty)) (.node 733 5557 (.node 732 5531 .empty .empty) (.node 734 5563 .empty .empty))))) (.node 753 5717 (.node 744 5653 (.node 740 5639 (.node 738 5591 (.node 737 5581 (.node 736 5573 .empty .empty) .empty) (.node 739 5623 .empty .empty)) (.node 742 5647 (.node 741 5641 .empty .empty) (.node 743 5651 .empty .empty))) (.node 749 5689 (.node 747 5669 (.node 746 5659 (.node 745 5657 .empty .empty) .empty) (.node 748 5683 .empty .empty)) (.node 751 5701 (.node 750 5693 .empty .empty) (.node 752 5711 .empty .empty)))) (.node 762 5807 (.node 758 5779 (.node 756 5743 (.node 755 5741 (.node 754 5737 .empty .empty) .empty) (.node 757 5749 .empty .empty)) (.node 760 5791 (.node 759 5783 .empty .empty) (.node 761 5801 .empty .empty))) (.node 766 5839 (.node 764 5821 (.node 763 5813 .empty .empty) (.node 765 5827 .empty .empty)) (.node 768 5849 (.node 767 5843 .empty .empty) (.node 769 5851 .empty .empty)))))) (.node 843 6521 (.node 788 6043 (.node 779 5927 (.node 775 5881 (.node 773 5869 (.node 772 5867 (.node 771 5861 .empty .empty) .empty) (.node 774 5879 .empty .empty)) (.node 777 5903 (.node 776 5897 .empty .empty) (.node 778 5923 .empty .empty))) (.node 784 6007 (.node 782 5981 (.node 781 5953 (.node 780 5939 .empty .empty) .empty) (.node 783 5987 .empty .empty)) (.node 786 6029 (.node 785 6011 .empty .empty) (.node 787 6037 .empty .empty)))) (.node 797 6113 (.node 793 6079 (.node 791 6067 (.node 790 6053 (.node 789 6047 .empty .empty) .empty) (.node 792 6073 .empty .empty)) (.node 795 6091 (.node 794 6089 .empty .empty) (.node 796 6101 .empty .empty))) (.node 805 6197 (.node 799 6131 (.node 798 6121 .empty .empty) (.node 800 6133 .empty .empty)) (.node 814 6263 (.node 810 6221 .empty .empty) (.node 816 6271 .empty .empty))))) (.node 959 7559 (.node 903 7019 (.node 882 6857 (.node 858 6659 (.node 852 6581 (.node 846 6551 .empty .empty) .empty) (.node 869 6737 .empty .empty)) (.node 893 6959 (.node 888 6907 .empty .empty) (.node 897 6977 .empty .empty))) (.node 938 7369 (.node 916 7159 (.node 914 7129 (.node 911 7109 .empty .empty) .empty) (.node 924 7229 .empty .empty)) (.node 947 7481 (.node 945 7459 .empty .empty) (.node 955 7537 .empty .empty)))) (.node 999 7907 (.node 985 7759 (.node 971 7649 (.node 962 7577 (.node 961 7573 .empty .empty) .empty) (.node 984 7757 .empty .empty)) (.node 996 7879 (.node 995 7877 .empty .empty) (.node 998 7901 .empty .empty))) (.node 1076 8641 (.node 1038 8273 (.node 1029 8209 .empty .empty) (.node 1075 8629 .empty .empty)) (.node 1104 8861 (.node 1091 8747 .empty .empty) (.node 1107 8887 .empty .empty)))))))) (.node 4155 39499 (.node 1944 16843 (.node 1492 12497 (.node 1290 10567 (.node 1187 9619 (.node 1144 9227 (.node 1136 9161 (.node 1116 8971 (.node 1113 8951 .empty .empty) .empty) (.node 1140 9199 .empty .empty)) (.node 1165 9419 (.node 1152 9311 .empty .empty) (.node 1183 9551 .empty .empty))) (.node 1254 10223 (.node 1219 9883 (.node 1212 9829 (.node 1203 9749 .empty .empty) .empty) (.node 1227 9949 .empty .empty)) (.node 1268 10333 (.node 1265 10313 .empty .empty) (.node 1282 10477 .empty .empty)))) (.node 1429 11927 (.node 1323 10883 (.node 1312 10771 (.node 1299 10651 (.node 1292 10597 .empty .empty) .empty) (.node 1322 10867 .empty .empty)) (.node 1414 11801 (.node 1332 10973 .empty .empty) (.node 1417 11821 .empty .empty))) (.node 1463 12241 (.node 1434 11959 (.node 1430 11933 .empty .empty) (.node 1450 12109 .empty .empty)) (.node 1471 12301 (.node 1466 12263 .empty .empty) (.node 1475 12347 .empty .empty))))) (.node 1678 14303 (.node 1584 13337 (.node 1547 12983 (.node 1537 12911 (.node 1524 12781 (.node 1520 12739 .empty .empty) .empty) (.node 1546 12979 .empty .empty)) (.node 1557 13093 (.node 1552 13033 .empty .empty) (.node 1577 13267 .empty .empty))) (.node 1632 13799 (.node 1612 13633 (.node 1589 13399 (.node 1588 13397 .empty .empty) .empty) (.node 1615 13679 .empty .empty)) (.node 1647 13931 (.node 1641 13883 .empty .empty) (.node 1677 14293 .empty .empty)))) (.node 1851 15887 (.node 1784 15277 (.node 1725 14737 (.node 1721 14713 (.node 1680 14323 .empty .empty) .empty) (.node 1783 15271 .empty .empty)) (.node 1814 15551 (.node 1788 15307 .empty .empty) (.node 1830 15679 .empty .empty))) (.node 1879 16141 (.node 1873 16091 (.node 1854 15907 .empty .empty) (.node 1874 16097 .empty .empty)) (.node 1908 16453 (.node 1901 16411 .empty .empty) (.node 1919 16573 .empty .empty)))))) (.node 2682 24103 (.node 2246 19853 (.node 2133 18679 (.node 2059 17959 (.node 2040 17783 (.node 2008 17467 (.node 2003 17417 .empty .empty) .empty) (.node 2048 17863 .empty .empty)) (.node 2089 18229 (.node 2061 17977 .empty .empty) (.node 2098 18307 .empty .empty))) (.node 2175 19181 (.node 2173 19157 (.node 2170 19121 (.node 2166 19073 .empty .empty) .empty) (.node 2174 19163 .empty .empty)) (.node 2229 19697 (.node 2181 19231 .empty .empty) (.node 2241 19801 .empty .empty)))) (.node 2549 22811 (.node 2461 21961 (.node 2393 21317 (.node 2300 20357 (.node 2297 20341 .empty .empty) .empty) (.node 2402 21397 .empty .empty)) (.node 2490 22229 (.node 2462 21977 .empty .empty) (.node 2522 22567 .empty .empty))) (.node 2634 23671 (.node 2594 23269 (.node 2551 22853 .empty .empty) (.node 2619 23557 .empty .empty)) (.node 2643 23761 (.node 2641 23747 .empty .empty) (.node 2668 23993 .empty .empty))))) (.node 3146 28901 (.node 2858 25981 (.node 2798 25367 (.node 2727 24611 (.node 2716 24473 (.node 2705 24371 .empty .empty) .empty) (.node 2728 24623 .empty .empty)) (.node 2825 25643 (.node 2822 25621 .empty .empty) (.node 2848 25889 .empty .empty))) (.node 3043 27883 (.node 2975 27127 (.node 2912 26513 (.node 2872 26119 .empty .empty) .empty) (.node 3020 27691 .empty .empty)) (.node 3081 28289 (.node 3064 28087 .empty .empty) (.node 3120 28649 .empty .empty)))) (.node 3643 34057 (.node 3326 30851 (.node 3233 29851 (.node 3208 29567 (.node 3188 29339 .empty .empty) .empty) (.node 3310 30689 .empty .empty)) (.node 3450 32159 (.node 3398 31573 .empty .empty) (.node 3514 32779 .empty .empty))) (.node 3983 37591 (.node 3809 35851 (.node 3660 34261 .empty .empty) (.node 3839 36151 .empty .empty)) (.node 4051 38377 (.node 4025 38119 .empty .empty) (.node 4114 39089 .empty .empty))))))) (.node 11561 122957 (.node 6853 68963 (.node 4854 47051 (.node 4423 42307 (.node 4315 41221 (.node 4264 40709 (.node 4238 40427 (.node 4172 39679 .empty .empty) .empty) (.node 4308 41177 .empty .empty)) (.node 4330 41387 (.node 4327 41351 .empty .empty) (.node 4331 41389 .empty .empty))) (.node 4668 44927 (.node 4604 44249 (.node 4573 43961 (.node 4509 43177 .empty .empty) .empty) (.node 4633 44563 .empty .empty)) (.node 4736 45697 (.node 4721 45541 .empty .empty) (.node 4798 46439 .empty .empty)))) (.node 5990 59233 (.node 5694 56113 (.node 5526 54323 (.node 5291 51691 (.node 4911 47639 .empty .empty) .empty) (.node 5680 55949 .empty .empty)) (.node 5835 57593 (.node 5709 56269 .empty .empty) (.node 5910 58379 .empty .empty))) (.node 6397 63793 (.node 6148 61027 (.node 6118 60689 .empty .empty) (.node 6220 61861 .empty .empty)) (.node 6510 65147 (.node 6407 63901 .empty .empty) (.node 6794 68261 .empty .empty))))) (.node 8712 89983 (.node 7725 78779 (.node 7373 74761 (.node 7248 73379 (.node 7146 72211 (.node 6933 69959 .empty .empty) .empty) (.node 7320 74197 .empty .empty)) (.node 7431 75403 (.node 7386 74891 .empty .empty) (.node 7634 77687 .empty .empty))) (.node 8412 86501 (.node 8171 83737 (.node 8119 83137 (.node 8007 81899 .empty .empty) .empty) (.node 8268 84869 .empty .empty)) (.node 8638 89189 (.node 8610 88873 .empty .empty) (.node 8644 89237 .empty .empty)))) (.node 10231 107449 (.node 9396 97771 (.node 9021 93407 (.node 8815 91151 (.node 8768 90583 .empty .empty) .empty) (.node 9195 95393 .empty .empty)) (.node 9967 104381 (.node 9773 102059 .empty .empty) (.node 10141 106373 .empty .empty))) (.node 11095 117577 (.node 10389 109279 (.node 10257 107791 .empty .empty) (.node 10558 111269 .empty .empty)) (.node 11213 118967 (.node 11130 117959 .empty .empty) (.node 11334 120397 .empty .empty)))))) (.node 26892 311183 (.node 16732 184837 (.node 13607 147209 (.node 12613 135409 (.node 12000 128189 (.node 11840 126227 (.node 11789 125651 .empty .empty) .empty) (.node 12090 129169 .empty .empty)) (.node 13167 141793 (.node 13006 139969 .empty .empty) (.node 13212 142327 .empty .empty))) (.node 15248 166919 (.node 14559 158507 (.node 14527 158071 (.node 13649 147671 .empty .empty) .empty) (.node 14629 159403 .empty .empty)) (.node 15479 169789 (.node 15327 167863 .empty .empty) (.node 16670 184073 .empty .empty)))) (.node 21191 239611 (.node 17328 192013 (.node 17261 191173 (.node 17019 188281 (.node 16833 185959 .empty .empty) .empty) (.node 17279 191459 .empty .empty)) (.node 19018 212593 (.node 18291 203857 .empty .empty) (.node 19520 218941 .empty .empty))) (.node 24617 282143 (.node 21528 243769 (.node 21367 241771 .empty .empty) (.node 22638 257497 .empty .empty)) (.node 26158 301933 (.node 25701 296129 .empty .empty) (.node 26644 307969 .empty .empty))))) (.node 77169 981439 (.node 36548 434831 (.node 30440 355783 (.node 29011 337681 (.node 28931 336689 (.node 27197 315011 .empty .empty) .empty) (.node 29059 338269 .empty .empty)) (.node 34021 402263 (.node 33361 393557 .empty .empty) (.node 35673 423667 .empty .empty))) (.node 45961 558529 (.node 42288 509947 (.node 41679 501821 .empty .empty) (.node 44912 544487 .empty .empty)) (.node 57677 715073 (.node 50401 617119 .empty .empty) (.node 65032 814747 .empty .empty)))) (.node 157333 2122151 (.node 118767 1565737 (.node 98801 1282649 (.node 97828 1268929 (.node 85416 1095733 .empty .empty) .empty) (.node 111898 1467773 .empty .empty)) (.node 152894 2057441 (.node 148815 1998277 .empty .empty) (.node 155624 2097383 .empty .empty))) (.node 594164 8867293 (.node 351227 5042171 (.node 248932 3481241 .empty .empty) (.node 434276 6334333 .empty .empty)) (.node 669915 10085311 (.node 638568 9579919 .empty .empty) (.node 670295 10091629 .empty .empty))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem hTreeEq : primeTree.toList = allCollected := by decide +kernel

private theorem hAllTargets :
    ∀ pair ∈ allCollected, OMA.S_oeis_a247975.prime pair.1 = pair.2 := by
  have hR0 : (0 : Nat) = Nat.primeCounting' (2 + 16384 * 0) := by decide
  have ⟨hR1, hT0⟩ := SegmentRank.checkSegsFrom_sound (j := 0) (curRank := 0) (batch := batchData0) (finalRank := 1900) (by decide) hR0 segB0.down
  have ⟨hR2, hT1⟩ := SegmentRank.checkSegsFrom_sound (j := 1) (curRank := 1900) (batch := batchData1) (finalRank := 16357) (by decide) hR1 segB1.down
  have ⟨hR3, hT2⟩ := SegmentRank.checkSegsFrom_sound (j := 11) (curRank := 16357) (batch := batchData2) (finalRank := 29504) (by decide) hR2 segB2.down
  have ⟨hR4, hT3⟩ := SegmentRank.checkSegsFrom_sound (j := 21) (curRank := 29504) (batch := batchData3) (finalRank := 42132) (by decide) hR3 segB3.down
  have ⟨hR5, hT4⟩ := SegmentRank.checkSegsFrom_sound (j := 31) (curRank := 42132) (batch := batchData4) (finalRank := 54439) (by decide) hR4 segB4.down
  have ⟨hR6, hT5⟩ := SegmentRank.checkSegsFrom_sound (j := 41) (curRank := 54439) (batch := batchData5) (finalRank := 66570) (by decide) hR5 segB5.down
  have ⟨hR7, hT6⟩ := SegmentRank.checkSegsFrom_sound (j := 51) (curRank := 66570) (batch := batchData6) (finalRank := 78460) (by decide) hR6 segB6.down
  have ⟨hR8, hT7⟩ := SegmentRank.checkSegsFrom_sound (j := 61) (curRank := 78460) (batch := batchData7) (finalRank := 90288) (by decide) hR7 segB7.down
  have ⟨hR9, hT8⟩ := SegmentRank.checkSegsFrom_sound (j := 71) (curRank := 90288) (batch := batchData8) (finalRank := 101953) (by decide) hR8 segB8.down
  have ⟨hR10, hT9⟩ := SegmentRank.checkSegsFrom_sound (j := 81) (curRank := 101953) (batch := batchData9) (finalRank := 113528) (by decide) hR9 segB9.down
  have ⟨hR11, hT10⟩ := SegmentRank.checkSegsFrom_sound (j := 91) (curRank := 113528) (batch := batchData10) (finalRank := 124972) (by decide) hR10 segB10.down
  have hR12 := (SegmentRank.checkSegsFrom_sound (j := 101) (curRank := 124972) (batch := batchData11) (finalRank := 136361) (by decide) hR11 segB11.down).1
  have hR13 := (SegmentRank.checkSegsFrom_sound (j := 111) (curRank := 136361) (batch := batchData12) (finalRank := 147705) (by decide) hR12 segB12.down).1
  have ⟨hR14, hT13⟩ := SegmentRank.checkSegsFrom_sound (j := 121) (curRank := 147705) (batch := batchData13) (finalRank := 159005) (by decide) hR13 segB13.down
  have hR15 := (SegmentRank.checkSegsFrom_sound (j := 131) (curRank := 159005) (batch := batchData14) (finalRank := 170208) (by decide) hR14 segB14.down).1
  have hR16 := (SegmentRank.checkSegsFrom_sound (j := 141) (curRank := 170208) (batch := batchData15) (finalRank := 181311) (by decide) hR15 segB15.down).1
  have hR17 := (SegmentRank.checkSegsFrom_sound (j := 151) (curRank := 181311) (batch := batchData16) (finalRank := 192426) (by decide) hR16 segB16.down).1
  have hR18 := (SegmentRank.checkSegsFrom_sound (j := 161) (curRank := 192426) (batch := batchData17) (finalRank := 203470) (by decide) hR17 segB17.down).1
  have hR19 := (SegmentRank.checkSegsFrom_sound (j := 171) (curRank := 203470) (batch := batchData18) (finalRank := 214492) (by decide) hR18 segB18.down).1
  have hR20 := (SegmentRank.checkSegsFrom_sound (j := 181) (curRank := 214492) (batch := batchData19) (finalRank := 225464) (by decide) hR19 segB19.down).1
  have hR21 := (SegmentRank.checkSegsFrom_sound (j := 191) (curRank := 225464) (batch := batchData20) (finalRank := 236466) (by decide) hR20 segB20.down).1
  have hR22 := (SegmentRank.checkSegsFrom_sound (j := 201) (curRank := 236466) (batch := batchData21) (finalRank := 247365) (by decide) hR21 segB21.down).1
  have ⟨hR23, hT22⟩ := SegmentRank.checkSegsFrom_sound (j := 211) (curRank := 247365) (batch := batchData22) (finalRank := 258142) (by decide) hR22 segB22.down
  have hR24 := (SegmentRank.checkSegsFrom_sound (j := 221) (curRank := 258142) (batch := batchData23) (finalRank := 268984) (by decide) hR23 segB23.down).1
  have hR25 := (SegmentRank.checkSegsFrom_sound (j := 231) (curRank := 268984) (batch := batchData24) (finalRank := 279821) (by decide) hR24 segB24.down).1
  have hR26 := (SegmentRank.checkSegsFrom_sound (j := 241) (curRank := 279821) (batch := batchData25) (finalRank := 290594) (by decide) hR25 segB25.down).1
  have hR27 := (SegmentRank.checkSegsFrom_sound (j := 251) (curRank := 290594) (batch := batchData26) (finalRank := 301298) (by decide) hR26 segB26.down).1
  have hR28 := (SegmentRank.checkSegsFrom_sound (j := 261) (curRank := 301298) (batch := batchData27) (finalRank := 312001) (by decide) hR27 segB27.down).1
  have hR29 := (SegmentRank.checkSegsFrom_sound (j := 271) (curRank := 312001) (batch := batchData28) (finalRank := 322699) (by decide) hR28 segB28.down).1
  have hR30 := (SegmentRank.checkSegsFrom_sound (j := 281) (curRank := 322699) (batch := batchData29) (finalRank := 333368) (by decide) hR29 segB29.down).1
  have hR31 := (SegmentRank.checkSegsFrom_sound (j := 291) (curRank := 333368) (batch := batchData30) (finalRank := 344032) (by decide) hR30 segB30.down).1
  have ⟨hR32, hT31⟩ := SegmentRank.checkSegsFrom_sound (j := 301) (curRank := 344032) (batch := batchData31) (finalRank := 354678) (by decide) hR31 segB31.down
  have hR33 := (SegmentRank.checkSegsFrom_sound (j := 311) (curRank := 354678) (batch := batchData32) (finalRank := 365268) (by decide) hR32 segB32.down).1
  have hR34 := (SegmentRank.checkSegsFrom_sound (j := 321) (curRank := 365268) (batch := batchData33) (finalRank := 375840) (by decide) hR33 segB33.down).1
  have hR35 := (SegmentRank.checkSegsFrom_sound (j := 331) (curRank := 375840) (batch := batchData34) (finalRank := 386360) (by decide) hR34 segB34.down).1
  have hR36 := (SegmentRank.checkSegsFrom_sound (j := 341) (curRank := 386360) (batch := batchData35) (finalRank := 396868) (by decide) hR35 segB35.down).1
  have hR37 := (SegmentRank.checkSegsFrom_sound (j := 351) (curRank := 396868) (batch := batchData36) (finalRank := 407392) (by decide) hR36 segB36.down).1
  have hR38 := (SegmentRank.checkSegsFrom_sound (j := 361) (curRank := 407392) (batch := batchData37) (finalRank := 417873) (by decide) hR37 segB37.down).1
  have hR39 := (SegmentRank.checkSegsFrom_sound (j := 371) (curRank := 417873) (batch := batchData38) (finalRank := 428335) (by decide) hR38 segB38.down).1
  have ⟨hR40, hT39⟩ := SegmentRank.checkSegsFrom_sound (j := 381) (curRank := 428335) (batch := batchData39) (finalRank := 438800) (by decide) hR39 segB39.down
  have hR41 := (SegmentRank.checkSegsFrom_sound (j := 391) (curRank := 438800) (batch := batchData40) (finalRank := 449226) (by decide) hR40 segB40.down).1
  have hR42 := (SegmentRank.checkSegsFrom_sound (j := 401) (curRank := 449226) (batch := batchData41) (finalRank := 459679) (by decide) hR41 segB41.down).1
  have hR43 := (SegmentRank.checkSegsFrom_sound (j := 411) (curRank := 459679) (batch := batchData42) (finalRank := 470142) (by decide) hR42 segB42.down).1
  have hR44 := (SegmentRank.checkSegsFrom_sound (j := 421) (curRank := 470142) (batch := batchData43) (finalRank := 480585) (by decide) hR43 segB43.down).1
  have hR45 := (SegmentRank.checkSegsFrom_sound (j := 431) (curRank := 480585) (batch := batchData44) (finalRank := 490926) (by decide) hR44 segB44.down).1
  have hR46 := (SegmentRank.checkSegsFrom_sound (j := 441) (curRank := 490926) (batch := batchData45) (finalRank := 501294) (by decide) hR45 segB45.down).1
  have hR47 := (SegmentRank.checkSegsFrom_sound (j := 451) (curRank := 501294) (batch := batchData46) (finalRank := 511619) (by decide) hR46 segB46.down).1
  have hR48 := (SegmentRank.checkSegsFrom_sound (j := 461) (curRank := 511619) (batch := batchData47) (finalRank := 521964) (by decide) hR47 segB47.down).1
  have hR49 := (SegmentRank.checkSegsFrom_sound (j := 471) (curRank := 521964) (batch := batchData48) (finalRank := 532286) (by decide) hR48 segB48.down).1
  have hR50 := (SegmentRank.checkSegsFrom_sound (j := 481) (curRank := 532286) (batch := batchData49) (finalRank := 542558) (by decide) hR49 segB49.down).1
  have hR51 := (SegmentRank.checkSegsFrom_sound (j := 491) (curRank := 542558) (batch := batchData50) (finalRank := 552858) (by decide) hR50 segB50.down).1
  have hR52 := (SegmentRank.checkSegsFrom_sound (j := 501) (curRank := 552858) (batch := batchData51) (finalRank := 563125) (by decide) hR51 segB51.down).1
  have hR53 := (SegmentRank.checkSegsFrom_sound (j := 511) (curRank := 563125) (batch := batchData52) (finalRank := 573414) (by decide) hR52 segB52.down).1
  have hR54 := (SegmentRank.checkSegsFrom_sound (j := 521) (curRank := 573414) (batch := batchData53) (finalRank := 583706) (by decide) hR53 segB53.down).1
  have hR55 := (SegmentRank.checkSegsFrom_sound (j := 531) (curRank := 583706) (batch := batchData54) (finalRank := 593958) (by decide) hR54 segB54.down).1
  have ⟨hR56, hT55⟩ := SegmentRank.checkSegsFrom_sound (j := 541) (curRank := 593958) (batch := batchData55) (finalRank := 604155) (by decide) hR55 segB55.down
  have hR57 := (SegmentRank.checkSegsFrom_sound (j := 551) (curRank := 604155) (batch := batchData56) (finalRank := 614374) (by decide) hR56 segB56.down).1
  have hR58 := (SegmentRank.checkSegsFrom_sound (j := 561) (curRank := 614374) (batch := batchData57) (finalRank := 624624) (by decide) hR57 segB57.down).1
  have hR59 := (SegmentRank.checkSegsFrom_sound (j := 571) (curRank := 624624) (batch := batchData58) (finalRank := 634771) (by decide) hR58 segB58.down).1
  have ⟨hR60, hT59⟩ := SegmentRank.checkSegsFrom_sound (j := 581) (curRank := 634771) (batch := batchData59) (finalRank := 645020) (by decide) hR59 segB59.down
  have hR61 := (SegmentRank.checkSegsFrom_sound (j := 591) (curRank := 645020) (batch := batchData60) (finalRank := 655160) (by decide) hR60 segB60.down).1
  have hR62 := (SegmentRank.checkSegsFrom_sound (j := 601) (curRank := 655160) (batch := batchData61) (finalRank := 665236) (by decide) hR61 segB61.down).1
  have ⟨hR63, hT62⟩ := SegmentRank.checkSegsFrom_sound (j := 611) (curRank := 665236) (batch := batchData62) (finalRank := 670352) (by decide) hR62 segB62.down
  have _ := hR63
  intro pair hmem
  unfold allCollected at hmem
  simp only [List.mem_append, or_assoc] at hmem
  rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  · exact hT0 pair h0
  · exact hT1 pair h1
  · exact hT2 pair h2
  · exact hT3 pair h3
  · exact hT4 pair h4
  · exact hT5 pair h5
  · exact hT6 pair h6
  · exact hT7 pair h7
  · exact hT8 pair h8
  · exact hT9 pair h9
  · exact hT10 pair h10
  · exact hT13 pair h11
  · exact hT22 pair h12
  · exact hT31 pair h13
  · exact hT39 pair h14
  · exact hT55 pair h15
  · exact hT59 pair h16
  · exact hT62 pair h17

private theorem hTreePrime :
    ∀ pair ∈ primeTree.toList, OMA.S_oeis_a247975.prime pair.1 = pair.2 := by
  rw [hTreeEq]
  exact hAllTargets

private def witnessRows : List (Nat × Nat × Nat) := [
  (1,2,2), (8,3,19), (15479,5,169789), (30,7,113), (29,11,109),
  (68,13,337), (51,17,233), (2,19,3), (73,23,367), (15,29,47),
  (39,31,167), (13,37,41), (12,41,37), (36,43,151), (10,47,29),
  (25,53,97), (33,59,137), (8,61,19), (15,67,47), (38,71,163),
  (40,73,173), (108,79,593), (42,83,181), (1,89,2), (16,97,53),
  (39,101,167), (31,103,127), (57,107,269), (5,109,11), (4,113,7),
  (27,127,103), (2,131,3), (17,137,59), (51,139,233), (30,149,113),
  (14,151,43), (36,157,151), (20,163,71), (11,167,31), (21,173,73),
  (32,179,131), (23,181,83), (39,191,167), (689,193,5171), (29,197,109),
  (4,199,7), (27,211,103), (1873,223,16091), (184,227,1097), (7248,229,73379),
  (7,233,17), (153,239,883), (132,241,743), (76,251,383), (75,257,379),
  (18,263,61), (28,269,107), (99,271,523), (2,277,3), (86,281,443),
  (13,283,41), (111,293,607), (202,307,1231), (66,311,317), (1212,313,9829),
  (64,317,311), (103,331,563), (6,337,13), (916,347,7159), (460,349,3257),
  (35,353,149), (149,359,859), (9,367,23), (291,373,1901), (55,379,257),
  (54,383,251), (188,389,1123), (143,397,823), (34,401,139), (90,409,463),
  (4,419,7), (15,421,47), (110,431,601), (1430,433,11933), (45,439,197),
  (60,443,281), (351227,449,5042171), (565,457,4099), (356,461,2393), (80,463,409),
  (94,467,491), (401,479,2749), (133,487,751), (43,491,191), (726,499,5501),
  (161,503,947), (129,509,727), (303,521,1999), (58,523,271), (9,541,23),
  (29,547,109), (4604,557,44249), (67,563,331), (185,569,1103), (17,571,59),
  (207,577,1279), (518,587,3709), (22,593,79), (21,599,73), (83,601,431),
  (62,607,293), (2634,613,23671), (57,617,269), (16,619,53), (30,631,113),
  (270,641,1733), (32,643,131), (14527,647,158071), (846,653,6551), (226,659,1429),
  (9,661,23), (638568,673,9579919), (79,677,401), (46,683,199), (45,691,197),
  (103,701,563), (198,709,1213), (3450,719,32159), (97,727,509), (91,733,467),
  (1874,739,16097), (53,743,241), (93,751,487), (36,757,151), (1814,761,15551),
  (9,769,23), (16833,773,185959), (64,787,311), (810,797,6221), (30,809,113),
  (269,811,1723), (147,821,853), (78,823,397), (130,827,733), (208,829,1283),
  (243,839,1543), (55,853,257), (22,857,79), (72,859,359), (140,863,809),
  (17019,877,188281), (213,881,1303), (52,883,239), (600,887,4409), (5910,907,58379),
  (269,911,1723), (108,919,593), (1292,929,10597), (4331,937,41389), (321,941,2131),
  (96,947,503), (1183,953,9551), (10,967,29), (2798,971,25367), (53,977,241),
  (60,983,281), (30,991,113), (82,997,421), (1584,1009,13337), (32,1013,131),
  (694,1019,5227), (1678,1021,14303), (29,1031,109), (467,1033,3319), (4330,1039,41387),
  (938,1049,7369), (1588,1051,13397), (21528,1061,243769), (266,1063,1699), (593,1069,4339),
  (924,1087,7229), (108,1091,593), (22,1093,79), (49,1097,227), (41,1103,179),
  (1219,1109,9883), (6118,1117,60689), (77,1123,389), (269,1129,1723), (276,1151,1783),
  (1299,1153,10651), (394,1163,2707), (492,1171,3527), (440,1181,3079), (1463,1187,12241),
  (54,1193,251), (605,1201,4451), (127,1213,709), (22,1217,79), (305,1223,2011),
  (25,1229,97), (63,1231,307), (503,1237,3593), (661,1249,4943), (357,1259,2399),
  (239,1277,1499), (106,1279,577), (145,1283,829), (740,1289,5639), (424,1291,2939),
  (3514,1297,32779), (6,1301,13), (152,1303,881), (796,1307,6101), (2402,1319,21397),
  (45961,1321,558529), (2848,1327,25889), (2912,1361,26513), (1471,1367,12301), (2089,1373,18229),
  (1944,1381,16843), (503,1399,3593), (355,1409,2389), (2181,1423,19231), (145,1427,829),
  (120,1429,659), (3983,1433,37591), (145,1439,829), (1429,1447,11927), (9195,1451,95393),
  (323,1453,2141), (77169,1459,981439), (692,1471,5197), (728,1481,5507), (7431,1483,75403),
  (297,1487,1951), (733,1489,5557), (60,1493,281), (206,1499,1277), (161,1511,947),
  (1524,1523,12781), (148815,1531,1998277), (146,1543,839), (166,1549,983), (1632,1553,13799),
  (36548,1559,434831), (43,1567,191), (402,1571,2753), (536,1579,3863), (42288,1583,509947),
  (8007,1597,81899), (134,1601,757), (109,1607,599), (15327,1609,167863), (29059,1613,338269),
  (714,1619,5413), (705,1621,5323), (304,1627,2003), (41679,1637,501821), (4721,1657,45541),
  (149,1663,859), (100,1667,541), (54,1669,251), (421,1693,2909), (312,1697,2069),
  (179,1699,1063), (962,1709,7577), (342,1721,2297), (141,1723,811), (116,1733,641),
  (1323,1741,10883), (18,1747,61), (104,1753,569), (471,1759,3343), (426,1777,2957),
  (190,1783,1151), (693,1787,5209), (12,1789,37), (475,1801,3371), (522,1811,3739),
  (276,1823,1783), (1136,1831,9161), (759,1847,5783), (366,1861,2473), (32,1867,131),
  (28,1871,107), (90,1873,463), (82,1877,421), (729,1879,5519), (27,1889,103),
  (74,1901,373), (5694,1907,56113), (528,1913,3797), (1111,1931,8933), (742,1933,5647),
  (645,1949,4793), (16,1951,53), (103,1973,563), (13607,1979,147209), (73,1987,367),
  (10389,1993,109279), (1475,1997,12347), (98,1999,521), (258,2003,1627), (200,2011,1223),
  (4264,2017,40709), (58,2027,271), (2166,2029,19073), (61,2039,283), (700,2053,5279),
  (5291,2063,51691), (265,2069,1697), (26892,2081,311183), (816,2083,6271), (1919,2087,16573),
  (1537,2089,12911), (108,2099,593), (995,2111,7877), (5835,2113,57593), (1113,2129,8951),
  (160,2131,941), (664,2137,4967), (231,2141,1453), (3326,2143,30851), (1165,2153,9419),
  (1091,2161,8747), (3643,2179,34057), (61,2203,283), (524,2207,3767), (571,2213,4153),
  (4327,2221,41351), (398,2237,2729), (572,2239,4157), (412,2243,2837), (1187,2251,9619),
  (111898,2267,1467773), (2668,2269,23993), (359,2273,2417), (2551,2281,22853), (22638,2287,257497),
  (30440,2293,355783), (268,2297,1721), (1107,2309,8887), (101,2311,547), (1721,2333,14713),
  (744,2339,5653), (15,2341,47), (1589,2347,13399), (756,2351,5743), (3188,2357,29339),
  (470,2371,3331), (1450,2377,12109), (792,2381,6073), (715,2383,5417), (223,2389,1409),
  (89,2393,461), (188,2399,1123), (4155,2411,39499), (42,2417,181), (106,2423,577),
  (120,2437,659), (24,2441,89), (47,2447,211), (622,2459,4597), (60,2467,281),
  (284,2473,1861), (1851,2477,15887), (74,2503,373), (2716,2521,24473), (11095,2531,117577),
  (999,2539,7907), (9773,2543,102059), (13,2549,41), (411,2551,2833), (971,2557,7649),
  (117,2579,643), (188,2591,1123), (32,2593,131), (118767,2609,1565737), (62,2617,293),
  (1492,2621,12497), (8268,2633,84869), (2174,2647,19163), (626,2657,4639), (10257,2659,107791),
  (455,2663,3217), (703,2671,5303), (2173,2677,19157), (869,2683,6737), (1075,2687,8629),
  (13006,2689,139969), (417,2693,2879), (24617,2699,282143), (192,2707,1163), (8610,2711,88873),
  (10141,2713,106373), (1677,2719,14293), (332,2729,2237), (2059,2731,17959), (133,2741,751),
  (9,2749,23), (248,2753,1571), (55,2767,257), (62,2777,293), (520,2789,3727),
  (8644,2791,89237), (2858,2797,25981), (57677,2801,715073), (436,2803,3041), (984,2819,7757),
  (374,2833,2551), (334,2837,2243), (1725,2843,14737), (434276,2851,6334333), (538,2857,3881),
  (434,2861,3023), (392,2879,2693), (2727,2887,24611), (266,2897,1699), (545,2903,3929),
  (93,2909,487), (428,2917,2969), (955,2927,7537), (210,2939,1291), (2705,2953,24371),
  (275,2957,1777), (223,2963,1409), (422,2969,2917), (493,2971,3529), (300,2999,1987),
  (459,3001,3253), (530,3011,3821), (1641,3019,13883), (416,3023,2861), (670295,3037,10091629),
  (253,3041,1607), (192,3049,1163), (16732,3061,184837), (7146,3067,72211), (194,3079,1181),
  (33361,3083,393557), (3043,3089,27883), (2594,3109,23269), (481,3119,3433), (157333,3121,2122151),
  (692,3137,5197), (110,3163,601), (12090,3167,129169), (85416,3169,1095733), (65032,3181,814747),
  (1615,3187,13679), (110,3191,601), (4172,3203,39679), (1612,3209,13633), (386,3217,2663),
  (1901,3221,16411), (681,3229,5099), (44912,3251,544487), (431,3253,3001), (70,3257,349),
  (404,3259,2777), (4423,3271,42307), (394,3299,2707), (914,3301,7129), (49,3307,227),
  (463,3313,3299), (38,3319,163), (1414,3323,11801), (61,3329,283), (15,3331,47),
  (274,3343,1759), (6397,3347,63793), (4668,3359,44927), (9967,3361,104381), (279,3371,1801),
  (4854,3373,47051), (6853,3389,68963), (6220,3391,61861), (3398,3407,31573), (2641,3413,23747),
  (444,3433,3119), (59,3449,277), (778,3457,5923), (2061,3461,17977), (25701,3463,296129),
  (26644,3467,307969), (6,3469,13), (258,3491,1627), (11561,3499,122957), (14559,3511,158507),
  (582,3517,4243), (193,3527,1171), (429,3529,2971), (21191,3533,239611), (6794,3539,68261),
  (514,3541,3677), (8,3547,19), (64,3557,311), (127,3559,709), (11789,3571,125651),
  (155624,3581,2097383), (124,3583,683), (203,3593,1237), (3146,3607,28901), (985,3613,7759),
  (567,3617,4127), (2822,3623,25621), (649,3631,4817), (636,3637,4721), (3020,3643,27691),
  (27,3659,103), (11130,3671,117959), (97,3673,509), (496,3677,3541), (770,3691,5857),
  (374,3697,2551), (2461,3701,21961), (107,3709,587), (683,3719,5107), (405,3727,2789),
  (3809,3733,35851), (280,3739,1811), (543,3761,3919), (329,3767,2207), (2549,3769,22811),
  (13167,3779,141793), (2643,3793,23761), (293,3797,1913), (888,3803,6907), (200,3821,1223),
  (17279,3823,191459), (4573,3833,43961), (60,3847,281), (196,3851,1193), (2170,3853,19121),
  (249,3863,1579), (193,3877,1171), (415,3881,2857), (206,3889,1277), (4798,3907,46439),
  (4,3911,7), (428,3917,2969), (523,3919,3761), (858,3923,6659), (420,3929,2903),
  (199,3931,1217), (858,3943,6659), (7725,3947,78779), (1136,3967,9161), (8412,3989,86501),
  (1203,4001,9749), (89,4003,461), (6148,4007,61027), (19520,4013,218941), (239,4019,1499),
  (4509,4021,43177), (2133,4027,18679), (460,4049,3257), (5526,4051,54323), (597,4057,4373),
  (89,4073,461), (1107,4079,8887), (686,4091,5147), (4025,4093,38119), (88,4099,457),
  (228,4111,1439), (506,4127,3617), (2682,4129,24103), (2241,4133,19801), (11840,4139,126227),
  (330,4153,2213), (333,4157,2239), (272,4159,1747), (13212,4177,142327), (179,4201,1063),
  (434,4211,3023), (2040,4217,17783), (1547,4219,12983), (21367,4229,241771), (6510,4231,65147),
  (2229,4241,19697), (491,4243,3517), (29011,4253,337681), (1466,4259,12263), (769,4261,5851),
  (999,4271,7907), (6407,4273,63901), (317,4283,2099), (1152,4289,9311), (594164,4297,8867293),
  (5990,4327,59233), (9,4337,23), (180,4339,1069), (1552,4349,13033), (2175,4357,19181),
  (35673,4363,423667), (560,4373,4057), (1332,4391,10973), (669915,4397,10085311), (154,4409,887),
  (816,4421,6271), (603,4423,4441), (98,4441,521), (12613,4447,135409), (197,4451,1201),
  (248932,4457,3481241), (2619,4463,23557), (2,4481,3), (136,4483,769), (2728,4493,24623),
  (1647,4507,13931), (7373,4513,74761), (852,4517,6581), (47,4519,211), (4315,4523,41221),
  (541,4547,3911), (536,4549,3863), (1144,4561,9227), (1546,4567,12979), (893,4583,6959),
  (2048,4591,17863), (364,4597,2459), (779,4603,5927), (82,4621,421), (3660,4637,34261),
  (384,4639,2657), (998,4643,7901), (6933,4649,69959), (9021,4651,93407), (1268,4657,10333),
  (1282,4663,10477), (18,4673,61), (2393,4679,21317), (1680,4691,14323), (734,4703,5563),
  (509,4721,3637), (768,4723,5849), (1116,4729,8971), (11,4733,31), (4633,4751,44563),
  (12000,4759,128189), (1075,4783,8629), (8119,4787,83137), (2246,4789,19853), (296,4793,1949),
  (1788,4799,15307), (146,4801,839), (3233,4813,29851), (508,4817,3631), (4736,4831,45697),
  (8815,4861,91151), (5709,4871,56269), (1029,4877,8209), (236,4889,1487), (10558,4903,111269),
  (7634,4909,77687), (8768,4919,90583), (1104,4931,8861), (7386,4933,74891), (13649,4937,147671),
  (204,4943,1249), (2003,4951,17417), (523,4957,3761), (322,4967,2137), (1265,4969,10313),
  (4051,4973,38377), (286,4987,1871), (11334,4993,120397), (11213,4999,118967), (1140,5003,9199),
  (2462,5009,21977), (26,5011,101), (1908,5021,16453), (947,5023,7481), (16670,5039,184073),
  (34021,5051,402263), (17328,5059,192013), (1076,5077,8641), (1227,5081,9949), (2522,5087,22567),
  (329,5099,2207), (3208,5101,29567), (47,5107,211), (152894,5113,2057441), (1588,5119,13397),
  (563,5147,4091), (323,5153,2141), (1417,5167,11821), (44,5171,193), (15248,5179,166919),
  (2490,5189,22229), (233,5197,1471), (277,5209,1787), (171,5227,1019), (291,5231,1901),
  (274,5233,1759), (50401,5237,617119), (28931,5261,336689), (1879,5273,16141), (310,5279,2053),
  (252,5281,1601), (10231,5297,107449), (163,5303,967), (897,5309,6977), (257,5323,1621),
  (499,5333,3559), (911,5347,7109), (814,5351,6263), (277,5381,1787), (779,5387,5927),
  (566,5393,4111), (805,5399,6197), (98801,5407,1282649), (256,5413,1619), (354,5417,2383),
  (1254,5419,10223), (2008,5431,17467), (9396,5437,97771), (6,5441,13), (373,5443,2549),
  (4,5449,7), (8712,5471,89983), (959,5477,7559), (26158,5479,301933), (1784,5483,15277),
  (95,5501,499), (798,5503,6121), (234,5507,1481), (289,5519,1879), (55,5521,257),
  (231,5527,1453), (2297,5531,20341), (237,5557,1489), (132,5563,743), (502,5569,3583),
  (4114,5573,39089), (1577,5581,13267), (392,5591,2693), (4911,5623,47639), (209,5639,1289),
  (3064,5641,28087), (295,5647,1933), (882,5651,6857), (146,5653,839), (945,5657,7459),
  (8,5659,19), (2098,5669,18307), (1830,5683,15679), (17261,5689,191173), (95,5693,499),
  (1854,5701,15907), (1322,5711,10867), (2872,5717,26119), (1312,5737,10771), (3839,5741,36151),
  (349,5743,2351), (3120,5749,28649), (996,5779,7879), (283,5783,1847), (961,5791,7573),
  (68,5801,337), (1783,5807,15271), (3310,5813,30689), (1038,5821,8273), (400,5827,2741),
  (843,5839,6521), (18291,5843,203857), (637,5849,4723), (585,5851,4261), (515,5857,3691),
  (14,5861,43), (8638,5867,89189), (1557,5869,13093), (71,5879,353), (19018,5881,212593),
  (1434,5897,11959), (2825,5903,25643), (483,5923,3457), (623,5927,4603), (4238,5939,40427),
  (496,5953,3541), (4308,5981,41177), (11,5987,31), (1290,6007,10567), (2300,6011,20357),
  (5680,6029,55949), (903,6037,7019), (27197,6043,315011), (14629,6047,159403), (97828,6053,1268929),
  (8171,6067,83737), (353,6073,2381), (3081,6079,28289), (1520,6089,12739), (2975,6091,27127),
  (214,6101,1307), (7320,6113,74197), (727,6121,5503), (714,6131,5413), (714,6133,5413)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def hAllRows : PLift (PrimeMap.rowsOK primeTree 1 witnessRows = true) := ⟨by decide +kernel⟩

private theorem hRowsLen : witnessRows.length = 800 := by decide +kernel

theorem h1_proved : OMA.R_oeis_a247975_R1.H1 := by
  intro n hn1 hn800
  exact PrimeMap.rowsOK_sound hTreePrime hAllRows.down n hn1 (by rw [hRowsLen]; omega)

end Certificate

end A247975H1

theorem OMA.solution : OMA.R_oeis_a247975_R1.H1 :=
  A247975H1.Certificate.h1_proved
