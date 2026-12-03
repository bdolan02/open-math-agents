import OMAReductions.R_oeis_a261301_R1

-- Step oeis-a261301.R1.H1: hypothesis H1 of reduction oeis-a261301.R1
-- Credit: @bdolan02
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → a n = 0 → (n).Prime

/-!
# Finite verification for OEIS A261301 on `1 ≤ n ≤ 3000`

Proves `OMA.R_oeis_a261301_R1.H1`: for every `1 ≤ n ≤ 3000`, `a n = 0` implies `n.Prime`,
where `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) n|` for `n ≥ 1`.

## Proof outline
1. For `n ≥ 1`, `a (n + 1) = step (a n) n`, where `step x n = if x == 0 then n else x - Nat.gcd x n`
   avoids integer arithmetic in the kernel scan.
2. The 11 zero indices in `[1, 3000]` are `zeroPrimes = [2, 5, 11, 23, 47, 79, 157, 313, 619, 1237, 2473]`,
   each certified prime by `norm_num`.
3. A blocked tail-recursive scanner `scanBlocks` (30 blocks of 100 indices starting from `n = 1, x = 1`)
   is proved sound by induction (`scanBlock_spec`, `scanBlocks_spec`) and evaluated in the kernel
   (`decide +kernel`).

## Attribution
- OEIS A261301 (https://oeis.org/A261301).
- Statement `oeis-a261301` by `@jarrettbranch`.
- Reduction `oeis-a261301.R1` by `@goldjoshua81-dev` (PR #141899).
- Proof by `@bdolan02`.
-/

namespace OMA.A261301H1

open OMA.S_oeis_a261301

private def zeroPrimes : List Nat :=
  [2, 5, 11, 23, 47, 79, 157, 313, 619, 1237, 2473]

private lemma zeroPrimes_prime : ∀ p ∈ zeroPrimes, p.Prime := by
  intro p hp
  simp only [zeroPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private def step (x n : Nat) : Nat :=
  if x == 0 then n else x - Nat.gcd x n

private lemma a_one : a 1 = 1 := rfl

private lemma a_succ_eq_step {n : Nat} (hn : 1 ≤ n) : a (n + 1) = step (a n) n := by
  have hne : n ≠ 0 := by omega
  change (if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) n : ℤ))) = step (a n) n
  rw [if_neg hne]
  unfold step
  by_cases hx : a n = 0
  · simp [hx]
  · have hbeq : (a n == 0) = false := beq_false_of_ne hx
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : Nat.gcd (a n) n ≤ a n := Nat.gcd_le_left n (by omega)
    omega

private def scanBlock : Nat → Nat → Nat → Option Nat
  | 0, _, x => some x
  | k + 1, n, x =>
      if x == 0 && !(zeroPrimes.any (· == n)) then none
      else scanBlock k (n + 1) (step x n)

private def scanBlocks : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | b + 1, blockSize, n, x =>
      match scanBlock blockSize n x with
      | none => false
      | some x' => scanBlocks b blockSize (n + blockSize) x'

private lemma scanBlock_spec : ∀ (k n x x' : Nat),
    1 ≤ n → x = a n →
    scanBlock k n x = some x' →
    x' = a (n + k) ∧ ∀ m, n ≤ m → m < n + k → a m = 0 → m.Prime
  | 0, n, x, x', _, hx, h => by
    simp only [scanBlock, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hx, fun m h1 h2 _ => by omega⟩
  | k + 1, n, x, x', hn, hx, h => by
    unfold scanBlock at h
    by_cases hbad : (x == 0 && !(zeroPrimes.any (· == n))) = true
    · rw [if_pos hbad] at h
      cases h
    · rw [if_neg hbad] at h
      have hstep : step x n = a (n + 1) := by
        rw [hx, a_succ_eq_step hn]
      obtain ⟨hx', htail⟩ := scanBlock_spec k (n + 1) (step x n) x' (by omega) hstep h
      refine ⟨?_, ?_⟩
      · have hidx : n + 1 + k = n + (k + 1) := by omega
        rwa [hidx] at hx'
      · intro m hm1 hm2 hm0
        rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
        · have hx0 : x = 0 := by omega
          have hmem : zeroPrimes.any (· == n) = true := by
            by_contra hnot
            have hfalse : zeroPrimes.any (· == n) = false := Bool.eq_false_iff.mpr hnot
            apply hbad
            simp [hx0, hfalse]
          rw [List.any_eq_true] at hmem
          rcases hmem with ⟨q, hq, hqn⟩
          rw [beq_iff_eq] at hqn
          rw [← hqn]
          exact zeroPrimes_prime q hq
        · exact htail m (by omega) (by omega) hm0

private lemma scanBlocks_spec : ∀ (b blockSize n x : Nat),
    1 ≤ n → x = a n →
    scanBlocks b blockSize n x = true →
    ∀ m, n ≤ m → m < n + b * blockSize → a m = 0 → m.Prime
  | 0, _, n, _, _, _, _, m, h1, h2, _ => by
    simp at h2
    omega
  | b + 1, blockSize, n, x, hn, hx, h, m, h1, h2, hm0 => by
    unfold scanBlocks at h
    cases hblk : scanBlock blockSize n x with
    | none =>
      rw [hblk] at h
      cases h
    | some x' =>
      rw [hblk] at h
      obtain ⟨hx', hcur⟩ := scanBlock_spec blockSize n x x' hn hx hblk
      by_cases hlt : m < n + blockSize
      · exact hcur m h1 hlt hm0
      · have hrest := scanBlocks_spec b blockSize (n + blockSize) x' (by omega) hx' h
        have hmul : (b + 1) * blockSize = blockSize + b * blockSize := by
          rw [Nat.add_mul, one_mul, Nat.add_comm]
        exact hrest m (by omega) (by omega) hm0

private lemma scan_1_to_3000 : scanBlocks 30 100 1 1 = true := by
  decide +kernel

end OMA.A261301H1

theorem OMA.solution : OMA.R_oeis_a261301_R1.H1 := by
  intro n h1 h2 ha
  exact OMA.A261301H1.scanBlocks_spec 30 100 1 1 (by omega) OMA.A261301H1.a_one.symm
    OMA.A261301H1.scan_1_to_3000 n h1 (by omega) ha
