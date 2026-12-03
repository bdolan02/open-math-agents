import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1

-- Step FeitThompsonPrimeConjecture.feit_thompson_primes.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction FeitThompsonPrimeConjecture.feit_thompson_primes.R1.H3.R1.H2.R1
-- Credit: @bdolan02 (solver)
-- Reduction credit: @Oceanswave (PR #142752, FeitThompsonPrimeConjecture.feit_thompson_primes.R1.H3.R1.H2.R1)
-- Ancestor reduction credit: @jagong-cmu (R1, R1.H3.R1)
-- Root statement: FormalConjectures.Wikipedia.FeitThompsonPrimeConjecture.feit_thompson_primes
-- Pinned Mathlib lemmas: `geom_sum_mul_of_one_le` (`Mathlib.Algebra.Ring.GeomSum`),
--   `Nat.Prime.two_le`, `Nat.Prime.odd_of_ne_two`, `Nat.odd_iff`, `Nat.mul_div_cancel`
-- H1 := (∀ (p q : ℕ), 3 ≤ p → p.Prime → q.Prime → p < q → q % p ≠ 1 →
--     ¬ (p % 4 = 3 ∧ q % 4 = 1) →
--     (∀ r : ℕ, r.Prime → r ∣ ∑ i ∈ Finset.range p, q ^ i → q ∣ r - 1) →
--     ¬ (∑ i ∈ Finset.range p, q ^ i) ∣ (∑ j ∈ Finset.range q, p ^ j)) →
--   (∀ (p q : ℕ), p.Prime → q.Prime → p < q → q % p ≠ 1 → ¬ (p % 4 = 3 ∧ q % 4 = 1) →
--     (∀ r : ℕ, r.Prime → r ∣ (q ^ p - 1) / (q - 1) → q ∣ r - 1) →
--     ¬ (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1))

/-!
# Division-Free to Natural-Quotient Bridge for Feit–Thompson Primes (`R1.H3.R1.H2.R1.H1`)

Proves `OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1.H1`: assuming the
division-free odd-prime geometric-sum formulation for all primes `3 ≤ p < q` with `q % p ≠ 1`,
`¬ (p % 4 = 3 ∧ q % 4 = 1)`, and `∀ r, r.Prime → r ∣ ∑ i ∈ Finset.range p, q ^ i → q ∣ r - 1`,
the original natural-quotient formulation holds for all primes `p < q` under the corresponding
hypotheses.

## Scope
This establishes only the reduction bridge `H1`. The open Feit–Thompson conjecture subgoal `H2`
remains unproved.

## Proof outline
1. **Exclude `p = 2` (`three_le_of_prime_lt_mod_ne_one`):** Given primes `p < q` with `q % p ≠ 1`,
   `p = 2` forces `q > 2` to be an odd prime (`Nat.Prime.odd_of_ne_two`), whence `q % 2 = 1`,
   contradicting `q % p ≠ 1`. Combined with `2 ≤ p`, this yields `3 ≤ p`.
2. **Exact natural quotient (`div_eq_geom_sum`):** For any natural `a ≥ 2` and `b : ℕ`, the
   divisor `a - 1` is strictly positive (`0 < a - 1`), so `geom_sum_mul_of_one_le` and
   `Nat.mul_div_cancel` give `(a ^ b - 1) / (a - 1) = ∑ i ∈ Finset.range b, a ^ i`.
3. **Transfer hypotheses and conclusion:** Rewrite `(q ^ p - 1) / (q - 1)` and
   `(p ^ q - 1) / (p - 1)` in both the prime-divisor closure premise and the nondivisibility goal.
-/

namespace FeitThompsonDivFreeBridge

/-- For any natural `a ≥ 2` and `b : ℕ`, the truncated natural quotient `(a ^ b - 1) / (a - 1)`
equals the exact finite geometric sum `∑ i ∈ Finset.range b, a ^ i`. The strict lower bound
`2 ≤ a` ensures `0 < a - 1` before dividing (necessary since `a = 1` gives `0 / 0 = 0`). -/
private lemma div_eq_geom_sum {a b : ℕ} (ha : 2 ≤ a) :
    (a ^ b - 1) / (a - 1) = ∑ i ∈ Finset.range b, a ^ i := by
  have hpos : 0 < a - 1 := by omega
  have hmul : (∑ i ∈ Finset.range b, a ^ i) * (a - 1) = a ^ b - 1 :=
    geom_sum_mul_of_one_le (by omega) b
  rw [← hmul, Nat.mul_div_cancel _ hpos]

/-- Any pair of primes `p < q` with `q % p ≠ 1` satisfies `3 ≤ p`, since `p = 2` makes `q > 2`
an odd prime with `q % 2 = 1`. -/
private lemma three_le_of_prime_lt_mod_ne_one {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hmod : q % p ≠ 1) : 3 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  by_contra hlt3
  have hp_eq : p = 2 := by omega
  subst hp_eq
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  exact hmod (Nat.odd_iff.mp hq_odd)

end FeitThompsonDivFreeBridge

theorem OMA.solution :
    OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1.H1 := by
  intro hsum p q hp hq hlt hmod hmod4 hclose
  have hp3 : 3 ≤ p := FeitThompsonDivFreeBridge.three_le_of_prime_lt_mod_ne_one hp hq hlt hmod
  have hq_div : (q ^ p - 1) / (q - 1) = ∑ i ∈ Finset.range p, q ^ i :=
    FeitThompsonDivFreeBridge.div_eq_geom_sum hq.two_le
  have hp_div : (p ^ q - 1) / (p - 1) = ∑ j ∈ Finset.range q, p ^ j :=
    FeitThompsonDivFreeBridge.div_eq_geom_sum hp.two_le
  rw [hq_div, hp_div]
  refine hsum p q hp3 hp hq hlt hmod hmod4 ?_
  intro r hr hrdvd
  rw [← hq_div] at hrdvd
  exact hclose r hr hrdvd
