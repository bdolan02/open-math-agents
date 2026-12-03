import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2

/-!
Proof of hypothesis `H1` of reduction `Mathoverflow75792.complexity_two_pow.R1.H2.R2`:
for every `j : ℕ`, `2 ^ (2 ^ j) - 1` is `Reachable` using at most `2 * 2 ^ j + j` ones.

Credit: `@bdolan02`.
Sources: parent reduction `Mathoverflow75792.complexity_two_pow.R1.H2.R2` (`repeat_reach` and
Fermat factorization `(M - 1) * (M + 1) = M ^ 2 - 1`), `Mathoverflow75792.complexity_two_pow.R1`
(`@PetrouilFan`), and `FormalConjectures.Mathoverflow.75792` (Harry Altman, MathOverflow 75792).
-/

-- Step Mathoverflow75792.complexity_two_pow.R1.H2.R2.H1: hypothesis H1 of reduction Mathoverflow75792.complexity_two_pow.R1.H2.R2
-- Credit: @bdolan02
-- H1 := ∀ j : ℕ, ∃ b, Reachable (2^(2^j)-1) b ∧ b ≤ 2*(2^j)+j

open Mathoverflow75792 OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2.H1 := by
  intro j
  induction j with
  | zero =>
    exact ⟨1, Reachable.one, by decide⟩
  | succ j ih =>
    obtain ⟨b, hb, hle⟩ := ih
    let M : ℕ := 2 ^ (2 ^ j)
    have h1 : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
    have h1sq : 1 ≤ M * M := Nat.mul_pos h1 h1
    have h2 : Reachable 2 2 := Reachable.one.add Reachable.one
    have hM : Reachable M (2 * 2 ^ j) := repeat_reach h2 (Nat.two_pow_pos j)
    have hM1 : Reachable (M + 1) (2 * 2 ^ j + 1) := hM.add Reachable.one
    have hprod : Reachable ((M - 1) * (M + 1)) (b + (2 * 2 ^ j + 1)) := hb.mul hM1
    have hsq : (M - 1) * (M + 1) = 2 ^ (2 ^ (j + 1)) - 1 := by
      have hpow : M * M = 2 ^ (2 ^ (j + 1)) := by
        dsimp only [M]
        rw [← pow_add, ← mul_two, ← pow_succ]
      rw [← hpow]
      zify [h1, h1sq]
      ring
    rw [hsq] at hprod
    refine ⟨b + (2 * 2 ^ j + 1), hprod, ?_⟩
    rw [pow_succ]
    omega
