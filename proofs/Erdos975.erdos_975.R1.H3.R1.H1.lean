import OMAReductions.R_Erdos975_erdos_975_R1_H3_R1

-- Step Erdos975.erdos_975.R1.H3.R1.H1: hypothesis H1 of reduction Erdos975.erdos_975.R1.H3.R1
-- Credit: @bdolan02
-- H1 := cleared-denominator Cauchy criterion implies existence of limit for normalized divisor-pair sums

/-!
# Conditional Cauchy-to-convergence implication for Erdős Problem 975 (`R1.H3.R1.H1`)

Proves `OMA.R_Erdos975_erdos_975_R1_H3_R1.H1`: if the cleared-denominator Cauchy estimate holds
for the normalized divisor-antidiagonal counts of an irreducible integer polynomial `f` of degree
`> 2` that is eventually `≥ 1`, then the normalized sequence converges to some `b : ℝ`.

## Proof outline
1. For `j ≥ 2`, the denominator `D(j) = (j : ℝ) * Real.log j` is strictly positive.
2. For positive denominators `c, d` and positive `m`, `m * |a * d - b * c| ≤ c * d` implies
   `|a / c - b / d| ≤ 1 / m`.
3. Converting `∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n` via `Filter.eventually_atTop`, choosing
   `m = n + 1 ≥ 1` with `1 / m < ε`, handling both index orders via `dist_comm`, and applying
   `Metric.cauchySeq_iff` and `cauchySeq_tendsto_of_complete` yields the limit `b : ℝ`.

## Attribution
- Erdős Problem 975 (https://www.erdosproblems.com/975).
- Parent reduction `Erdos975.erdos_975.R1.H3.R1` by `@Oceanswave`.
- Proof by `@bdolan02`.
-/

namespace OMA.Erdos975R1H3R1H1

open Filter Real
open scoped Topology

private lemma denom_pos (j : ℕ) (hj : 2 ≤ j) : 0 < (j : ℝ) * Real.log j := by
  have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (show 1 < j by omega)
  have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
  exact mul_pos hj0 (Real.log_pos hj1)

private lemma abs_div_sub_div_le {a b c d m : ℝ} (hc : 0 < c) (hd : 0 < d) (hm : 0 < m)
    (h : m * |a * d - b * c| ≤ c * d) :
    |a / c - b / d| ≤ 1 / m := by
  have hcd : 0 < c * d := mul_pos hc hd
  rw [div_sub_div a b (ne_of_gt hc) (ne_of_gt hd), abs_div, abs_of_pos hcd]
  rw [div_le_div_iff₀ hcd hm, mul_comm c b]
  linarith

private lemma exists_tendsto_of_cleared_cauchy (S D : ℕ → ℝ)
    (hD : ∀ j : ℕ, 2 ≤ j → 0 < D j)
    (hC : ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧ ∀ j k : ℕ, K ≤ j → j ≤ k →
      (m : ℝ) * |S j * D k - S k * D j| ≤ D j * D k) :
    ∃ b : ℝ, Tendsto (fun N : ℕ ↦ S N / D N) atTop (𝓝 b) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let m : ℕ := n + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_lt : 1 / (m : ℝ) < ε := by
    simpa [m, Nat.cast_add, Nat.cast_one] using hn
  obtain ⟨K, hK2, hK⟩ := hC m hm1
  refine ⟨K, fun j hj k hk => ?_⟩
  rcases le_total j k with hjk | hkj
  · rw [Real.dist_eq]
    have hle := abs_div_sub_div_le (hD j (by omega)) (hD k (by omega)) hm_pos (hK j k hj hjk)
    exact lt_of_le_of_lt hle hm_lt
  · rw [dist_comm, Real.dist_eq]
    have hle := abs_div_sub_div_le (hD k (by omega)) (hD j (by omega)) hm_pos (hK k j hk hkj)
    exact lt_of_le_of_lt hle hm_lt

end OMA.Erdos975R1H3R1H1

theorem OMA.solution : OMA.R_Erdos975_erdos_975_R1_H3_R1.H1 := by
  intro hCauchy f hdeg hirr hpos
  have hpos' : ∃ M : ℤ, ∀ n : ℤ, M ≤ n → 1 ≤ f.eval n :=
    Filter.eventually_atTop.mp hpos
  exact OMA.Erdos975R1H3R1H1.exists_tendsto_of_cleared_cauchy
    (fun j => ∑ n ∈ Finset.range (j + 1),
      (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
        (fun p ↦ j < p.1 ∧ j < p.2)).card : ℝ))
    (fun j => (j : ℝ) * Real.log j)
    OMA.Erdos975R1H3R1H1.denom_pos
    (hCauchy f hdeg hirr hpos')
