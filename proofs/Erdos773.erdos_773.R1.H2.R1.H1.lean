import OMAReductions.R_Erdos773_erdos_773_R1_H2_R1

/-!
Proof of hypothesis `H1` of reduction `Erdos773.erdos_773.R1.H2.R1`:
lifts the quantified integer-power Sidon density bound `(2 ^ k) ^ (m - 1) ≤ A.card ^ m`
(for all integers `m ≥ 2` and sufficiently large `k`) to the real-power bound
`((2 ^ k : ℕ) : ℝ) ^ (1 - ε) ≤ (A.card : ℝ)` for every `ε > 0` and eventually all `k`,
using `m = max 2 ⌈1 / ε⌉₊` and `m`-th roots on the same Sidon witness `A`.

Credit: `@bdolan02`.
Source: parent reduction `Erdos773.erdos_773.R1.H2.R1` by `@Oceanswave`.
-/

-- Step Erdos773.erdos_773.R1.H2.R1.H1: hypothesis H1 of reduction Erdos773.erdos_773.R1.H2.R1
-- Credit: @bdolan02

open Filter

theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1_H2_R1.H1 := by
  intro h ε hε
  let m : ℕ := max 2 ⌈1 / ε⌉₊
  have hm2 : 2 ≤ m := le_max_left 2 ⌈1 / ε⌉₊
  have hm1 : 1 ≤ m := le_trans (by decide) hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hm2
  have hinv_le : (1 : ℝ) / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (m : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast le_max_right 2 ⌈1 / ε⌉₊)
    have hmul : (1 : ℝ) ≤ (m : ℝ) * ε := by
      have := (div_le_iff₀ hε).mp hceil
      linarith
    exact (div_le_iff₀ hm_pos).mpr (by linarith)
  obtain ⟨K, hK⟩ := h m hm2
  rw [eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨A, hsub, hpow, hsidon⟩ := hK k hk
  refine ⟨A, hsub, ?_, hsidon⟩
  let B : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hB1 : (1 : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast Nat.one_le_two_pow (n := k)
  have hB0 : (0 : ℝ) ≤ B := zero_le_one.trans hB1
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg A.card
  have hexp : 1 - ε ≤ 1 - 1 / (m : ℝ) := by linarith
  have hstep1 : B ^ (1 - ε) ≤ B ^ (1 - 1 / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hB1 hexp
  have hpowR : B ^ (m - 1 : ℕ) ≤ (A.card : ℝ) ^ m := by dsimp only [B]; exact_mod_cast hpow
  rw [← Real.rpow_natCast B (m - 1), ← Real.rpow_natCast (A.card : ℝ) m] at hpowR
  have hroot :=
    Real.rpow_le_rpow (Real.rpow_nonneg hB0 _) hpowR (inv_nonneg.mpr hm_pos.le)
  rw [← Real.rpow_mul hB0, ← Real.rpow_mul hA0] at hroot
  have hrm : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
  have hlm : ((m - 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ = 1 - 1 / (m : ℝ) := by
    rw [Nat.cast_sub hm1, Nat.cast_one, sub_mul, hrm, one_mul, one_div]
  rw [hlm, hrm, Real.rpow_one] at hroot
  exact hstep1.trans hroot
