import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R1

/-!
# Step `Erdos1158.erdos_1158.R1.H3.R1.H1`: integer-power to real-exponent transfer

Proves `OMA.R_Erdos1158_erdos_1158_R1_H3_R1.H1`: the conditional transfer from uniform
natural-number power bounds
`n ^ (t * m * r ^ (t - 1) - m - r ^ (t - 1)) ≤ (Hypergraph.partiteExtremalNumber n t r) ^ (m * r ^ (t - 1))`
(for all `m ≥ 1`) to the eventual real-exponent bound
`(n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤ (Hypergraph.partiteExtremalNumber n t r : ℝ)`
(for all `ε > 0`).

## Attribution
- Proof formalization: `@bdolan02`
- Integer-power elimination reduction (`reductions/Erdos1158.erdos_1158.R1.H3.R1.lean`): `@Oceanswave`
- Parameter-split ancestor reduction (`reductions/Erdos1158.erdos_1158.R1.lean`): `@sntntHb`
- Problem source: Erdős Problem 1158 (`https://www.erdosproblems.com/1158`)
-/

namespace OMA.Proof_Erdos1158_erdos_1158_R1_H3_R1_H1

open Filter

/-- Convert a natural-number power inequality `n ^ A ≤ E ^ D` (with `D > 0`) into
the real-exponent bound `(n : ℝ) ^ ((A : ℝ) / (D : ℝ)) ≤ (E : ℝ)`. -/
private lemma rpow_div_le_of_pow_le {n E A D : ℕ} (hD : 0 < D) (hpow : n ^ A ≤ E ^ D) :
    (n : ℝ) ^ ((A : ℝ) / (D : ℝ)) ≤ (E : ℝ) := by
  have hcast : ((n : ℝ) ^ A) ≤ ((E : ℝ) ^ D) := by exact_mod_cast hpow
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  have hinv_nonneg : (0 : ℝ) ≤ (D : ℝ)⁻¹ := inv_nonneg.mpr hD_pos.le
  have hrpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg n) A) hcast hinv_nonneg
  rw [← Real.rpow_natCast (n : ℝ) A, ← Real.rpow_natCast (E : ℝ) D] at hrpow
  rw [← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_mul (Nat.cast_nonneg E)] at hrpow
  rw [← div_eq_mul_inv, mul_inv_cancel₀ hD_ne, Real.rpow_one] at hrpow
  exact hrpow

/-- No natural subtraction truncates in `t * m * R - m - R` when `t, m, R ≥ 2`,
and the ratio `(t * m * R - m - R) / (m * R)` equals `t - 1 / R - 1 / m` in `ℝ`. -/
private lemma exponent_ratio_eq {t m R : ℕ} (ht : 2 ≤ t) (hm : 2 ≤ m) (hR : 2 ≤ R) :
    ((t * m * R - m - R : ℕ) : ℝ) / ((m * R : ℕ) : ℝ) =
      (t : ℝ) - 1 / (R : ℝ) - 1 / (m : ℝ) := by
  have hmR : m ≤ m * R := Nat.le_mul_of_pos_right m (by omega)
  have hRm : R ≤ m * R := Nat.le_mul_of_pos_left R (by omega)
  have h2 : m + R ≤ 2 * (m * R) := by omega
  have h3 : 2 * (m * R) ≤ t * (m * R) := Nat.mul_le_mul_right (m * R) ht
  have hno_trunc : m + R ≤ t * m * R := by
    rw [Nat.mul_assoc]
    exact le_trans h2 h3
  have hm_le : m ≤ t * m * R := by omega
  have hR_le : R ≤ t * m * R - m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hR_ne : (R : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hR_le, Nat.cast_sub hm_le]
  push_cast
  field_simp [hm_ne, hR_ne]

/-- Express `(r : ℝ) ^ (1 - (t : ℝ))` as `1 / ((r ^ (t - 1) : ℕ) : ℝ)` for `t ≥ 1`. -/
private lemma rpow_one_sub_eq_one_div_pow {r t : ℕ} (ht : 1 ≤ t) :
    (r : ℝ) ^ (1 - (t : ℝ)) = 1 / ((r ^ (t - 1) : ℕ) : ℝ) := by
  have hexp : (1 : ℝ) - (t : ℝ) = -(((t - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub ht]
    push_cast
    ring
  rw [hexp, Real.rpow_neg (Nat.cast_nonneg r), Real.rpow_natCast, one_div, Nat.cast_pow]

private theorem solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R1.H1 := by
  intro hpow_all t r ht hr htr ε hε
  set R : ℕ := r ^ (t - 1) with hR_def
  have hR2 : 2 ≤ R := by
    calc
      2 ≤ r := hr
      _ = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  set m : ℕ := max 2 ⌈1 / ε⌉₊ with hm_def
  have hm2 : 2 ≤ m := le_max_left 2 _
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_m_le_ε : 1 / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
    have hceil_le_m : (⌈1 / ε⌉₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right 2 _)
    have h1 : 1 / ε ≤ (m : ℝ) := le_trans hceil hceil_le_m
    have h2 : 1 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp h1
    exact (div_le_iff₀ hm_pos).mpr (by linarith)
  obtain ⟨N, hN⟩ := hpow_all t r ht hr htr m hm1
  refine Filter.eventually_atTop.mpr ⟨max N 1, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hD_pos : 0 < m * R := Nat.mul_pos (by omega) (by omega)
  have hpow_n : n ^ (t * m * R - m - R) ≤ (Hypergraph.partiteExtremalNumber n t r) ^ (m * R) :=
    hN n hnN
  have hstep : (n : ℝ) ^ (((t * m * R - m - R : ℕ) : ℝ) / ((m * R : ℕ) : ℝ)) ≤
      (Hypergraph.partiteExtremalNumber n t r : ℝ) :=
    rpow_div_le_of_pow_le hD_pos hpow_n
  have hexp_le :
      (t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε ≤
        ((t * m * R - m - R : ℕ) : ℝ) / ((m * R : ℕ) : ℝ) := by
    rw [exponent_ratio_eq ht hm2 hR2, rpow_one_sub_eq_one_div_pow (by omega : 1 ≤ t)]
    linarith
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1_real hexp_le) hstep

end OMA.Proof_Erdos1158_erdos_1158_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R1.H1 :=
  OMA.Proof_Erdos1158_erdos_1158_R1_H3_R1_H1.solution
