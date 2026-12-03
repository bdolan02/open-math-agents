import OMAReductions.R_Kurepa_kurepa_conjecture_R2
import Mathlib.Combinatorics.Derangements.Exponential

-- Step Kurepa.kurepa_conjecture.R2.H1: hypothesis H1 of reduction Kurepa.kurepa_conjecture.R2
-- Credit: @bdolan02
-- H1 := ∀ m : ℕ, 0 < m → Even m →     1 / ((m : ℝ) + 2) < (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) ∧     (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) < 1 / ((m : ℝ) + 1)

/-!
# Strict two-term alternating remainder bounds for derangements

Proves `OMA.R_Kurepa_kurepa_conjecture_R2.H1`: for every positive even `m`,
`1 / (m + 2) < numDerangements m - m! * Real.exp (-1) < 1 / (m + 1)`.

## Attribution
- Reduction `Kurepa.kurepa_conjecture.R2` by `@perturbedmuffin` (PR #141142), building on
  Petojević, Gordić, Mandić, and Gorjanac Ranitović (2023), Theorem 2.
- Normalized derangement partial-sum identity adapted from `numDerangements_tendsto_inv_e`
  in `Mathlib.Combinatorics.Derangements.Exponential` (Henry Swanson, Patrick Massot).
-/

namespace OMA.KurepaR2H1

open Filter Finset NormedSpace
open scoped Topology

private noncomputable def expTerm (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / (k.factorial : ℝ)

private noncomputable def expPartial (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, expTerm k

/-- The normalized derangement count `D_n / n!` equals the `(n + 1)`-st partial sum of `exp(-1)`.
Adapted from `numDerangements_tendsto_inv_e` in `Mathlib.Combinatorics.Derangements.Exponential`. -/
private lemma numDerangements_div_factorial_eq_expPartial (n : ℕ) :
    (numDerangements n : ℝ) / (n.factorial : ℝ) = expPartial (n + 1) := by
  unfold expPartial expTerm
  rw [← Int.cast_natCast, numDerangements_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le h_le]
  push_cast [Nat.factorial_dvd_factorial h_le]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma tendsto_expPartial :
    Tendsto expPartial atTop (𝓝 (Real.exp (-1))) := by
  apply HasSum.tendsto_sum_nat
  rw [Real.exp_eq_exp_ℝ]
  exact expSeries_div_hasSum_exp (-1 : ℝ)

private lemma inv_succ_factorial_lt_inv_factorial {n : ℕ} (hn : 0 < n) :
    1 / ((n + 1).factorial : ℝ) < 1 / (n.factorial : ℝ) := by
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hlt : (n.factorial : ℝ) < ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 1 by omega)
    nlinarith
  exact one_div_lt_one_div_of_lt hpos hlt

private lemma expPartial_succ (n : ℕ) :
    expPartial (n + 1) = expPartial n + expTerm n := by
  unfold expPartial
  rw [Finset.sum_range_succ]

private lemma expPartial_add_two (n : ℕ) :
    expPartial (n + 2) = expPartial n + expTerm n + expTerm (n + 1) := by
  rw [expPartial_succ, expPartial_succ]

private lemma expTerm_of_even {n : ℕ} (hn : Even n) :
    expTerm n = 1 / (n.factorial : ℝ) := by
  unfold expTerm
  rw [hn.neg_one_pow]

private lemma expTerm_of_odd {n : ℕ} (hn : Odd n) :
    expTerm n = -(1 / (n.factorial : ℝ)) := by
  unfold expTerm
  rw [hn.neg_one_pow]
  ring

private lemma strictAnti_expPartial_odd {m : ℕ} (hm : Even m) :
    StrictAnti (fun k : ℕ => expPartial (m + 1 + 2 * k)) := by
  rcases hm with ⟨r, rfl⟩
  refine strictAnti_nat_of_succ_lt fun k => ?_
  have hidx : r + r + 1 + 2 * (k + 1) = (r + r + 1 + 2 * k) + 2 := by omega
  rw [hidx, expPartial_add_two]
  have hodd : Odd (r + r + 1 + 2 * k) := ⟨r + k, by omega⟩
  have heven : Even (r + r + 1 + 2 * k + 1) := ⟨r + k + 1, by omega⟩
  rw [expTerm_of_odd hodd, expTerm_of_even heven]
  have hlt := inv_succ_factorial_lt_inv_factorial (n := r + r + 1 + 2 * k) (by omega)
  linarith

private lemma strictMono_expPartial_even {m : ℕ} (hm : Even m) :
    StrictMono (fun k : ℕ => expPartial (m + 2 + 2 * k)) := by
  rcases hm with ⟨r, rfl⟩
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hidx : r + r + 2 + 2 * (k + 1) = (r + r + 2 + 2 * k) + 2 := by omega
  rw [hidx, expPartial_add_two]
  have heven : Even (r + r + 2 + 2 * k) := ⟨r + k + 1, by omega⟩
  have hodd : Odd (r + r + 2 + 2 * k + 1) := ⟨r + k + 1, by omega⟩
  rw [expTerm_of_even heven, expTerm_of_odd hodd]
  have hlt := inv_succ_factorial_lt_inv_factorial (n := r + r + 2 + 2 * k) (by omega)
  linarith

private lemma exp_lt_expPartial_add_three {m : ℕ} (hm : Even m) :
    Real.exp (-1) < expPartial (m + 3) := by
  have hanti := strictAnti_expPartial_odd hm
  have hsub : Tendsto (fun k : ℕ => m + 1 + 2 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩
  have htend : Tendsto (fun k : ℕ => expPartial (m + 1 + 2 * k)) atTop (𝓝 (Real.exp (-1))) :=
    tendsto_expPartial.comp hsub
  have hle : Real.exp (-1) ≤ expPartial (m + 1 + 2 * 2) :=
    le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨2, fun k hk => hanti.antitone hk⟩)
  have hlt : expPartial (m + 1 + 2 * 2) < expPartial (m + 1 + 2 * 1) :=
    hanti (by omega : 1 < 2)
  have hidx : m + 1 + 2 * 1 = m + 3 := by omega
  rw [hidx] at hlt
  exact lt_of_le_of_lt hle hlt

private lemma expPartial_add_two_lt_exp {m : ℕ} (hm : Even m) :
    expPartial (m + 2) < Real.exp (-1) := by
  have hmono := strictMono_expPartial_even hm
  have hsub : Tendsto (fun k : ℕ => m + 2 + 2 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩
  have htend : Tendsto (fun k : ℕ => expPartial (m + 2 + 2 * k)) atTop (𝓝 (Real.exp (-1))) :=
    tendsto_expPartial.comp hsub
  have hge : expPartial (m + 2 + 2 * 1) ≤ Real.exp (-1) :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun k hk => hmono.monotone hk⟩)
  have hlt : expPartial (m + 2 + 2 * 0) < expPartial (m + 2 + 2 * 1) :=
    hmono (by omega : 0 < 1)
  have hidx : m + 2 + 2 * 0 = m + 2 := by omega
  rw [hidx] at hlt
  exact lt_of_lt_of_le hlt hge

private lemma remainder_bounds {m : ℕ} (hm : Even m) :
    1 / ((m : ℝ) + 2) < (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) ∧
    (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) < 1 / ((m : ℝ) + 1) := by
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := ne_of_gt hfac_pos
  have hder := numDerangements_div_factorial_eq_expPartial m
  have hdiff :
      (m.factorial : ℝ) * (expPartial (m + 1) - Real.exp (-1)) =
        (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) := by
    rw [← hder, mul_sub, mul_div_cancel₀ _ hfac_ne]
  have hodd1 : Odd (m + 1) := by
    rcases hm with ⟨r, rfl⟩
    exact ⟨r, by omega⟩
  have heven2 : Even (m + 2) := by
    rcases hm with ⟨r, rfl⟩
    exact ⟨r + 1, by omega⟩
  have hfac1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac2 : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
  constructor
  · have hlt := exp_lt_expPartial_add_three hm
    have hstep : expPartial (m + 3) =
        expPartial (m + 1) - 1 / ((m + 1).factorial : ℝ) + 1 / ((m + 2).factorial : ℝ) := by
      have hidx : m + 3 = (m + 1) + 2 := by omega
      rw [hidx, expPartial_add_two, expTerm_of_odd hodd1, expTerm_of_even heven2]
      ring
    have hgap :
        1 / ((m + 1).factorial : ℝ) - 1 / ((m + 2).factorial : ℝ) <
          expPartial (m + 1) - Real.exp (-1) := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hgap hfac_pos
    rw [hdiff] at hmul
    have hlhs :
        (m.factorial : ℝ) * (1 / ((m + 1).factorial : ℝ) - 1 / ((m + 2).factorial : ℝ)) =
          1 / ((m : ℝ) + 2) := by
      rw [hfac1, hfac2]
      field_simp
      ring
    rwa [hlhs] at hmul
  · have hlt := expPartial_add_two_lt_exp hm
    have hstep : expPartial (m + 2) = expPartial (m + 1) - 1 / ((m + 1).factorial : ℝ) := by
      have hidx : m + 2 = (m + 1) + 1 := by omega
      rw [hidx, expPartial_succ, expTerm_of_odd hodd1]
      ring
    have hgap : expPartial (m + 1) - Real.exp (-1) < 1 / ((m + 1).factorial : ℝ) := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hgap hfac_pos
    rw [hdiff] at hmul
    have hrhs :
        (m.factorial : ℝ) * (1 / ((m + 1).factorial : ℝ)) = 1 / ((m : ℝ) + 1) := by
      rw [hfac1]
      field_simp
    rwa [hrhs] at hmul

end OMA.KurepaR2H1

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R2.H1 := by
  intro m _ hm
  exact OMA.KurepaR2H1.remainder_bounds hm
