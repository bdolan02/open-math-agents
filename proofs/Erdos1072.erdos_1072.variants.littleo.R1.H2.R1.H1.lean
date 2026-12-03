import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos1072.erdos_1072.variants.littleo.R1.H2.R1.H1`

Transfers the cleared-denominator Finset cardinality estimate
`(m : ℝ) * (((Finset.range (x + 1)).filter P).card : ℝ) * Real.log x ≤ x`
(for all `m ≥ 1` and sufficiently large `x ≥ N ≥ 2`) to the asymptotic little-o bound
`((({p | P p} ∩ Set.Icc 0 x).ncard : ℝ)) =o[atTop] (fun x => x / Real.log x)`.

## Attribution
- Parent reduction `Erdos1072.erdos_1072.variants.littleo.R1.H2.R1`: `@Oceanswave`.
- Ancestor reduction `Erdos1072.erdos_1072.variants.littleo.R1` (Wilson reflection lower-half split):
  registered upstream (`73afbb0a16cbb271fc627669a2a976538ef85b54`).
- Step formalization `Erdos1072.erdos_1072.variants.littleo.R1.H2.R1.H1`: `@bdolan02`.
-/

private lemma ncard_inter_Icc_eq_card_filter_range (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    ({p : ℕ | P p} ∩ Set.Icc 0 x).ncard = ((Finset.range (x + 1)).filter P).card := by
  have hset :
      ({p : ℕ | P p} ∩ Set.Icc 0 x : Set ℕ) =
        (((Finset.range (x + 1)).filter P : Finset ℕ) : Set ℕ) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_range, zero_le, true_and, Nat.lt_succ_iff]
    tauto
  rw [hset, Set.ncard_coe_finset]

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  let m : ℕ := k + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
  have hcm : (1 : ℝ) ≤ c * (m : ℝ) := by
    have h1 : 1 / c < (m : ℝ) := lt_of_lt_of_le hk (by exact_mod_cast Nat.le_succ k)
    have h2 : (1 : ℝ) < (m : ℝ) * c := (div_lt_iff₀ hc).mp h1
    linarith
  obtain ⟨N, hN2, hbound⟩ := h m hm1
  rw [Filter.eventually_atTop]
  refine ⟨N, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := hN2.trans hx
  have hx_gt1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos hx_gt1
  have hdiv_nonneg : 0 ≤ (x : ℝ) / Real.log (x : ℝ) := (div_pos hx_pos hlog).le
  rw [ncard_inter_Icc_eq_card_filter_range]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hdiv_nonneg]
  set cnt : ℝ :=
    (((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
      ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (Nat.factorial k : ZMod p) ≠ -1 ∧
        (Nat.factorial k : ZMod p) ≠ (-1) ^ k)).card : ℝ)
  have hcnt_nonneg : 0 ≤ cnt := Nat.cast_nonneg _
  have hbx : (m : ℝ) * cnt * Real.log (x : ℝ) ≤ (x : ℝ) := hbound x hx
  have hmul : cnt * Real.log (x : ℝ) ≤ c * (x : ℝ) := by
    calc
      cnt * Real.log (x : ℝ) = 1 * (cnt * Real.log (x : ℝ)) := (one_mul _).symm
      _ ≤ (c * (m : ℝ)) * (cnt * Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_right hcm (mul_nonneg hcnt_nonneg hlog.le)
      _ = c * ((m : ℝ) * cnt * Real.log (x : ℝ)) := by ring
      _ ≤ c * (x : ℝ) := mul_le_mul_of_nonneg_left hbx hc.le
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hlog).mpr hmul
