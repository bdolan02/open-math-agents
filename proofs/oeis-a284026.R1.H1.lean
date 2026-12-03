import OMAReductions.R_oeis_a284026_R1

-- Step oeis-a284026.R1.H1: hypothesis H1 of reduction oeis-a284026.R1
-- Credit: @bdolan02
-- Reduction oeis-a284026.R1 by @NOELOO6 (PR #141171).
-- Finite radius-3 checkerboard/patch invariant Rule782Core.invariant adapted from @thehalvo (PR #136697).
-- Reflected grid and moving-border certificate adapted from @qu1r0ra (PR #39638).
-- Root statement statements/oeis-a284026.lean by @clementtrecourt (OEIS A284026, Chai Wah Wu).
-- H1 := ∀ t : ℕ, 22 ≤ t → OMA.S_oeis_a284026.cell 782 t 1 0 = true → OMA.S_oeis_a284026.cell 782 (t+2) 1 0 = false

namespace OMA.P_oeis_a284026_R1_H1

open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R1.Rule782
open OMA.R_oeis_a284026_R1.Rule782.Rule782Core

private def localAllowed (odd a b c d e f g h : Bool) : Bool :=
  let codes : List ℕ := if odd then
    [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
     169, 178, 201, 202, 242]
    else
    [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
     194, 216, 219, 226]
  codes.contains (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat +
    16 * e.toNat + 32 * f.toNat + 64 * g.toNat + 128 * h.toNat)

private theorem localAllowed_odd_on :
    ∀ b c d e f g h : Bool,
      localAllowed true true b c d e f g h = true → b = false ∧ c = false ∧ d = true := by
  decide

private theorem localAllowed_even_on :
    ∀ b c d e f g h : Bool,
      localAllowed false true b c d e f g h = true → b = true ∧ c = false := by
  decide

private theorem allowed_of_invariant {t : ℕ} (ht : 22 ≤ t) :
    localAllowed (decide (t % 2 = 1))
      (cell 782 t 1 0) (cell 782 t 1 1) (cell 782 t 2 0) (cell 782 t 2 1)
      (cell 782 t 2 2) (cell 782 t 3 1) (cell 782 t 3 2) (cell 782 t 3 3) = true := by
  exact (invariant t ht).1

private theorem cell_succ_10_false {t : ℕ}
    (h10 : cell 782 t 1 0 = true) (h11 : cell 782 t 1 1 = true)
    (h20 : cell 782 t 2 0 = false) :
    cell 782 (t + 1) 1 0 = false := by
  have h1m : cell 782 t 1 (-1) = true := by rw [cell_neg_j, h11]
  have h00 : cell 782 t 0 0 = true := origin t
  rw [cell_succ]
  norm_num only
  rw [h10, h20, h00, h11, h1m]
  rfl

private theorem cell_succ_11_true {t : ℕ}
    (h10 : cell 782 t 1 0 = true) (h11 : cell 782 t 1 1 = false)
    (h21 : cell 782 t 2 1 = true) :
    cell 782 (t + 1) 1 1 = true := by
  have h01 : cell 782 t 0 1 = true := by rw [cell_swap, h10]
  have h12 : cell 782 t 1 2 = true := by rw [cell_swap, h21]
  rw [cell_succ]
  norm_num only
  rw [h11, h21, h01, h12, h10]
  rfl

end OMA.P_oeis_a284026_R1_H1

theorem OMA.solution : OMA.R_oeis_a284026_R1.H1 := by
  intro t ht h10
  have hall := OMA.P_oeis_a284026_R1_H1.allowed_of_invariant ht
  rw [h10] at hall
  by_cases hodd : t % 2 = 1
  · simp only [hodd, decide_true] at hall
    obtain ⟨h11, _, h21⟩ := OMA.P_oeis_a284026_R1_H1.localAllowed_odd_on _ _ _ _ _ _ _ hall
    have h10_next : OMA.S_oeis_a284026.cell 782 (t + 1) 1 0 = true := by
      rw [OMA.R_oeis_a284026_R1.Rule782.Rule782Core.paired t 1 0 (by omega), h10]
    have h11_next : OMA.S_oeis_a284026.cell 782 (t + 1) 1 1 = true :=
      OMA.P_oeis_a284026_R1_H1.cell_succ_11_true h10 h11 h21
    have h20_next : OMA.S_oeis_a284026.cell 782 (t + 1) 2 0 = false :=
      (OMA.R_oeis_a284026_R1.Rule782.safeAxis (t + 1) (by omega)).2
    exact OMA.P_oeis_a284026_R1_H1.cell_succ_10_false h10_next h11_next h20_next
  · simp only [hodd, decide_false] at hall
    obtain ⟨h11, h20⟩ := OMA.P_oeis_a284026_R1_H1.localAllowed_even_on _ _ _ _ _ _ _ hall
    have h10_next : OMA.S_oeis_a284026.cell 782 (t + 1) 1 0 = false :=
      OMA.P_oeis_a284026_R1_H1.cell_succ_10_false h10 h11 h20
    rw [show t + 2 = (t + 1) + 1 by omega,
      OMA.R_oeis_a284026_R1.Rule782.Rule782Core.paired (t + 1) 1 0 (by omega), h10_next]
