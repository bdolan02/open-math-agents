import OMAReductions.R_Erdos979_erdos_979_R1_H3_R1
import Mathlib

/-!
# Proof of `Erdos979.erdos_979.R1.H3.R1.H1`

Transfers cofinal finite `k`-multiset prime-power witnesses (`M ≤ T.card`) for `k ≥ 4` to the
infinite limsup statement `Filter.limsup (fun n => (Erdos979.solutionSet n k).encard) Filter.atTop = ⊤`.

## Adaptation & Attribution
- Prior exact-cardinality limsup argument (for all `k ≥ 2`): `dogaozden`, PR `#160332`.
  Here the hypothesis is restricted to `k ≥ 4` and supplies a finite witness set `T` whose
  cardinality satisfies the inequality `M ≤ T.card` (rather than exact equality `T.card = M`).
  We adapt the transfer by embedding `(T : Set (Multiset ℕ)) ⊆ Erdos979.solutionSet n k`,
  lifting `M ≤ T.card` through explicit `ℕ → ℕ∞` casting (`Nat.cast_le`) and `Set.encard`
  monotonicity (`Set.encard_le_encard` with `Set.encard_coe_eq_coe_finsetCard`), and concluding
  `limsup = ⊤` from cofinal domination of every `M : ℕ` via `Filter.le_limsup_of_frequently_le`.
- Parent reduction `Erdos979.erdos_979.R1.H3.R1`: `@Oceanswave`.
- Ancestor reduction `Erdos979.erdos_979.R1`: `@sntntHb`.
- Step formalization `Erdos979.erdos_979.R1.H3.R1.H1`: `@bdolan02`.
-/

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H3_R1.H1 := by
  intro h k hk
  let L : ℕ∞ := Filter.limsup (fun n => (Erdos979.solutionSet n k).encard) Filter.atTop
  have hdom : ∀ M : ℕ, (M : ℕ∞) ≤ L := by
    intro M
    refine Filter.le_limsup_of_frequently_le ?_ (Filter.isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, T, hM, hT⟩ := h k hk M N
    have hsub : (T : Set (Multiset ℕ)) ⊆ Erdos979.solutionSet n k := fun P hP => hT P hP
    have hle : (M : ℕ∞) ≤ (Erdos979.solutionSet n k).encard :=
      calc
        (M : ℕ∞) ≤ (T.card : ℕ∞) := Nat.cast_le.mpr hM
        _ = (T : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
        _ ≤ (Erdos979.solutionSet n k).encard := Set.encard_le_encard hsub
    exact ⟨n, hn, hle⟩
  change L = ⊤
  by_contra hne
  have hcoe : (L.toNat : ℕ∞) = L := ENat.natCast_toNat hne
  have hsucc : ((L.toNat + 1 : ℕ) : ℕ∞) ≤ (L.toNat : ℕ∞) := hcoe ▸ hdom (L.toNat + 1)
  have hlt : L.toNat + 1 ≤ L.toNat := Nat.cast_le.mp hsucc
  omega
