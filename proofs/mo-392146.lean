import OMAStatements.S_mo_392146
import Mathlib

/-!
# Proof of `mo-392146`

We prove that for any prime `p`, dimension `n + 1` with `p ≤ 2 ^ (n + 1)`, and any set `S` of
`p` distinct binary row assignments in `Fin (n + 1) → Bool`, the uniform probability that at
least one selected matrix `A + diag(x) B` (`x ∈ S`) over `ZMod p` is singular is at least `1 / 3`.

The proof counts exact linearly independent row completions over `ZMod p`, uses conditional
independence of pairs `(selected D x, selected D y)` given their shared rows to obtain
`P(E_x ∩ E_y) = q² + (1 - q) s (1 - u) ≤ q² + (1 - q) / (p (p - 1))`, and applies the
second-moment (Paley–Zygmund) inequality `P(Z > 0) ≥ (E[Z])² / E[Z²]`.
-/

open Finset
open scoped BigOperators Classical

namespace MO392146

/-! ### Section 1: Elementary algebra and Cauchy–Schwarz -/

private lemma card_submodule_zmod {p k : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin k → ZMod p)) :
    Fintype.card W = p ^ Module.finrank (ZMod p) W := by
  let b := Module.finBasis (ZMod p) W
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma finrank_sup_span_singleton_of_notMem {p k : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin k → ZMod p)) {v : Fin k → ZMod p} (hv : v ∉ W) :
    Module.finrank (ZMod p) ↥(W ⊔ Submodule.span (ZMod p) {v}) =
      Module.finrank (ZMod p) W + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ W.zero_mem)
  have hdisj : W ⊓ Submodule.span (ZMod p) {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxW, hxS⟩
    rw [Submodule.mem_span_singleton] at hxS
    rcases hxS with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have hvW : v ∈ W := by
        have := W.smul_mem c⁻¹ hxW
        rwa [inv_smul_smul₀ hc] at this
      exact hv hvW
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod p) {v})
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at hadd
  exact hadd

private lemma linearIndependent_cons_disjoint_iff {p k r : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin k → ZMod p))
    (v₀ : Fin k → ZMod p) (w : Fin r → (Fin k → ZMod p)) :
    (LinearIndependent (ZMod p) (Fin.cons (α := fun _ => Fin k → ZMod p) v₀ w) ∧
      Disjoint (Submodule.span (ZMod p)
        (Set.range (Fin.cons (α := fun _ => Fin k → ZMod p) v₀ w))) W) ↔
    (v₀ ∉ W ∧ LinearIndependent (ZMod p) w ∧
      Disjoint (Submodule.span (ZMod p) (Set.range w))
        (W ⊔ Submodule.span (ZMod p) {v₀})) := by
  set f : Fin (r + 1) → (Fin k → ZMod p) := Fin.cons (α := fun _ => Fin k → ZMod p) v₀ w
  have hrange : Set.range f = insert v₀ (Set.range w) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  have hspan_f : Submodule.span (ZMod p) (Set.range f) =
      Submodule.span (ZMod p) {v₀} ⊔ Submodule.span (ZMod p) (Set.range w) := by
    rw [hrange, Set.insert_eq, Submodule.span_union]
  constructor
  · rintro ⟨hli, hdisj⟩
    have hv₀_ne : v₀ ≠ 0 := by
      have h0 := hli.ne_zero 0
      simpa [f] using h0
    have hv₀_notW : v₀ ∉ W := by
      intro hvW
      have hv_span : v₀ ∈ Submodule.span (ZMod p) (Set.range f) :=
        Submodule.subset_span ⟨0, rfl⟩
      exact hv₀_ne (Submodule.disjoint_def.mp hdisj v₀ hv_span hvW)
    have hli_w : LinearIndependent (ZMod p) w := by
      have : w = f ∘ Fin.succ := by ext j i; rfl
      rw [this]
      exact hli.comp Fin.succ (Fin.succ_injective r)
    have hdisj_w : Disjoint (Submodule.span (ZMod p) (Set.range w))
        (W ⊔ Submodule.span (ZMod p) {v₀}) := by
      rw [Submodule.disjoint_def]
      intro x hx_w hx_sup
      rw [Submodule.mem_sup] at hx_sup
      rcases hx_sup with ⟨y, hyW, z, hz_v, hyz⟩
      have hxz : x - z ∈ Submodule.span (ZMod p) (Set.range f) := by
        rw [hspan_f]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right hx_w) (Submodule.mem_sup_left hz_v)
      have hy_eq : x - z = y := by
        have := eq_sub_of_add_eq hyz
        exact this.symm
      rw [hy_eq] at hxz
      have hy0 : y = 0 := Submodule.disjoint_def.mp hdisj y hxz hyW
      have hxz0 : x = z := by rw [hy0, zero_add] at hyz; exact hyz.symm
      rw [Submodule.mem_span_singleton] at hz_v
      rcases hz_v with ⟨c, rfl⟩
      rw [hxz0] at hx_w
      -- Now `c • v₀ ∈ span (range w)`
      have hlin_comb : Submodule.span (ZMod p) (Set.range w) =
          Submodule.span (ZMod p) (f '' (Set.range (Fin.succ : Fin r → Fin (r + 1)))) := by
        congr 1
        ext u
        simp only [f, Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨j.succ, ⟨j, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨j, rfl⟩
      rw [hlin_comb] at hx_w
      have hc0 : c = 0 := by
        by_contra hc
        have hv₀_in : v₀ ∈ Submodule.span (ZMod p)
            (f '' (Set.range (Fin.succ : Fin r → Fin (r + 1)))) := by
          have := Submodule.smul_mem _ c⁻¹ hx_w
          rwa [inv_smul_smul₀ hc] at this
        have h0not : (0 : Fin (r + 1)) ∉ Set.range (Fin.succ : Fin r → Fin (r + 1)) := by
          rintro ⟨j, hj⟩
          exact Fin.succ_ne_zero j hj
        have hdisj0 := LinearIndependent.disjoint_span_image hli (s := {0})
          (t := Set.range (Fin.succ : Fin r → Fin (r + 1))) (by
            rw [Set.disjoint_singleton_left]; exact h0not)
        have hv₀_left : v₀ ∈ Submodule.span (ZMod p) (f '' {(0 : Fin (r + 1))}) := by
          rw [Set.image_singleton]
          exact Submodule.subset_span (Set.mem_singleton _)
        exact hv₀_ne (Submodule.disjoint_def.mp hdisj0 v₀ hv₀_left hv₀_in)
      rw [hxz0, hc0, zero_smul]
    exact ⟨hv₀_notW, hli_w, hdisj_w⟩
  · rintro ⟨hv₀_notW, hli_w, hdisj_w⟩
    have hv₀_ne : v₀ ≠ 0 := fun h => hv₀_notW (h ▸ W.zero_mem)
    have hv₀_not_span : v₀ ∉ Submodule.span (ZMod p) (Set.range w) := by
      intro hv_span
      exact hv₀_ne (Submodule.disjoint_def.mp hdisj_w v₀ hv_span
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v₀))))
    have hli_f : LinearIndependent (ZMod p) f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_succ] at hg
      have hg0 : g 0 = 0 := by
        by_contra hne
        have hsum_mem : ∑ j : Fin r, g j.succ • w j ∈ Submodule.span (ZMod p) (Set.range w) :=
          Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hv_eq : v₀ = -(g 0)⁻¹ • ∑ j : Fin r, g j.succ • w j := by
          have h1 : g 0 • v₀ = -(∑ j : Fin r, g j.succ • w j) := eq_neg_of_add_eq_zero_left hg
          calc
            v₀ = (g 0)⁻¹ • (g 0 • v₀) := (inv_smul_smul₀ hne v₀).symm
            _ = (g 0)⁻¹ • (-(∑ j : Fin r, g j.succ • w j)) := by rw [h1]
            _ = -(g 0)⁻¹ • ∑ j : Fin r, g j.succ • w j := by rw [smul_neg, neg_smul]
        rw [hv_eq] at hv₀_not_span
        exact hv₀_not_span (Submodule.smul_mem _ _ hsum_mem)
      rw [hg0, zero_smul, zero_add] at hg
      cases i using Fin.cases with
      | zero => exact hg0
      | succ j => exact (Fintype.linearIndependent_iff.mp hli_w) (fun j => g j.succ) hg j
    have hdisj_f : Disjoint (Submodule.span (ZMod p) (Set.range f)) W := by
      rw [Submodule.disjoint_def]
      intro x hx_f hxW
      rw [hspan_f, Submodule.mem_sup] at hx_f
      rcases hx_f with ⟨z, hz_v, y, hy_w, hzy⟩
      have hy_in : y ∈ W ⊔ Submodule.span (ZMod p) {v₀} := by
        have hy_eq : y = x - z := eq_sub_of_add_eq' hzy
        rw [hy_eq]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right hz_v)
      have hy0 : y = 0 := Submodule.disjoint_def.mp hdisj_w y hy_w hy_in
      rw [hy0, add_zero] at hzy
      rw [← hzy] at hxW
      rw [Submodule.mem_span_singleton] at hz_v
      rcases hz_v with ⟨c, rfl⟩
      by_cases hc : c = 0
      · rw [← hzy, hc, zero_smul]
      · exfalso
        have hvW : v₀ ∈ W := by
          have := W.smul_mem c⁻¹ hxW
          rwa [inv_smul_smul₀ hc] at this
        exact hv₀_notW hvW
    exact ⟨hli_f, hdisj_f⟩

private lemma card_linearIndependent_disjoint_span {p k : ℕ} [Fact p.Prime] :
    ∀ (r : ℕ) (W : Submodule (ZMod p) (Fin k → ZMod p)),
      (Finset.univ.filter fun w : Fin r → (Fin k → ZMod p) =>
        LinearIndependent (ZMod p) w ∧
        Disjoint (Submodule.span (ZMod p) (Set.range w)) W).card =
      ∏ j ∈ Finset.range r, (p ^ k - p ^ (Module.finrank (ZMod p) W + j)) := by
  intro r
  induction r with
  | zero =>
    intro W
    rw [Finset.prod_range_zero]
    have h1 : (Finset.univ.filter fun w : Fin 0 → (Fin k → ZMod p) =>
        LinearIndependent (ZMod p) w ∧
        Disjoint (Submodule.span (ZMod p) (Set.range w)) W) = Finset.univ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨linearIndependent_empty_type, ?_⟩
      have hr : Set.range w = ∅ := Set.range_eq_empty w
      rw [hr, Submodule.span_empty]
      exact disjoint_bot_left
    rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  | succ r ih =>
    intro W
    set S_all := Finset.univ.filter fun w : Fin (r + 1) → (Fin k → ZMod p) =>
      LinearIndependent (ZMod p) w ∧
      Disjoint (Submodule.span (ZMod p) (Set.range w)) W
    set S_head := Finset.univ.filter fun v₀ : Fin k → ZMod p => v₀ ∉ W
    let S_tail : (Fin k → ZMod p) → Finset (Fin r → (Fin k → ZMod p)) := fun v₀ =>
      Finset.univ.filter fun w : Fin r → (Fin k → ZMod p) =>
        LinearIndependent (ZMod p) w ∧
        Disjoint (Submodule.span (ZMod p) (Set.range w)) (W ⊔ Submodule.span (ZMod p) {v₀})
    have hcard_bij : S_all.card = (S_head.sigma S_tail).card := by
      refine Finset.card_bij (fun w _ => (⟨w 0, Fin.tail w⟩ : Sigma fun _ => Fin r → (Fin k → ZMod p))) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw
        have hw_eq : Fin.cons (α := fun _ => Fin k → ZMod p) (w 0) (Fin.tail w) = w :=
          Fin.cons_self_tail w
        have hiff := (linearIndependent_cons_disjoint_iff W (w 0) (Fin.tail w)).mp (by
          rw [hw_eq]; exact hw.2)
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.2⟩⟩
      · intro w₁ _ w₂ _ heq
        have h0 : w₁ 0 = w₂ 0 := congrArg Sigma.fst heq
        have ht : Fin.tail w₁ = Fin.tail w₂ := by
          have := congrArg Sigma.snd heq
          simpa using this
        rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, h0, ht]
      · rintro ⟨v₀, w⟩ hvw
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hvw
        refine ⟨Fin.cons (α := fun _ => Fin k → ZMod p) v₀ w, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (linearIndependent_cons_disjoint_iff W v₀ w).mpr
            ⟨hvw.1.2, hvw.2.2⟩⟩
        · ext <;> simp
    have hhead_card : S_head.card = p ^ k - p ^ Module.finrank (ZMod p) W := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k → ZMod p))) (p := fun v => v ∈ W)
      have hW_card : (Finset.univ.filter fun v : Fin k → ZMod p => v ∈ W).card =
          p ^ Module.finrank (ZMod p) W := by
        rw [← Fintype.card_subtype, card_submodule_zmod]
      have huniv : (Finset.univ : Finset (Fin k → ZMod p)).card = p ^ k := by
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [hW_card, huniv] at htot
      change p ^ Module.finrank (ZMod p) W + S_head.card = p ^ k at htot
      omega
    rw [hcard_bij, Finset.card_sigma]
    have hsum_eq : ∑ v₀ ∈ S_head, (S_tail v₀).card =
        ∑ _v₀ ∈ S_head, ∏ j ∈ Finset.range r, (p ^ k - p ^ (Module.finrank (ZMod p) W + (j + 1))) := by
      refine Finset.sum_congr rfl fun v₀ hv₀ => ?_
      have hv_notW : v₀ ∉ W := (Finset.mem_filter.mp hv₀).2
      rw [ih (W ⊔ Submodule.span (ZMod p) {v₀}), finrank_sup_span_singleton_of_notMem W hv_notW]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 2
      omega
    rw [hsum_eq, Finset.sum_const, smul_eq_mul, hhead_card, Finset.prod_range_succ']
    rw [add_zero, mul_comm]

private lemma card_invertible_matrices {p k : ℕ} [Fact p.Prime] :
    (Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (ZMod p) => M.det ≠ 0).card =
      ∏ j ∈ Finset.range k, (p ^ k - p ^ j) := by
  have hcard :
      (Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (ZMod p) => M.det ≠ 0).card =
      (Finset.univ.filter fun w : Fin k → (Fin k → ZMod p) =>
        LinearIndependent (ZMod p) w ∧
        Disjoint (Submodule.span (ZMod p) (Set.range w)) ⊥).card := by
    refine Finset.card_bij (fun M _ => (fun i => M i : Fin k → Fin k → ZMod p)) ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_filter] at hM ⊢
      refine ⟨Finset.mem_univ _, ?_, disjoint_bot_right⟩
      have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM.2)
      exact (Matrix.linearIndependent_rows_iff_isUnit (A := M)).mpr hu
    · intro M₁ _ M₂ _ h
      ext i j
      exact congrFun (congrFun h i) j
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨Matrix.of w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hu : IsUnit (Matrix.of w) :=
        (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of w)).mp hw.2.1
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (Matrix.of w)).mp hu)
  rw [hcard, card_linearIndependent_disjoint_span k ⊥]
  simp only [finrank_bot, zero_add]

private lemma linearIndependent_sum_elim_iff {p k m r : ℕ} [Fact p.Prime]
    (u : Fin m → (Fin k → ZMod p)) (w : Fin r → (Fin k → ZMod p)) :
    LinearIndependent (ZMod p) (Sum.elim u w) ↔
      (LinearIndependent (ZMod p) u ∧ LinearIndependent (ZMod p) w ∧
        Disjoint (Submodule.span (ZMod p) (Set.range w))
          (Submodule.span (ZMod p) (Set.range u))) := by
  constructor
  · intro hli
    have hli_u : LinearIndependent (ZMod p) u := hli.comp Sum.inl Sum.inl_injective
    have hli_w : LinearIndependent (ZMod p) w := hli.comp Sum.inr Sum.inr_injective
    have hdisj : Disjoint (Submodule.span (ZMod p) (Set.range w))
        (Submodule.span (ZMod p) (Set.range u)) := by
      have h1 : Set.range w = Sum.elim u w '' Set.range Sum.inr := by
        ext x; simp [Set.mem_range, Set.mem_image]
      have h2 : Set.range u = Sum.elim u w '' Set.range Sum.inl := by
        ext x; simp [Set.mem_range, Set.mem_image]
      rw [h1, h2]
      refine LinearIndependent.disjoint_span_image hli ?_
      rw [Set.disjoint_left]
      rintro _ ⟨j, rfl⟩ ⟨i, hi⟩
      exact Sum.inr_ne_inl hi.symm
    exact ⟨hli_u, hli_w, hdisj⟩
  · rintro ⟨hli_u, hli_w, hdisj⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl, Sum.elim_inr] at hg
    have hu_mem : ∑ a : Fin m, g (Sum.inl a) • u a ∈ Submodule.span (ZMod p) (Set.range u) :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hw_mem : ∑ b : Fin r, g (Sum.inr b) • w b ∈ Submodule.span (ZMod p) (Set.range w) :=
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    have hw_eq : ∑ b : Fin r, g (Sum.inr b) • w b = -(∑ a : Fin m, g (Sum.inl a) • u a) :=
      eq_neg_of_add_eq_zero_right hg
    have hw_in_u : ∑ b : Fin r, g (Sum.inr b) • w b ∈ Submodule.span (ZMod p) (Set.range u) := by
      rw [hw_eq]; exact Submodule.neg_mem _ hu_mem
    have hw0 : ∑ b : Fin r, g (Sum.inr b) • w b = 0 :=
      Submodule.disjoint_def.mp hdisj _ hw_mem hw_in_u
    have hu0 : ∑ a : Fin m, g (Sum.inl a) • u a = 0 := by
      rw [hw0, add_zero] at hg; exact hg
    intro s
    cases s with
    | inl a => exact (Fintype.linearIndependent_iff.mp hli_u) (fun a => g (Sum.inl a)) hu0 a
    | inr b => exact (Fintype.linearIndependent_iff.mp hli_w) (fun b => g (Sum.inr b)) hw0 b

/-! ### Section 2: Exact single and pair singularity probabilities -/

private noncomputable def tailProd (p k a b : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico a b, (1 - (p : ℝ) ^ j / (p : ℝ) ^ k)

private lemma tailProd_zero_eq_prod_range (p k m : ℕ) :
    tailProd p k 0 m = ∏ j ∈ Finset.range m, (1 - (p : ℝ) ^ j / (p : ℝ) ^ k) := by
  simp [tailProd, Nat.Ico_zero_eq_range]

private lemma cast_prod_sub_div {p k m r : ℕ} [Fact p.Prime] (hmr : m + r ≤ k) :
    ((∏ j ∈ Finset.range r, (p ^ k - p ^ (m + j)) : ℕ) : ℝ) / ((p : ℝ) ^ k) ^ r =
      tailProd p k m (m + r) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpk0 : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp0 k
  have hdenom : ((p : ℝ) ^ k) ^ r = ∏ _j ∈ Finset.range r, ((p : ℝ) ^ k) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [Nat.cast_prod, hdenom, ← Finset.prod_div_distrib]
  rw [tailProd]
  refine Finset.prod_bij (fun j _ => m + j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico]
    omega
  · intro j₁ _ j₂ _ heq; omega
  · intro t ht
    rw [Finset.mem_Ico] at ht
    exact ⟨t - m, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hle : p ^ (m + j) ≤ p ^ k := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, sub_div, div_self hpk0.ne']

private lemma card_input (p n : ℕ) [Fact p.Prime] :
    Fintype.card (OMA.S_mo_392146.Input p n) =
      (p ^ (n + 1)) ^ (n + 1) * (p ^ (n + 1)) ^ (n + 1) := by
  change Fintype.card ((Fin (n + 1) → Fin (n + 1) → ZMod p) ×
    (Fin (n + 1) → Fin (n + 1) → ZMod p)) = _
  simp [ZMod.card]

private lemma prob_singular_single {p n : ℕ} [Fact p.Prime] (x : OMA.S_mo_392146.Assignment n) :
    ((Finset.univ.filter fun D : OMA.S_mo_392146.Input p n =>
        (OMA.S_mo_392146.selected D x).det = 0).card : ℝ) /
      (Fintype.card (OMA.S_mo_392146.Input p n) : ℝ) =
    1 - tailProd p (n + 1) 0 (n + 1) := by
  set k := n + 1
  let e : OMA.S_mo_392146.Input p n ≃
      Matrix (Fin k) (Fin k) (ZMod p) × Matrix (Fin k) (Fin k) (ZMod p) :=
    { toFun := fun D => (OMA.S_mo_392146.selected D x, D.2)
      invFun := fun P =>
        (fun i j => P.1 i j - if x i then P.2 i j else 0, P.2)
      left_inv := fun ⟨A, B⟩ => by
        ext i j
        · simp [OMA.S_mo_392146.selected]
        · rfl
      right_inv := fun ⟨M, B⟩ => by
        ext i j
        · simp [OMA.S_mo_392146.selected]
        · rfl }
  have hcard_ne :
      (Finset.univ.filter fun D : OMA.S_mo_392146.Input p n =>
        (OMA.S_mo_392146.selected D x).det ≠ 0).card =
      (∏ j ∈ Finset.range k, (p ^ k - p ^ j)) * (p ^ k) ^ k := by
    have hbij :
        (Finset.univ.filter fun D : OMA.S_mo_392146.Input p n =>
          (OMA.S_mo_392146.selected D x).det ≠ 0).card =
        ((Finset.univ.filter fun M : Matrix (Fin k) (Fin k) (ZMod p) => M.det ≠ 0) ×ˢ
          (Finset.univ : Finset (Matrix (Fin k) (Fin k) (ZMod p)))).card := by
      refine Finset.card_bij (fun D _ => e D) ?_ ?_ ?_
      · intro D hD
        rw [Finset.mem_filter] at hD
        rw [Finset.mem_product, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hD.2⟩, Finset.mem_univ _⟩
      · intro D₁ _ D₂ _ heq; exact e.injective heq
      · rintro ⟨M, B⟩ hMB
        rw [Finset.mem_product, Finset.mem_filter] at hMB
        refine ⟨e.symm (M, B), ?_, e.apply_symm_apply (M, B)⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsel : OMA.S_mo_392146.selected (e.symm (M, B)) x = M := by
          have := congrArg Prod.fst (e.apply_symm_apply (M, B))
          exact this
        rw [hsel]
        exact hMB.1.2
    rw [hbij, Finset.card_product, card_invertible_matrices, Finset.card_univ]
    congr 1
    change Fintype.card (Fin k → Fin k → ZMod p) = (p ^ k) ^ k
    simp [ZMod.card]
  have hcard_in : Fintype.card (OMA.S_mo_392146.Input p n) = (p ^ k) ^ k * (p ^ k) ^ k :=
    card_input p n
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (OMA.S_mo_392146.Input p n)))
    (p := fun D => (OMA.S_mo_392146.selected D x).det = 0)
  rw [Finset.card_univ] at hcompl
  have hcard_eq :
      (Finset.univ.filter fun D : OMA.S_mo_392146.Input p n =>
        (OMA.S_mo_392146.selected D x).det = 0).card =
      Fintype.card (OMA.S_mo_392146.Input p n) -
        (∏ j ∈ Finset.range k, (p ^ k - p ^ j)) * (p ^ k) ^ k := by
    change (Finset.univ.filter fun D : OMA.S_mo_392146.Input p n =>
      (OMA.S_mo_392146.selected D x).det = 0).card +
      (Finset.univ.filter fun D : OMA.S_mo_392146.Input p n =>
      (OMA.S_mo_392146.selected D x).det ≠ 0).card =
      Fintype.card (OMA.S_mo_392146.Input p n) at hcompl
    rw [← hcard_ne]
    omega
  have hle : (∏ j ∈ Finset.range k, (p ^ k - p ^ j)) * (p ^ k) ^ k ≤
      Fintype.card (OMA.S_mo_392146.Input p n) := by
    rw [← hcard_ne]
    exact Finset.card_le_univ _
  have hNpos : (0 : ℝ) < (Fintype.card (OMA.S_mo_392146.Input p n) : ℝ) := by
    rw [hcard_in]
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    push_cast
    positivity
  rw [hcard_eq, Nat.cast_sub hle, sub_div, div_self hNpos.ne']
  congr 1
  rw [Nat.cast_mul, hcard_in, Nat.cast_mul]
  have hpk_pos : (0 : ℝ) < ((p ^ k) ^ k : ℕ) := by
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    push_cast
    positivity
  rw [mul_div_mul_right _ _ hpk_pos.ne']
  have hcast := cast_prod_sub_div (p := p) (k := k) (m := 0) (r := k) (by omega)
  simpa only [zero_add, Nat.cast_pow] using hcast

private lemma prob_singular_pair {p n : ℕ} [Fact p.Prime]
    {x y : OMA.S_mo_392146.Assignment n} (hxy : x ≠ y) :
    ∃ m : ℕ, m < n + 1 ∧
      ((Finset.univ.filter fun D : OMA.S_mo_392146.Input p n =>
          (OMA.S_mo_392146.selected D x).det = 0 ∧
          (OMA.S_mo_392146.selected D y).det = 0).card : ℝ) /
        (Fintype.card (OMA.S_mo_392146.Input p n) : ℝ) =
      (1 - tailProd p (n + 1) 0 m) +
        tailProd p (n + 1) 0 m * (1 - tailProd p (n + 1) m (n + 1)) ^ 2 := by
  set k := n + 1
  set R₀ : Finset (Fin k) := Finset.univ.filter fun i => x i = y i
  set R₁ : Finset (Fin k) := Finset.univ.filter fun i => x i ≠ y i
  set m := R₀.card
  set r := R₁.card
  have hmr : m + r = k := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i => x i = y i)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hm_lt : m < k := by
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hr_pos : 0 < r := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    omega
  refine ⟨m, hm_lt, ?_⟩
  let e₀ : Fin m ≃ {i : Fin k // i ∈ R₀} := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let e₁ : Fin r ≃ {i : Fin k // i ∈ R₁} := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let eR : Fin k ≃ Fin m ⊕ Fin r :=
    { toFun := fun i =>
        if h : i ∈ R₀ then Sum.inl (e₀.symm ⟨i, h⟩)
        else Sum.inr (e₁.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun heq => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)⟩⟩)
      invFun := Sum.elim (fun a => (e₀ a).1) (fun b => (e₁ b).1)
      left_inv := fun i => by
        by_cases h : i ∈ R₀ <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl a =>
          have ha : (e₀ a).1 ∈ R₀ := (e₀ a).2
          simp [ha]
        | inr b =>
          have hb : (e₁ b).1 ∉ R₀ := by
            have h1 := (Finset.mem_filter.mp (e₁ b).2).2
            intro h0
            exact h1 (Finset.mem_filter.mp h0).2
          simp [hb] }
  have heR_inl : ∀ a : Fin m, x (eR.symm (Sum.inl a)) = y (eR.symm (Sum.inl a)) := fun a =>
    (Finset.mem_filter.mp (e₀ a).2).2
  have heR_inr : ∀ b : Fin r, x (eR.symm (Sum.inr b)) ≠ y (eR.symm (Sum.inr b)) := fun b =>
    (Finset.mem_filter.mp (e₁ b).2).2
  let V := Fin k → ZMod p
  let toQuad : OMA.S_mo_392146.Input p n →
      (Fin m → V) × (Fin m → V) × (Fin r → V) × (Fin r → V) := fun D =>
    (fun a => OMA.S_mo_392146.selected D x (eR.symm (Sum.inl a)),
     fun a => D.2 (eR.symm (Sum.inl a)),
     fun b => OMA.S_mo_392146.selected D x (eR.symm (Sum.inr b)),
     fun b => OMA.S_mo_392146.selected D y (eR.symm (Sum.inr b)))
  let fromQuad : (Fin m → V) × (Fin m → V) × (Fin r → V) × (Fin r → V) →
      OMA.S_mo_392146.Input p n := fun ⟨u, aux, w₁, w₂⟩ =>
    (fun i j =>
      match eR i with
      | Sum.inl a => u a j - if x i then aux a j else 0
      | Sum.inr b => if x i then w₂ b j else w₁ b j,
     fun i j =>
      match eR i with
      | Sum.inl a => aux a j
      | Sum.inr b => if x i then w₁ b j - w₂ b j else w₂ b j - w₁ b j)
  have hleft : Function.LeftInverse fromQuad toQuad := by
    rintro ⟨A, B⟩
    ext i j
    · dsimp only [fromQuad, toQuad]
      cases h : eR i with
      | inl a =>
        have hi : eR.symm (Sum.inl a) = i := by rw [← h, eR.symm_apply_apply]
        simp [hi, OMA.S_mo_392146.selected]
      | inr b =>
        have hi : eR.symm (Sum.inr b) = i := by rw [← h, eR.symm_apply_apply]
        have hne : x i ≠ y i := by rw [← hi]; exact heR_inr b
        cases hx : x i <;> cases hy : y i
        · exact absurd (hx.trans hy.symm) hne
        · simp [hi, hx, OMA.S_mo_392146.selected]
        · simp [hi, hy, OMA.S_mo_392146.selected]
        · exact absurd (hx.trans hy.symm) hne
    · dsimp only [fromQuad, toQuad]
      cases h : eR i with
      | inl a =>
        have hi : eR.symm (Sum.inl a) = i := by rw [← h, eR.symm_apply_apply]
        simp [hi]
      | inr b =>
        have hi : eR.symm (Sum.inr b) = i := by rw [← h, eR.symm_apply_apply]
        have hne : x i ≠ y i := by rw [← hi]; exact heR_inr b
        cases hx : x i <;> cases hy : y i
        · exact absurd (hx.trans hy.symm) hne
        · simp [hi, hx, hy, OMA.S_mo_392146.selected]
        · simp [hi, hx, hy, OMA.S_mo_392146.selected]
        · exact absurd (hx.trans hy.symm) hne
  have hright : Function.RightInverse fromQuad toQuad := by
    rintro ⟨u, aux, w₁, w₂⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext a j
      simp [toQuad, fromQuad, OMA.S_mo_392146.selected]
    · ext a j
      simp [toQuad, fromQuad]
    · ext b j
      have hne := heR_inr b
      cases hx : x (eR.symm (Sum.inr b)) <;>
        simp [toQuad, fromQuad, OMA.S_mo_392146.selected, hx]
    · ext b j
      have hne := heR_inr b
      cases hx : x (eR.symm (Sum.inr b)) <;> cases hy : y (eR.symm (Sum.inr b))
      · exact absurd (hx.trans hy.symm) hne
      · simp [toQuad, fromQuad, OMA.S_mo_392146.selected, hx, hy]
      · simp [toQuad, fromQuad, OMA.S_mo_392146.selected, hx, hy]
      · exact absurd (hx.trans hy.symm) hne
  let qEquiv : OMA.S_mo_392146.Input p n ≃
      (Fin m → V) × (Fin m → V) × (Fin r → V) × (Fin r → V) :=
    ⟨toQuad, fromQuad, hleft, hright⟩
  have hdet_x_iff : ∀ D : OMA.S_mo_392146.Input p n,
      (OMA.S_mo_392146.selected D x).det ≠ 0 ↔
        (LinearIndependent (ZMod p) (toQuad D).1 ∧
          LinearIndependent (ZMod p) (toQuad D).2.2.1 ∧
          Disjoint (Submodule.span (ZMod p) (Set.range (toQuad D).2.2.1))
            (Submodule.span (ZMod p) (Set.range (toQuad D).1))) := by
    intro D
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit, ← linearIndependent_sum_elim_iff]
    have hcomp : Sum.elim (toQuad D).1 (toQuad D).2.2.1 =
        (OMA.S_mo_392146.selected D x).row ∘ eR.symm := by
      ext s j
      cases s <;> rfl
    rw [hcomp]
    exact (linearIndependent_equiv eR.symm).symm
  have hdet_y_iff : ∀ D : OMA.S_mo_392146.Input p n,
      (OMA.S_mo_392146.selected D y).det ≠ 0 ↔
        (LinearIndependent (ZMod p) (toQuad D).1 ∧
          LinearIndependent (ZMod p) (toQuad D).2.2.2 ∧
          Disjoint (Submodule.span (ZMod p) (Set.range (toQuad D).2.2.2))
            (Submodule.span (ZMod p) (Set.range (toQuad D).1))) := by
    intro D
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit, ← linearIndependent_sum_elim_iff]
    have hcomp : Sum.elim (toQuad D).1 (toQuad D).2.2.2 =
        (OMA.S_mo_392146.selected D y).row ∘ eR.symm := by
      ext s j
      cases s with
      | inl a =>
        simp only [Sum.elim_inl, Function.comp_apply, Matrix.row_apply, toQuad,
          OMA.S_mo_392146.selected, heR_inl a]
      | inr b => rfl
    rw [hcomp]
    exact (linearIndependent_equiv eR.symm).symm
  let goodExt (u : Fin m → V) (w : Fin r → V) : Prop :=
    LinearIndependent (ZMod p) w ∧
      Disjoint (Submodule.span (ZMod p) (Set.range w))
        (Submodule.span (ZMod p) (Set.range u))
  set badSet := Finset.univ.filter fun q : (Fin m → V) × (Fin m → V) × (Fin r → V) × (Fin r → V) =>
    (¬ (LinearIndependent (ZMod p) q.1 ∧ goodExt q.1 q.2.2.1)) ∧
    (¬ (LinearIndependent (ZMod p) q.1 ∧ goodExt q.1 q.2.2.2))
  have hcard_pair :
      (Finset.univ.filter fun D : OMA.S_mo_392146.Input p n =>
        (OMA.S_mo_392146.selected D x).det = 0 ∧
        (OMA.S_mo_392146.selected D y).det = 0).card = badSet.card := by
    refine Finset.card_bij (fun D _ => qEquiv D) ?_ ?_ ?_
    · intro D hD
      rw [Finset.mem_filter] at hD
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro h
        exact ((hdet_x_iff D).mpr ⟨h.1, h.2.1, h.2.2⟩) hD.2.1
      · intro h
        exact ((hdet_y_iff D).mpr ⟨h.1, h.2.1, h.2.2⟩) hD.2.2
    · intro D₁ _ D₂ _ heq; exact qEquiv.injective heq
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨qEquiv.symm q, ?_, qEquiv.apply_symm_apply q⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_contra hne
        have h := (hdet_x_iff (qEquiv.symm q)).mp hne
        have hq' : toQuad (qEquiv.symm q) = q := qEquiv.apply_symm_apply q
        rw [hq'] at h
        exact hq.2.1 ⟨h.1, h.2.1, h.2.2⟩
      · by_contra hne
        have h := (hdet_y_iff (qEquiv.symm q)).mp hne
        have hq' : toQuad (qEquiv.symm q) = q := qEquiv.apply_symm_apply q
        rw [hq'] at h
        exact hq.2.2 ⟨h.1, h.2.1, h.2.2⟩
  -- Count `badSet` by fibers over `u : Fin m → V`
  set U_ind := Finset.univ.filter fun u : Fin m → V => LinearIndependent (ZMod p) u
  set U_dep := Finset.univ.filter fun u : Fin m → V => ¬ LinearIndependent (ZMod p) u
  set N_ind : ℕ := ∏ j ∈ Finset.range m, (p ^ k - p ^ j)
  set N_ext : ℕ := ∏ j ∈ Finset.range r, (p ^ k - p ^ (m + j))
  have hU_ind_card : U_ind.card = N_ind := by
    have heq : U_ind = Finset.univ.filter fun u : Fin m → V =>
        LinearIndependent (ZMod p) u ∧
        Disjoint (Submodule.span (ZMod p) (Set.range u)) ⊥ := by
      ext u; simp [U_ind]
    rw [heq, card_linearIndependent_disjoint_span m ⊥]
    simp only [N_ind, finrank_bot, zero_add]
  have hU_tot : U_ind.card + U_dep.card = (p ^ k) ^ m := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → V))) (p := fun u => LinearIndependent (ZMod p) u)
    simpa only [U_ind, U_dep, V, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] using h
  have hcard_V_m : (Finset.univ : Finset (Fin m → V)).card = (p ^ k) ^ m := by
    simp [V, ZMod.card]
  have hcard_V_r : (Finset.univ : Finset (Fin r → V)).card = (p ^ k) ^ r := by
    simp [V, ZMod.card]
  have hbad_fiber :
      badSet.card =
        U_dep.card * ((p ^ k) ^ m * ((p ^ k) ^ r * (p ^ k) ^ r)) +
        U_ind.card * ((p ^ k) ^ m * (((p ^ k) ^ r - N_ext) * ((p ^ k) ^ r - N_ext))) := by
    let fib : (Fin m → V) → Finset ((Fin m → V) × (Fin r → V) × (Fin r → V)) := fun u =>
      Finset.univ.filter fun t =>
        (¬ (LinearIndependent (ZMod p) u ∧ goodExt u t.2.1)) ∧
        (¬ (LinearIndependent (ZMod p) u ∧ goodExt u t.2.2))
    have hsig : badSet.card = ((Finset.univ : Finset (Fin m → V)).sigma fib).card := by
      refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq
        rw [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hq.2⟩
      · rintro ⟨u₁, t₁⟩ _ ⟨u₂, t₂⟩ _ heq
        have h1 : u₁ = u₂ := congrArg Sigma.fst heq
        have h2 : t₁ = t₂ := by
          have := congrArg Sigma.snd heq
          simpa using this
        rw [h1, h2]
      · rintro ⟨u, t⟩ hut
        rw [Finset.mem_sigma, Finset.mem_filter] at hut
        exact ⟨(u, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hut.2.2⟩, rfl⟩
    rw [hsig, Finset.card_sigma,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin m → V => ¬ LinearIndependent (ZMod p) u)]
    have hdep_sum :
        ∑ u ∈ U_dep, (fib u).card =
          U_dep.card * ((p ^ k) ^ m * ((p ^ k) ^ r * (p ^ k) ^ r)) := by
      have hconst : ∀ u ∈ U_dep, (fib u).card = (p ^ k) ^ m * ((p ^ k) ^ r * (p ^ k) ^ r) := by
        intro u hu
        have hnot : ¬ LinearIndependent (ZMod p) u := (Finset.mem_filter.mp hu).2
        have hfib_univ : fib u = Finset.univ := by
          ext t
          simp [fib, hnot]
        have hcm : Fintype.card (Fin m → V) = (p ^ k) ^ m := by
          rw [← Finset.card_univ, hcard_V_m]
        have hcr : Fintype.card (Fin r → V) = (p ^ k) ^ r := by
          rw [← Finset.card_univ, hcard_V_r]
        rw [hfib_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, hcm, hcr]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hind_sum :
        ∑ u ∈ Finset.univ.filter (fun u : Fin m → V => ¬ ¬ LinearIndependent (ZMod p) u), (fib u).card =
          U_ind.card * ((p ^ k) ^ m * (((p ^ k) ^ r - N_ext) * ((p ^ k) ^ r - N_ext))) := by
      have hfilt : Finset.univ.filter (fun u : Fin m → V => ¬ ¬ LinearIndependent (ZMod p) u) = U_ind := by
        ext u; simp [U_ind]
      rw [hfilt]
      have hconst : ∀ u ∈ U_ind,
          (fib u).card = (p ^ k) ^ m * (((p ^ k) ^ r - N_ext) * ((p ^ k) ^ r - N_ext)) := by
        intro u hu
        have hli : LinearIndependent (ZMod p) u := (Finset.mem_filter.mp hu).2
        set B_ext := Finset.univ.filter fun w : Fin r → V => ¬ goodExt u w
        have hfib_prod : fib u = Finset.univ ×ˢ (B_ext ×ˢ B_ext) := by
          ext ⟨aux, w₁, w₂⟩
          simp [fib, B_ext, hli]
        have hB_card : B_ext.card = (p ^ k) ^ r - N_ext := by
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin r → V))) (p := fun w => goodExt u w)
          have hgood_card : (Finset.univ.filter fun w : Fin r → V => goodExt u w).card = N_ext := by
            rw [card_linearIndependent_disjoint_span r (Submodule.span (ZMod p) (Set.range u))]
            have hfr : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range u)) = m := by
              rw [finrank_span_eq_card hli, Fintype.card_fin]
            rw [hfr]
          rw [hgood_card, hcard_V_r] at htot
          change N_ext + B_ext.card = (p ^ k) ^ r at htot
          omega
        rw [hfib_prod, Finset.card_product, Finset.card_product, hcard_V_m, hB_card]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [hdep_sum, hind_sum]
  have hcard_in : Fintype.card (OMA.S_mo_392146.Input p n) =
      (p ^ k) ^ m * ((p ^ k) ^ m * ((p ^ k) ^ r * (p ^ k) ^ r)) := by
    have h1 : Fintype.card (OMA.S_mo_392146.Input p n) = (p ^ k) ^ k * (p ^ k) ^ k :=
      card_input p n
    rw [h1, ← hmr, pow_add]
    ring
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hN_ind_le : N_ind ≤ (p ^ k) ^ m := by
    rw [← hU_ind_card]; exact Finset.card_le_univ _ |>.trans_eq hcard_V_m
  have hN_ext_le : N_ext ≤ (p ^ k) ^ r := by
    calc N_ext = ∏ j ∈ Finset.range r, (p ^ k - p ^ (m + j)) := rfl
      _ ≤ ∏ _j ∈ Finset.range r, (p ^ k) := Finset.prod_le_prod' fun _ _ => Nat.sub_le _ _
      _ = (p ^ k) ^ r := by rw [Finset.prod_const, Finset.card_range]
  have hu_cast : (N_ind : ℝ) / ((p : ℝ) ^ k) ^ m = tailProd p k 0 m := by
    have h := cast_prod_sub_div (p := p) (k := k) (m := 0) (r := m) (by omega)
    simpa only [zero_add] using h
  have hs_cast : (N_ext : ℝ) / ((p : ℝ) ^ k) ^ r = tailProd p k m k := by
    have h := cast_prod_sub_div (p := p) (k := k) (m := m) (r := r) (by omega)
    rwa [hmr] at h
  have hdep_cast : (U_dep.card : ℝ) / ((p : ℝ) ^ k) ^ m = 1 - tailProd p k 0 m := by
    have hdep_eq : U_dep.card = (p ^ k) ^ m - N_ind := by omega
    rw [hdep_eq, Nat.cast_sub hN_ind_le, Nat.cast_pow, Nat.cast_pow, sub_div,
      div_self (by positivity : ((p : ℝ) ^ k) ^ m ≠ 0), hu_cast]
  have hbe_cast : (((p ^ k) ^ r - N_ext : ℕ) : ℝ) / ((p : ℝ) ^ k) ^ r = 1 - tailProd p k m k := by
    rw [Nat.cast_sub hN_ext_le, Nat.cast_pow, Nat.cast_pow, sub_div,
      div_self (by positivity : ((p : ℝ) ^ k) ^ r ≠ 0), hs_cast]
  rw [hcard_pair, hbad_fiber, hcard_in, hU_ind_card]
  push_cast
  have hden_m : ((p : ℝ) ^ k) ^ m ≠ 0 := by positivity
  have hden_r : ((p : ℝ) ^ k) ^ r ≠ 0 := by positivity
  rw [add_div]
  have hterm1 :
      (U_dep.card : ℝ) * (((p : ℝ) ^ k) ^ m * (((p : ℝ) ^ k) ^ r * ((p : ℝ) ^ k) ^ r)) /
        (((p : ℝ) ^ k) ^ m * (((p : ℝ) ^ k) ^ m * (((p : ℝ) ^ k) ^ r * ((p : ℝ) ^ k) ^ r))) =
      1 - tailProd p k 0 m := by
    rw [← hdep_cast]
    field_simp [hden_m, hden_r]
  have hterm2 :
      (N_ind : ℝ) * (((p : ℝ) ^ k) ^ m *
          (((((p ^ k) ^ r - N_ext : ℕ) : ℝ)) * ((((p ^ k) ^ r - N_ext : ℕ) : ℝ)))) /
        (((p : ℝ) ^ k) ^ m * (((p : ℝ) ^ k) ^ m * (((p : ℝ) ^ k) ^ r * ((p : ℝ) ^ k) ^ r))) =
      tailProd p k 0 m * (1 - tailProd p k m k) ^ 2 := by
    rw [← hu_cast, ← hbe_cast]
    field_simp [hden_m, hden_r]
  rw [hterm1, hterm2]

/-! ### Section 3: Product bounds and Paley–Zygmund inequality -/

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hai := ha i (Finset.mem_insert_self i s)
    have ih' := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hprod_nonneg : 0 ≤ ∏ j ∈ s, (1 - a j) :=
      Finset.prod_nonneg fun j hj => sub_nonneg.mpr (ha j (Finset.mem_insert_of_mem hj)).2
    have hprod_le_one : ∏ j ∈ s, (1 - a j) ≤ 1 :=
      Finset.prod_le_one (fun j hj => sub_nonneg.mpr (ha j (Finset.mem_insert_of_mem hj)).2)
        (fun j hj => sub_le_self 1 (ha j (Finset.mem_insert_of_mem hj)).1)
    nlinarith

private lemma tailProd_bounds {p k a b : ℕ} [Fact p.Prime] (hb : b ≤ k) :
    0 ≤ tailProd p k a b ∧ tailProd p k a b ≤ 1 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le
  have hmem : ∀ j ∈ Finset.Ico a b, 0 ≤ (p : ℝ) ^ j / (p : ℝ) ^ k ∧
      (p : ℝ) ^ j / (p : ℝ) ^ k ≤ 1 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    refine ⟨by positivity, (div_le_one (pow_pos hp0 k)).mpr (pow_le_pow_right₀ hp1 (by omega))⟩
  refine ⟨Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hmem j hj).2,
    Finset.prod_le_one (fun j hj => sub_nonneg.mpr (hmem j hj).2)
      (fun j hj => sub_le_self 1 (hmem j hj).1)⟩

private lemma one_sub_tailProd_le {p k m : ℕ} [Fact p.Prime] (hm : m < k) :
    1 - tailProd p k 0 m ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [tailProd_zero_eq_prod_range]
  have h1 : 1 - ∏ j ∈ Finset.range m, (1 - (p : ℝ) ^ j / (p : ℝ) ^ k) ≤
      ∑ j ∈ Finset.range m, (p : ℝ) ^ j / (p : ℝ) ^ k := by
    refine one_sub_prod_le_sum _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact ⟨by positivity, (div_le_one (pow_pos hp0 k)).mpr (pow_le_pow_right₀ (by linarith) (by omega))⟩
  have hgeom : (∑ j ∈ Finset.range m, (p : ℝ) ^ j) * ((p : ℝ) - 1) = (p : ℝ) ^ m - 1 :=
    geom_sum_mul (p : ℝ) m
  have hpm_le : (p : ℝ) ^ m ≤ (p : ℝ) ^ (k - 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hsum_le : ∑ j ∈ Finset.range m, (p : ℝ) ^ j ≤ (p : ℝ) ^ (k - 1) / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1, hgeom]
    linarith
  have hpk : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ']
  calc
    1 - ∏ j ∈ Finset.range m, (1 - (p : ℝ) ^ j / (p : ℝ) ^ k)
        ≤ ∑ j ∈ Finset.range m, (p : ℝ) ^ j / (p : ℝ) ^ k := h1
    _ = (∑ j ∈ Finset.range m, (p : ℝ) ^ j) / (p : ℝ) ^ k := (Finset.sum_div _ _ _).symm
    _ ≤ ((p : ℝ) ^ (k - 1) / ((p : ℝ) - 1)) / (p : ℝ) ^ k :=
        div_le_div_of_nonneg_right hsum_le (pow_nonneg hp0.le k)
    _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [hpk]
        have hpk1 : (p : ℝ) ^ (k - 1) ≠ 0 := (pow_pos hp0 (k - 1)).ne'
        field_simp [hp0.ne', hp1.ne', hpk1]

private lemma inv_p_le_one_sub_tailProd {p n : ℕ} [Fact p.Prime] :
    1 / (p : ℝ) ≤ 1 - tailProd p (n + 1) 0 (n + 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hsplit : tailProd p (n + 1) 0 (n + 1) =
      tailProd p (n + 1) 0 n * tailProd p (n + 1) n (n + 1) := by
    simpa [tailProd] using (Finset.prod_Ico_consecutive
      (fun j => 1 - (p : ℝ) ^ j / (p : ℝ) ^ (n + 1)) (Nat.zero_le n) (Nat.le_succ n)).symm
  have hlast : tailProd p (n + 1) n (n + 1) = 1 - 1 / (p : ℝ) := by
    simp only [tailProd, Nat.Ico_succ_singleton, Finset.prod_singleton, pow_succ]
    have hpn : (p : ℝ) ^ n ≠ 0 := (pow_pos hp0 n).ne'
    field_simp [hp0.ne', hpn]
  have hb0 := tailProd_bounds (p := p) (k := n + 1) (a := 0) (b := n) (Nat.le_succ n)
  have h1p_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one hp0]; linarith
  rw [hsplit, hlast]
  have : tailProd p (n + 1) 0 n * (1 - 1 / (p : ℝ)) ≤ 1 * (1 - 1 / (p : ℝ)) :=
    mul_le_mul_of_nonneg_right hb0.2 h1p_nonneg
  linarith

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have : ∀ j, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

end MO392146

theorem OMA.solution : type_of% @OMA.S_mo_392146.main := by
  intro p n hp hp_le
  constructor
  · have hcard : (Finset.univ : Finset (OMA.S_mo_392146.Assignment n)).card = 2 ^ (n + 1) := by
      simp [OMA.S_mo_392146.Assignment]
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hp_le)
    exact ⟨S, hScard⟩
  · intro S hScard
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.out.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    set N : ℝ := (Fintype.card (OMA.S_mo_392146.Input p n) : ℝ)
    have hNpos : 0 < N := by
      have : 0 < Fintype.card (OMA.S_mo_392146.Input p n) := by
        rw [MO392146.card_input]
        have := hp.out.pos
        positivity
      exact Nat.cast_pos.mpr this
    set q : ℝ := 1 - MO392146.tailProd p (n + 1) 0 (n + 1)
    have hqb := MO392146.tailProd_bounds (p := p) (k := n + 1) (a := 0) (b := n + 1) le_rfl
    have hq_nonneg : 0 ≤ q := sub_nonneg.mpr hqb.2
    have hq_le_one : q ≤ 1 := sub_le_self 1 hqb.1
    have hq_ge : 1 / (p : ℝ) ≤ q := MO392146.inv_p_le_one_sub_tailProd
    have hpq_ge : 1 ≤ (p : ℝ) * q := by
      have := mul_le_mul_of_nonneg_left hq_ge hp0.le
      rwa [mul_one_div_cancel hp0.ne'] at this
    set W : Finset (OMA.S_mo_392146.Input p n) :=
      Finset.univ.filter fun D => ∃ x ∈ S, (OMA.S_mo_392146.selected D x).det = 0
    let Z : OMA.S_mo_392146.Input p n → ℝ := fun D =>
      ∑ x ∈ S, if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0
    have hsucc_eq : OMA.S_mo_392146.success (p := p) S = (W.card : ℝ) / N := by
      unfold OMA.S_mo_392146.success
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hZ_zero : ∀ D : OMA.S_mo_392146.Input p n, D ∉ W → Z D = 0 := by
      intro D hD
      rw [Finset.mem_filter] at hD
      push Not at hD
      have hne := hD (Finset.mem_univ D)
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [if_neg (hne x hx)]
    have hEZ : (∑ D : OMA.S_mo_392146.Input p n, Z D) / N = (p : ℝ) * q := by
      have hswap : ∑ D : OMA.S_mo_392146.Input p n, Z D =
          ∑ x ∈ S, ∑ D : OMA.S_mo_392146.Input p n,
            if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0 :=
        Finset.sum_comm
      rw [hswap, Finset.sum_div]
      have hterm : ∀ x ∈ S,
          (∑ D : OMA.S_mo_392146.Input p n,
            if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) / N = q := by
        intro x _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact MO392146.prob_singular_single x
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hScard]
    have hpair_bound : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        (∑ D : OMA.S_mo_392146.Input p n,
          (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
          (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0)) / N ≤
        q ^ 2 + (1 - q) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro x _ y _ hxy
      have hprod_ind :
          (∑ D : OMA.S_mo_392146.Input p n,
            (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
            (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0)) =
          ((Finset.univ.filter fun D : OMA.S_mo_392146.Input p n =>
            (OMA.S_mo_392146.selected D x).det = 0 ∧
            (OMA.S_mo_392146.selected D y).det = 0).card : ℝ) := by
        have h1 : ∀ D : OMA.S_mo_392146.Input p n,
            (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
            (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0) =
            if (OMA.S_mo_392146.selected D x).det = 0 ∧
              (OMA.S_mo_392146.selected D y).det = 0 then 1 else 0 := by
          intro D; split_ifs <;> simp_all
        simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hprod_ind]
      obtain ⟨m, hm, heq⟩ := MO392146.prob_singular_pair (p := p) hxy
      rw [heq]
      set u := MO392146.tailProd p (n + 1) 0 m
      set s := MO392146.tailProd p (n + 1) m (n + 1)
      have hus : u * s = 1 - q := by
        simp only [u, s, q, sub_sub_cancel]
        exact Finset.prod_Ico_consecutive
          (fun j => 1 - (p : ℝ) ^ j / (p : ℝ) ^ (n + 1)) (Nat.zero_le m) (Nat.le_of_lt hm)
      have hsb := MO392146.tailProd_bounds (p := p) (k := n + 1) (a := m) (b := n + 1) le_rfl
      have h1u : 1 - u ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := MO392146.one_sub_tailProd_le hm
      have halg : (1 - u) + u * (1 - s) ^ 2 = q ^ 2 + (1 - q) * s * (1 - u) := by
        have : u * s = 1 - q := hus
        nlinarith [sq (1 - q - s), this]
      rw [halg]
      have h1q_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq_le_one
      have h1u_nonneg : 0 ≤ 1 - u :=
        sub_nonneg.mpr (MO392146.tailProd_bounds (p := p) (k := n + 1) (a := 0) (b := m) (Nat.le_of_lt hm)).2
      have hstep1 : (1 - q) * s * (1 - u) ≤ (1 - q) * 1 * (1 - u) := by
        have := mul_le_mul_of_nonneg_left hsb.2 h1q_nonneg
        exact mul_le_mul_of_nonneg_right this h1u_nonneg
      have hstep2 : (1 - q) * 1 * (1 - u) ≤ (1 - q) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [mul_one, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left h1u h1q_nonneg
      linarith
    have hEZ2 : (∑ D : OMA.S_mo_392146.Input p n, (Z D) ^ 2) / N ≤
        ((p : ℝ) * q) ^ 2 + ((p : ℝ) * q + 1) * (1 - q) := by
      have hexp : ∑ D : OMA.S_mo_392146.Input p n, (Z D) ^ 2 =
          ∑ x ∈ S, ∑ y ∈ S, ∑ D : OMA.S_mo_392146.Input p n,
            (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
            (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0) := by
        calc
          ∑ D : OMA.S_mo_392146.Input p n, (Z D) ^ 2
              = ∑ D : OMA.S_mo_392146.Input p n, ∑ x ∈ S, ∑ y ∈ S,
                  (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
                  (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun D _ => ?_
                simp only [Z, sq, Finset.sum_mul_sum]
          _ = ∑ x ∈ S, ∑ D : OMA.S_mo_392146.Input p n, ∑ y ∈ S,
                (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
                (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0) :=
                Finset.sum_comm
          _ = ∑ x ∈ S, ∑ y ∈ S, ∑ D : OMA.S_mo_392146.Input p n,
                (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
                (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [hexp, Finset.sum_div]
      have hinner : ∀ x ∈ S,
          (∑ y ∈ S, ∑ D : OMA.S_mo_392146.Input p n,
            (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
            (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0)) / N ≤
          q + ((p : ℝ) - 1) * (q ^ 2 + (1 - q) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro x hx
        rw [Finset.sum_div, ← Finset.add_sum_erase _ _ hx]
        have hdiag :
            (∑ D : OMA.S_mo_392146.Input p n,
              (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
              (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0)) / N = q := by
          have h1 : ∀ D : OMA.S_mo_392146.Input p n,
              (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
              (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) =
              if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0 := by
            intro D; split_ifs <;> ring
          simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact MO392146.prob_singular_single x
        have hoff :
            ∑ y ∈ S.erase x,
              (∑ D : OMA.S_mo_392146.Input p n,
                (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
                (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0)) / N ≤
              ((p : ℝ) - 1) * (q ^ 2 + (1 - q) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          calc
            ∑ y ∈ S.erase x,
                (∑ D : OMA.S_mo_392146.Input p n,
                  (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
                  (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0)) / N
                ≤ ∑ _y ∈ S.erase x, (q ^ 2 + (1 - q) / ((p : ℝ) * ((p : ℝ) - 1))) := by
                  refine Finset.sum_le_sum fun y hy => ?_
                  exact hpair_bound x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
            _ = ((S.erase x).card : ℝ) * (q ^ 2 + (1 - q) / ((p : ℝ) * ((p : ℝ) - 1))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((p : ℝ) - 1) * (q ^ 2 + (1 - q) / ((p : ℝ) * ((p : ℝ) - 1))) := by
                  rw [Finset.card_erase_of_mem hx, hScard, Nat.cast_sub hp.out.one_le, Nat.cast_one]
        linarith
      calc
        ∑ x ∈ S,
            (∑ y ∈ S, ∑ D : OMA.S_mo_392146.Input p n,
              (if (OMA.S_mo_392146.selected D x).det = 0 then (1 : ℝ) else 0) *
              (if (OMA.S_mo_392146.selected D y).det = 0 then (1 : ℝ) else 0)) / N
            ≤ ∑ _x ∈ S, (q + ((p : ℝ) - 1) * (q ^ 2 + (1 - q) / ((p : ℝ) * ((p : ℝ) - 1)))) :=
              Finset.sum_le_sum hinner
        _ = (p : ℝ) * (q + ((p : ℝ) - 1) * (q ^ 2 + (1 - q) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
              rw [Finset.sum_const, nsmul_eq_mul, hScard]
        _ = ((p : ℝ) * q) ^ 2 + ((p : ℝ) * q + 1) * (1 - q) := by
              field_simp [hp0.ne', hp1.ne']
              ring
    have hsum_W : ∑ D ∈ W, Z D = ∑ D : OMA.S_mo_392146.Input p n, Z D := by
      refine Finset.sum_subset (Finset.subset_univ W) fun D _ hD => hZ_zero D hD
    have hsum_sq_W : ∑ D ∈ W, (Z D) ^ 2 = ∑ D : OMA.S_mo_392146.Input p n, (Z D) ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ W) fun D _ hD => by rw [hZ_zero D hD, zero_pow two_ne_zero]
    have hcs := MO392146.sq_sum_le_card_mul_sum_sq W Z
    rw [hsum_W, hsum_sq_W] at hcs
    have hEZ_mul : ∑ D : OMA.S_mo_392146.Input p n, Z D = N * ((p : ℝ) * q) := by
      rw [← hEZ, mul_div_cancel₀ _ hNpos.ne']
    have hEZ2_mul : ∑ D : OMA.S_mo_392146.Input p n, (Z D) ^ 2 ≤
        N * (((p : ℝ) * q) ^ 2 + ((p : ℝ) * q + 1) * (1 - q)) := by
      have := mul_le_mul_of_nonneg_left hEZ2 hNpos.le
      rwa [mul_div_cancel₀ _ hNpos.ne'] at this
    have hkey : ((p : ℝ) * q) ^ 2 + ((p : ℝ) * q + 1) * (1 - q) ≤ 3 * ((p : ℝ) * q) ^ 2 := by
      nlinarith
    have hW_ge : N / 3 ≤ (W.card : ℝ) := by
      have h1 : (N * ((p : ℝ) * q)) ^ 2 ≤ (W.card : ℝ) * (N * (3 * ((p : ℝ) * q) ^ 2)) := by
        calc
          (N * ((p : ℝ) * q)) ^ 2 = (∑ D : OMA.S_mo_392146.Input p n, Z D) ^ 2 := by rw [hEZ_mul]
          _ ≤ (W.card : ℝ) * ∑ D : OMA.S_mo_392146.Input p n, (Z D) ^ 2 := hcs
          _ ≤ (W.card : ℝ) * (N * (((p : ℝ) * q) ^ 2 + ((p : ℝ) * q + 1) * (1 - q))) :=
              mul_le_mul_of_nonneg_left hEZ2_mul (Nat.cast_nonneg _)
          _ ≤ (W.card : ℝ) * (N * (3 * ((p : ℝ) * q) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkey hNpos.le) (Nat.cast_nonneg _)
      have hpos_fac : 0 < N * ((p : ℝ) * q) ^ 2 := by positivity
      have h2 : N * (N * ((p : ℝ) * q) ^ 2) ≤ (3 * (W.card : ℝ)) * (N * ((p : ℝ) * q) ^ 2) := by
        linarith
      have h3 : N ≤ 3 * (W.card : ℝ) := le_of_mul_le_mul_right h2 hpos_fac
      linarith
    rw [hsucc_eq, le_div_iff₀ hNpos]
    linarith
