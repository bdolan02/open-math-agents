import OMAReductions.R_wp_crossing_number_R1

/-!
Proof of hypothesis `H2` of reduction `wp-crossing-number.R1`:
every finite planar point set `A` in general position minimizing `rectCross` has its convex hull
spanned by at most three of its points (`∃ T ⊆ A, T.card ≤ 3 ∧ (A : Set P) ⊆ convexHull ℝ T`).

Proof strategy (discrete two-jump algebraic realization of Aichholzer–Orden–Ramos–Salazar 2006 /
Aichholzer–García–Orden–Ramos 2006, Theorem 4):
1. Reuse the `H1` double-counting identity `2 * rectCross A + score A = 6 * A.card.choose 4`
   and 4-point convex-position characterization `convex_four_iff_split22`.
2. For any extreme point `p ∈ A` (with outward supporting vector `u`, `dot u (x - p) < 0` on
   `A.erase p`), the angular coordinate `ang p u x = dot (perp u) (x - p) / (-dot u (x - p))`
   strictly linearly orders `A.erase p`, making the row and column contributions of `p` to
   `score A` identically equal to `(A.card - 1).choose 3`.
3. Single-Jump Lemma: moving an extreme point `p` outward to `p' = p + t • v` (`t > 0`) along a
   halving ray direction `v` keeps `p'` extreme (cancelling the row/column contributions of `p`)
   and strictly increases `score` (hence strictly decreases `rectCross`) on every line `xy`
   (`x, y ∈ A.erase p`) crossed between `p` and `p'`, proved purely algebraically by a 2×2
   Cramer sign identity.
4. If no `T ⊆ A` of card `≤ 3` spans `convexHull ℝ A`, a minimal hull-spanning `S ⊆ A` has
   `S.card ≥ 4`; every `x ∈ S` has a strict supporting vector (`geometric_hahn_banach_closed_point`
   + `convexHull_insert`), and any 4 points of `S` form a convex quadrilateral (`convex_four_iff_split22`)
   whose diagonal gives two non-consecutive extreme points `p, q ∈ S`.
5. Choose outward halving rays `v_p, v_q` at `p, q` whose tails enter the heavier side `H⁺` of
   line `pq`. Counting regions forces the tails to cross in `H⁺` (`det(w_p, w_q) > 0`). Rescaling
   so `p' = p + M • v_p` and `q' = q + M • v_q` lie on a line parallel to `pq` beyond all of `A`
   (avoiding finitely many collinearity values of `M`), Jump 1 (`A → A₁`) either already decreases
   `rectCross` or preserves all line orientations of `A.erase p` (hence preserves `u_q` and `v_q`
   at `q`), in which case Jump 2 (`A₁ → A₂`) flips the line through `p'` and `r₀ ∈ H⁻` and strictly
   decreases `rectCross`, contradicting minimality of `A`.

Credit: `@bdolan02`.
Sources: O. Aichholzer, D. Orden, P. A. Ramos, G. Salazar (EuroCG 2006, Lemmas 1–3, Theorems 5–6);
O. Aichholzer, J. García, D. Orden, P. A. Ramos (arXiv:math/0608610, Theorem 4);
parent reduction `wp-crossing-number.R1` by `@perturbedmuffin`; statement `OMA.S_wp_crossing_number`
by `@Dugongue`; four-point sign and `H1` lemmas adapted from `@bdolan02`'s `wp-crossing-number.R1.H1`.
-/

-- Step wp-crossing-number.R1.H2: hypothesis H2 of reduction wp-crossing-number.R1
-- Credit: @bdolan02

open OMA.S_wp_crossing_number

namespace WP_Crossing_H2

/-! ### Part 1: Constructive `Fin 4` / `Bool` lemmas (from `H1`) -/

private def permOdd4 (i j k l : Fin 4) : Bool :=
  let inv (a b : Fin 4) : Nat := if b < a then 1 else 0
  ((inv i j + inv i k + inv i l + inv j k + inv j l + inv k l) % 2) == 1

private def validBoolQuad (s : Fin 4 → Bool) (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  let i := t.1
  let j := t.2.1
  let k := t.2.2.1
  let l := t.2.2.2
  (i != j) && (i != k) && (i != l) && (j != k) && (j != l) && (k != l) &&
    if permOdd4 i j k l then s k && s l else (!s k) && (!s l)

private def isSplit22 (s : Fin 4 → Bool) : Bool :=
  ((if s 0 then 1 else 0) + (if s 1 then 1 else 0) +
    (if s 2 then 1 else 0) + (if s 3 then 1 else 0)) == 2

private def boolVec4 (b0 b1 b2 b3 : Bool) : Fin 4 → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3

private lemma permOdd4_swap : ∀ i j k l : Fin 4,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    permOdd4 i j l k = !permOdd4 i j k l := by
  have h : ∀ i j k l : Fin 4,
      (!((i != j) && (i != k) && (i != l) && (j != k) && (j != l) && (k != l)) ||
        (permOdd4 i j l k == !permOdd4 i j k l)) = true := by
    decide
  intro i j k l hij hik hil hjk hjl hkl
  have hi := h i j k l
  rw [bne_iff_ne.mpr hij, bne_iff_ne.mpr hik, bne_iff_ne.mpr hil,
    bne_iff_ne.mpr hjk, bne_iff_ne.mpr hjl, bne_iff_ne.mpr hkl] at hi
  simpa using hi

private lemma bool_quad_count_aux : ∀ b0 b1 b2 b3 : Bool,
    ¬ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true) →
    ¬ (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false) →
    2 * (if isSplit22 (boolVec4 b0 b1 b2 b3) then 1 else 0) +
      (Finset.univ.filter (fun t => validBoolQuad (boolVec4 b0 b1 b2 b3) t = true)).card = 6 := by
  decide

private lemma bool_split22_iff_aux : ∀ b0 b1 b2 b3 : Bool,
    ¬ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true) →
    ¬ (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false) →
    ((¬ (b1 ≠ b0 ∧ b2 ≠ b0 ∧ b3 ≠ b0) ∧
      ¬ (b0 ≠ b1 ∧ b2 ≠ b1 ∧ b3 ≠ b1) ∧
      ¬ (b0 ≠ b2 ∧ b1 ≠ b2 ∧ b3 ≠ b2) ∧
      ¬ (b0 ≠ b3 ∧ b1 ≠ b3 ∧ b2 ≠ b3)) ↔
      isSplit22 (boolVec4 b0 b1 b2 b3) = true) := by
  decide

private lemma bool_quad_count (s : Fin 4 → Bool)
    (hnotalltrue : ¬ (s 0 = true ∧ s 1 = true ∧ s 2 = true ∧ s 3 = true))
    (hnotallfalse : ¬ (s 0 = false ∧ s 1 = false ∧ s 2 = false ∧ s 3 = false)) :
    2 * (if isSplit22 s then 1 else 0) +
      (Finset.univ.filter (fun t => validBoolQuad s t = true)).card = 6 := by
  have hseq : s = boolVec4 (s 0) (s 1) (s 2) (s 3) := by
    funext i; match i with | 0 | 1 | 2 | 3 => rfl
  rw [hseq]
  exact bool_quad_count_aux (s 0) (s 1) (s 2) (s 3) hnotalltrue hnotallfalse

private def v4 (a b c d : P) : Fin 4 → P
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private def w4 (a b c d : P) : Fin 4 → ℝ
  | 0 => side b c d
  | 1 => side c a d
  | 2 => side a b d
  | 3 => -side a b c

private lemma side_four_eq_weight (a b c d : P) :
    ∀ i j k l : Fin 4,
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      side (v4 a b c d i) (v4 a b c d j) (v4 a b c d k) =
        if permOdd4 i j k l then w4 a b c d l else -w4 a b c d l := by
  intro i j k l hij hik hil hjk hjl hkl
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    (try contradiction) <;>
    (dsimp only [v4, w4]
     split_ifs with h
     · first | (exfalso; revert h; decide) | (unfold side; ring)
     · first | (exfalso; revert h; decide) | (unfold side; ring))

/-! ### Part 2: `H1` double-counting identity and 4-point convex-position lemma -/

section ClassicalSection
open scoped Classical

private lemma side_self_left (p q : P) : side p p q = 0 := by unfold side; ring
private lemma side_self_mid (p q : P) : side p q p = 0 := by unfold side; ring
private lemma side_self_right (p q : P) : side p q q = 0 := by unfold side; ring

private lemma side_add_smul (p q x y : P) (t₁ t₂ : ℝ) (ht : t₁ + t₂ = 1) :
    side p q (t₁ • x + t₂ • y) = t₁ * side p q x + t₂ * side p q y := by
  unfold side
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hp0 : p 0 = (t₁ + t₂) * p 0 := by rw [ht, one_mul]
  have hp1 : p 1 = (t₁ + t₂) * p 1 := by rw [ht, one_mul]
  calc
    (q 0 - p 0) * (t₁ * x 1 + t₂ * y 1 - p 1) - (q 1 - p 1) * (t₁ * x 0 + t₂ * y 0 - p 0)
        = (q 0 - p 0) * (t₁ * x 1 + t₂ * y 1 - (t₁ + t₂) * p 1) -
            (q 1 - p 1) * (t₁ * x 0 + t₂ * y 0 - (t₁ + t₂) * p 0) := by
          rw [← hp0, ← hp1]
    _ = t₁ * ((q 0 - p 0) * (x 1 - p 1) - (q 1 - p 1) * (x 0 - p 0)) +
          t₂ * ((q 0 - p 0) * (y 1 - p 1) - (q 1 - p 1) * (y 0 - p 0)) := by ring

private lemma collinear_of_side_eq_zero {p q r : P} (hpq : p ≠ q) (h : side p q r = 0) :
    Collinear ℝ ({p, q, r} : Set P) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q - p, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hxp | hxq | hxr
  · exact ⟨0, by simp [hxp]⟩
  · exact ⟨1, by simp [hxq]⟩
  · rw [hxr]
    have hne : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hpq
      ext i
      match i with
      | 0 => linarith [h0.1]
      | 1 => linarith [h0.2]
    unfold side at h
    rcases hne with h0 | h1
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i
      match i with
      | 0 =>
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h0]; ring
      | 1 =>
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h0]; linarith
    · refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      ext i
      match i with
      | 0 =>
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h1]; linarith
      | 1 =>
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h1]; ring

private lemma side_eq_zero_of_collinear {p q r : P} (h : Collinear ℝ ({p, q, r} : Set P)) :
    side p q r = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨tp, htp⟩ := hv p (by simp)
  obtain ⟨tq, htq⟩ := hv q (by simp)
  obtain ⟨tr, htr⟩ := hv r (by simp)
  have hp0 := congrArg (fun x : P => x 0) htp
  have hp1 := congrArg (fun x : P => x 1) htp
  have hq0 := congrArg (fun x : P => x 0) htq
  have hq1 := congrArg (fun x : P => x 1) htq
  have hr0 := congrArg (fun x : P => x 0) htr
  have hr1 := congrArg (fun x : P => x 1) htr
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp0 hp1 hq0 hq1 hr0 hr1
  unfold side
  rw [hp0, hp1, hq0, hq1, hr0, hr1]
  ring

private lemma side_ne_zero_of_gp {A : Finset P} (hA : GeneralPosition A)
    {p q r : P} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : side p q r ≠ 0 := by
  intro h0
  have hsub : ({p, q, r} : Finset P) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({p, q, r} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hqr
    · simp [hpq, hpr]
  have hcol := hA {p, q, r} hsub hcard
  have hset : (({p, q, r} : Finset P) : Set P) = {p, q, r} := by simp
  rw [hset] at hcol
  exact hcol (collinear_of_side_eq_zero hpq h0)

private lemma gp_of_forall_side_ne_zero {A : Finset P}
    (h : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, p ≠ q → p ≠ r → q ≠ r → side p q r ≠ 0) :
    GeneralPosition A := by
  intro T hT hcard hcol
  obtain ⟨a, T₁, ha, rfl, h1⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨b, T₂, hb, rfl, h2⟩ := Finset.card_eq_succ.mp h1
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h2
  have hab : a ≠ b := fun e => ha (by simp [e])
  have hac : a ≠ c := fun e => ha (by simp [e])
  have hbc : b ≠ c := fun e => hb (by simp [e])
  have hset : (({a, b, c} : Finset P) : Set P) = {a, b, c} := by simp
  rw [hset] at hcol
  exact h a (hT (by simp)) b (hT (by simp)) c (hT (by simp)) hab hac hbc
    (side_eq_zero_of_collinear hcol)

private lemma mem_convexHull_side_nonneg {a b c d : P}
    (hd : d ∈ convexHull ℝ ({a, b, c} : Set P)) :
    0 ≤ side b c a * side b c d := by
  let S : Set P := {x : P | 0 ≤ side b c a * side b c x}
  have hconv : Convex ℝ S := by
    intro x hx y hy t₁ t₂ ht₁ ht₂ ht
    show 0 ≤ side b c a * side b c (t₁ • x + t₂ • y)
    rw [side_add_smul b c x y t₁ t₂ ht]
    have hx' : 0 ≤ side b c a * side b c x := hx
    have hy' : 0 ≤ side b c a * side b c y := hy
    nlinarith
  have hsub : ({a, b, c} : Set P) ⊆ S := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxa | hxb | hxc
    · show 0 ≤ side b c a * side b c x; rw [hxa]; exact mul_self_nonneg (side b c a)
    · show 0 ≤ side b c a * side b c x; rw [hxb, side_self_mid, mul_zero]
    · show 0 ≤ side b c a * side b c x; rw [hxc, side_self_right, mul_zero]
  exact convexHull_min hsub hconv hd

private lemma mem_convexHull_of_weights {a b c d : P} {t₀ t₁ t₂ : ℝ}
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsum : t₀ + t₁ + t₂ = 1)
    (heq : t₀ • a + t₁ • b + t₂ • c = d) :
    d ∈ convexHull ℝ ({a, b, c} : Set P) := by
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set P) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set P) := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set P) := subset_convexHull ℝ _ (by simp)
  have h12 : 0 < t₁ + t₂ := by linarith
  have hm : (t₁ / (t₁ + t₂)) • b + (t₂ / (t₁ + t₂)) • c ∈ convexHull ℝ ({a, b, c} : Set P) := by
    refine convex_convexHull ℝ _ hb hc (div_nonneg ht₁.le h12.le) (div_nonneg ht₂.le h12.le) ?_
    field_simp [h12.ne']
  have hd : t₀ • a + (t₁ + t₂) • ((t₁ / (t₁ + t₂)) • b + (t₂ / (t₁ + t₂)) • c) ∈
      convexHull ℝ ({a, b, c} : Set P) :=
    convex_convexHull ℝ _ ha hm ht₀.le h12.le (by linarith)
  convert hd using 1
  rw [← heq]
  ext i
  match i with
  | 0 => simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h12.ne']; ring
  | 1 => simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h12.ne']; ring

private lemma neg_div_pos_of_mul_neg {x y : ℝ} (hy : y ≠ 0) (h : x * y < 0) :
    0 < -(x / y) := by
  rw [← neg_div]
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · exact div_pos_of_neg_of_neg (by nlinarith) hlt
  · exact div_pos (by nlinarith) hgt

private lemma mem_convexHull_triple_iff (p q r u : P)
    (h0 : side q r u ≠ 0) (h1 : side r p u ≠ 0) (h2 : side p q u ≠ 0) (h3 : side p q r ≠ 0) :
    u ∈ convexHull ℝ ({p, q, r} : Set P) ↔
      side q r u * (-side p q r) < 0 ∧
      side r p u * (-side p q r) < 0 ∧
      side p q u * (-side p q r) < 0 := by
  have hw3 : -side p q r ≠ 0 := neg_ne_zero.mpr h3
  have hsum : side q r u + side r p u + side p q u + (-side p q r) = 0 := by unfold side; ring
  have hbary : side q r u • p + side r p u • q + side p q u • r + (-side p q r) • u = 0 := by
    ext i
    match i with
    | 0 => simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; unfold side; ring
    | 1 => simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; unfold side; ring
  constructor
  · intro hu
    have c0 := mem_convexHull_side_nonneg hu
    have c1 := mem_convexHull_side_nonneg (show u ∈ convexHull ℝ ({q, r, p} : Set P) by
      convert hu using 2; ext x; simp; tauto)
    have c2 := mem_convexHull_side_nonneg (show u ∈ convexHull ℝ ({r, p, q} : Set P) by
      convert hu using 2; ext x; simp; tauto)
    have e0 : side q r p * side q r u = -(side q r u * (-side p q r)) := by unfold side; ring
    have e1 : side r p q * side r p u = -(side r p u * (-side p q r)) := by unfold side; ring
    have e2 : side p q r * side p q u = -(side p q u * (-side p q r)) := by unfold side; ring
    rw [e0] at c0; rw [e1] at c1; rw [e2] at c2
    refine ⟨lt_of_le_of_ne (by linarith) (mul_ne_zero h0 hw3),
      lt_of_le_of_ne (by linarith) (mul_ne_zero h1 hw3),
      lt_of_le_of_ne (by linarith) (mul_ne_zero h2 hw3)⟩
  · rintro ⟨m0, m1, m2⟩
    refine mem_convexHull_of_weights
      (neg_div_pos_of_mul_neg hw3 m0)
      (neg_div_pos_of_mul_neg hw3 m1)
      (neg_div_pos_of_mul_neg hw3 m2) ?_ ?_
    · field_simp [hw3]; linarith
    · ext i
      have hbi := congrArg (fun x : P => x i) hbary
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hbi ⊢
      field_simp [hw3]; linarith

private noncomputable def score (A : Finset P) : ℕ :=
  ∑ p ∈ A, ∑ q ∈ A,
    (A.filter (fun r => 0 < side p q r)).card *
      (A.filter (fun r => side p q r < 0)).card

private noncomputable def quads (A : Finset P) : Finset (P × P × P × P) :=
  (A ×ˢ A ×ˢ A ×ˢ A).filter (fun t => 0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0)

private lemma card_quads_eq_score (A : Finset P) : (quads A).card = score A := by
  unfold quads score
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_congr rfl]
  intro p _
  rw [Finset.sum_product, Finset.sum_congr rfl]
  intro q _
  rw [Finset.sum_product, Finset.card_filter, Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : 0 < side p q r <;> by_cases h2 : side p q s < 0 <;> simp [h1, h2]

private lemma quad_pairwise_ne {p q r s : P} (h1 : 0 < side p q r) (h2 : side p q s < 0) :
    p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; rw [side_self_left] at h1; linarith
  · rintro rfl; rw [side_self_mid] at h1; linarith
  · rintro rfl; rw [side_self_mid] at h2; linarith
  · rintro rfl; rw [side_self_right] at h1; linarith
  · rintro rfl; rw [side_self_right] at h2; linarith
  · rintro rfl; linarith

private noncomputable def supp4 (t : P × P × P × P) : Finset P :=
  {t.1, t.2.1, t.2.2.1, t.2.2.2}

private lemma card_supp4_of_mem_quads {A : Finset P} {t : P × P × P × P} (ht : t ∈ quads A) :
    (supp4 t).card = 4 := by
  rcases t with ⟨p, q, r, s⟩
  simp only [quads, Finset.mem_filter] at ht
  obtain ⟨hpq, hpr, hps, hqr, hqs, hrs⟩ := quad_pairwise_ne ht.2.1 ht.2.2
  unfold supp4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using hrs
  · simp [hqr, hqs]
  · simp [hpq, hpr, hps]

private lemma card_quads_eq_sum_powersetCard (A : Finset P) :
    (quads A).card = ∑ T ∈ A.powersetCard 4, (quads T).card := by
  have hmaps : ∀ t ∈ quads A, supp4 t ∈ A.powersetCard 4 := by
    intro t ht
    rw [Finset.mem_powersetCard]
    refine ⟨?_, card_supp4_of_mem_quads ht⟩
    rcases t with ⟨p, q, r, s⟩
    simp only [quads, Finset.mem_filter, Finset.mem_product] at ht
    intro x hx
    simp only [supp4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ht.1.1
    · exact ht.1.2.1
    · exact ht.1.2.2.1
    · exact ht.1.2.2.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powersetCard] at hT
  congr 1
  ext ⟨p, q, r, s⟩
  simp only [Finset.mem_filter, quads, Finset.mem_product]
  constructor
  · rintro ⟨⟨_, hside⟩, hsupp⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hside⟩ <;> · rw [← hsupp]; simp [supp4]
  · rintro ⟨⟨hp, hq, hr, hs⟩, hside⟩
    refine ⟨⟨⟨hT.1 hp, hT.1 hq, hT.1 hr, hT.1 hs⟩, hside⟩, ?_⟩
    have hsub : supp4 (p, q, r, s) ⊆ T := by
      intro x hx
      simp only [supp4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : (supp4 (p, q, r, s)).card = 4 := by
      apply card_supp4_of_mem_quads (A := T)
      simp only [quads, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp, hq, hr, hs⟩, hside⟩
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

private lemma card_quads_four {a b c d : P}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hw_ne : ∀ i : Fin 4, w4 a b c d i ≠ 0) :
    let s : Fin 4 → Bool := fun i => decide (0 < w4 a b c d i)
    (quads ({a, b, c, d} : Finset P)).card =
      (Finset.univ.filter (fun t => validBoolQuad s t = true)).card := by
  intro s
  have hv_inj : Function.Injective (v4 a b c d) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [v4] at hij <;>
      first | rfl | exact absurd hij hab | exact absurd hij hac | exact absurd hij had |
        exact absurd hij hbc | exact absurd hij hbd | exact absurd hij hcd |
        exact absurd hij.symm hab | exact absurd hij.symm hac | exact absurd hij.symm had |
        exact absurd hij.symm hbc | exact absurd hij.symm hbd | exact absurd hij.symm hcd
  have hs_true : ∀ i, s i = true ↔ 0 < w4 a b c d i := fun i => by simp [s]
  have hs_false : ∀ i, s i = false ↔ w4 a b c d i < 0 := fun i => by
    simp only [s, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hw_ne i), le_of_lt⟩
  let emb : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → (P × P × P × P) :=
    fun t => (v4 a b c d t.1, v4 a b c d t.2.1, v4 a b c d t.2.2.1, v4 a b c d t.2.2.2)
  have hemb_inj : Function.Injective emb := by
    intro t₁ t₂ h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext (hv_inj h.1) (Prod.ext (hv_inj h.2.1) (Prod.ext (hv_inj h.2.2.1) (hv_inj h.2.2.2)))
  symm
  refine Finset.card_bij (fun t _ => emb t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, validBoolQuad,
      Bool.and_eq_true, bne_iff_ne] at ht
    rcases t with ⟨i, j, k, l⟩
    obtain ⟨⟨⟨⟨⟨⟨hij, hik⟩, hil⟩, hjk⟩, hjl⟩, hkl⟩, hsign⟩ := ht
    have hside1 := side_four_eq_weight a b c d i j k l hij hik hil hjk hjl hkl
    have hside2 := side_four_eq_weight a b c d i j l k hij hil hik hjl hjk hkl.symm
    have hpar := permOdd4_swap i j k l hij hik hil hjk hjl hkl
    simp only [quads, Finset.mem_filter, Finset.mem_product, emb]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · fin_cases i <;> simp [v4]
    · fin_cases j <;> simp [v4]
    · fin_cases k <;> simp [v4]
    · fin_cases l <;> simp [v4]
    · rw [hside1]
      cases hp : permOdd4 i j k l
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hsign ⊢
        have hwl := (hs_false l).mp hsign.2; linarith
      · simp only [hp, ↓reduceIte, Bool.and_eq_true] at hsign ⊢
        exact (hs_true l).mp hsign.2
    · rw [hside2, hpar]
      cases hp : permOdd4 i j k l
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.and_eq_true, Bool.not_eq_true'] at hsign ⊢
        exact (hs_false k).mp hsign.1
      · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.and_eq_true] at hsign ⊢
        have hwk := (hs_true k).mp hsign.1; linarith
  · intro t₁ _ t₂ _ h; exact hemb_inj h
  · intro ⟨p, q, r, u⟩ hmem
    simp only [quads, Finset.mem_filter, Finset.mem_product] at hmem
    obtain ⟨⟨hp, hq, hr, hu⟩, h1, h2⟩ := hmem
    have hsurj : ∀ x ∈ ({a, b, c, d} : Finset P), ∃ i : Fin 4, v4 a b c d i = x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨i, rfl⟩ := hsurj p hp
    obtain ⟨j, rfl⟩ := hsurj q hq
    obtain ⟨k, rfl⟩ := hsurj r hr
    obtain ⟨l, rfl⟩ := hsurj u hu
    obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := quad_pairwise_ne h1 h2
    have hij' : i ≠ j := fun h => hij (congrArg (v4 a b c d) h)
    have hik' : i ≠ k := fun h => hik (congrArg (v4 a b c d) h)
    have hil' : i ≠ l := fun h => hil (congrArg (v4 a b c d) h)
    have hjk' : j ≠ k := fun h => hjk (congrArg (v4 a b c d) h)
    have hjl' : j ≠ l := fun h => hjl (congrArg (v4 a b c d) h)
    have hkl' : k ≠ l := fun h => hkl (congrArg (v4 a b c d) h)
    refine ⟨(i, j, k, l), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, validBoolQuad,
      Bool.and_eq_true, bne_iff_ne]
    refine ⟨⟨⟨⟨⟨⟨hij', hik'⟩, hil'⟩, hjk'⟩, hjl'⟩, hkl'⟩, ?_⟩
    have hside1 := side_four_eq_weight a b c d i j k l hij' hik' hil' hjk' hjl' hkl'
    have hside2 := side_four_eq_weight a b c d i j l k hij' hil' hik' hjl' hjk' hkl'.symm
    have hpar := permOdd4_swap i j k l hij' hik' hil' hjk' hjl' hkl'
    rw [hside1] at h1
    rw [hside2, hpar] at h2
    cases hp : permOdd4 i j k l
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h1 h2 ⊢
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      exact ⟨(hs_false k).mpr h2, (hs_false l).mpr (by linarith)⟩
    · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h1 h2 ⊢
      rw [Bool.and_eq_true]
      exact ⟨(hs_true k).mpr (by linarith), (hs_true l).mpr h1⟩

private lemma convex_four_iff_split22 {a b c d : P}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hw_ne : ∀ i : Fin 4, w4 a b c d i ≠ 0) :
    let s : Fin 4 → Bool := fun i => decide (0 < w4 a b c d i)
    (∀ x ∈ ({a, b, c, d} : Finset P),
      x ∉ convexHull ℝ ((({a, b, c, d} : Finset P).erase x : Finset P) : Set P)) ↔
    isSplit22 s = true := by
  intro s
  have hw0 : side b c d ≠ 0 := hw_ne 0
  have hw1 : side c a d ≠ 0 := hw_ne 1
  have hw2 : side a b d ≠ 0 := hw_ne 2
  have hw3 : -side a b c ≠ 0 := hw_ne 3
  have h3pos : side a b c ≠ 0 := fun h => hw3 (by simp [h])
  have hw_sum : w4 a b c d 0 + w4 a b c d 1 + w4 a b c d 2 + w4 a b c d 3 = 0 := by
    dsimp only [w4]; unfold side; ring
  have hs_true : ∀ i, s i = true ↔ 0 < w4 a b c d i := fun i => by simp [s]
  have hs_false : ∀ i, s i = false ↔ w4 a b c d i < 0 := fun i => by
    simp only [s, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hw_ne i), le_of_lt⟩
  have hnotalltrue : ¬ (s 0 = true ∧ s 1 = true ∧ s 2 = true ∧ s 3 = true) := by
    rintro ⟨h0, h1, h2, h3⟩; rw [hs_true] at h0 h1 h2 h3; linarith
  have hnotallfalse : ¬ (s 0 = false ∧ s 1 = false ∧ s 2 = false ∧ s 3 = false) := by
    rintro ⟨h0, h1, h2, h3⟩; rw [hs_false] at h0 h1 h2 h3; linarith
  have herase_a : ((({a, b, c, d} : Finset P).erase a : Finset P) : Set P) = {b, c, d} := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxa, rfl | rfl | rfl | rfl⟩
      · exact (hxa rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hac.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨had.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have herase_b : ((({a, b, c, d} : Finset P).erase b : Finset P) : Set P) = {a, c, d} := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxb, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact (hxb rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hab, Or.inl rfl⟩
      · exact ⟨hbc.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hbd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have herase_c : ((({a, b, c, d} : Finset P).erase c : Finset P) : Set P) = {a, b, d} := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxc, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hxc rfl).elim
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hac, Or.inl rfl⟩
      · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
      · exact ⟨hcd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have herase_d : ((({a, b, c, d} : Finset P).erase d : Finset P) : Set P) = {a, b, c} := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxd, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact (hxd rfl).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨had, Or.inl rfl⟩
      · exact ⟨hbd, Or.inr (Or.inl rfl)⟩
      · exact ⟨hcd, Or.inr (Or.inr (Or.inl rfl))⟩
  have hd_in : d ∈ convexHull ℝ ({a, b, c} : Set P) ↔
      (w4 a b c d 0 * w4 a b c d 3 < 0 ∧ w4 a b c d 1 * w4 a b c d 3 < 0 ∧
        w4 a b c d 2 * w4 a b c d 3 < 0) :=
    mem_convexHull_triple_iff a b c d hw0 hw1 hw2 h3pos
  have ha_in : a ∈ convexHull ℝ ({b, c, d} : Set P) ↔
      (w4 a b c d 1 * w4 a b c d 0 < 0 ∧ w4 a b c d 2 * w4 a b c d 0 < 0 ∧
        w4 a b c d 3 * w4 a b c d 0 < 0) := by
    have k1 : side c d a ≠ 0 := by
      have : side c d a = -side c a d := by unfold side; ring
      rw [this]; exact neg_ne_zero.mpr hw1
    have k2 : side d b a ≠ 0 := by
      have : side d b a = -side a b d := by unfold side; ring
      rw [this]; exact neg_ne_zero.mpr hw2
    have k3 : side b c a ≠ 0 := by
      have : side b c a = side a b c := by unfold side; ring
      rw [this]; exact h3pos
    rw [mem_convexHull_triple_iff b c d a k1 k2 k3 hw0]
    have e1 : side c d a * -side b c d = w4 a b c d 1 * w4 a b c d 0 := by
      dsimp only [w4]; unfold side; ring
    have e2 : side d b a * -side b c d = w4 a b c d 2 * w4 a b c d 0 := by
      dsimp only [w4]; unfold side; ring
    have e3 : side b c a * -side b c d = w4 a b c d 3 * w4 a b c d 0 := by
      dsimp only [w4]; unfold side; ring
    rw [e1, e2, e3]
  have hb_in : b ∈ convexHull ℝ ({a, c, d} : Set P) ↔
      (w4 a b c d 0 * w4 a b c d 1 < 0 ∧ w4 a b c d 2 * w4 a b c d 1 < 0 ∧
        w4 a b c d 3 * w4 a b c d 1 < 0) := by
    have k0 : side c d b ≠ 0 := by
      have : side c d b = side b c d := by unfold side; ring
      rw [this]; exact hw0
    have k2 : side d a b ≠ 0 := by
      have : side d a b = side a b d := by unfold side; ring
      rw [this]; exact hw2
    have k3 : side a c b ≠ 0 := by
      have : side a c b = -side a b c := by unfold side; ring
      rw [this]; exact hw3
    have k1 : side a c d ≠ 0 := by
      have : side a c d = -side c a d := by unfold side; ring
      rw [this]; exact neg_ne_zero.mpr hw1
    rw [mem_convexHull_triple_iff a c d b k0 k2 k3 k1]
    have e0 : side c d b * -side a c d = w4 a b c d 0 * w4 a b c d 1 := by
      dsimp only [w4]; unfold side; ring
    have e2 : side d a b * -side a c d = w4 a b c d 2 * w4 a b c d 1 := by
      dsimp only [w4]; unfold side; ring
    have e3 : side a c b * -side a c d = w4 a b c d 3 * w4 a b c d 1 := by
      dsimp only [w4]; unfold side; ring
    rw [e0, e2, e3]
  have hc_in : c ∈ convexHull ℝ ({a, b, d} : Set P) ↔
      (w4 a b c d 0 * w4 a b c d 2 < 0 ∧ w4 a b c d 1 * w4 a b c d 2 < 0 ∧
        w4 a b c d 3 * w4 a b c d 2 < 0) := by
    have k0 : side b d c ≠ 0 := by
      have : side b d c = -side b c d := by unfold side; ring
      rw [this]; exact neg_ne_zero.mpr hw0
    have k1 : side d a c ≠ 0 := by
      have : side d a c = -side c a d := by unfold side; ring
      rw [this]; exact neg_ne_zero.mpr hw1
    rw [mem_convexHull_triple_iff a b d c k0 k1 h3pos hw2]
    have e0 : side b d c * -side a b d = w4 a b c d 0 * w4 a b c d 2 := by
      dsimp only [w4]; unfold side; ring
    have e1 : side d a c * -side a b d = w4 a b c d 1 * w4 a b c d 2 := by
      dsimp only [w4]; unfold side; ring
    have e3 : side a b c * -side a b d = w4 a b c d 3 * w4 a b c d 2 := by
      dsimp only [w4]; unfold side; ring
    rw [e0, e1, e3]
  have hmul_neg : ∀ i j : Fin 4, w4 a b c d i * w4 a b c d j < 0 ↔ s i ≠ s j := by
    intro i j
    cases hi : s i <;> cases hj : s j
    · have hwi := (hs_false i).mp hi; have hwj := (hs_false j).mp hj; simp; nlinarith
    · have hwi := (hs_false i).mp hi; have hwj := (hs_true j).mp hj; simp; nlinarith
    · have hwi := (hs_true i).mp hi; have hwj := (hs_false j).mp hj; simp; nlinarith
    · have hwi := (hs_true i).mp hi; have hwj := (hs_true j).mp hj; simp; nlinarith
  have hall : (∀ x ∈ ({a, b, c, d} : Finset P),
      x ∉ convexHull ℝ ((({a, b, c, d} : Finset P).erase x : Finset P) : Set P)) ↔
      (¬ (s 1 ≠ s 0 ∧ s 2 ≠ s 0 ∧ s 3 ≠ s 0) ∧
       ¬ (s 0 ≠ s 1 ∧ s 2 ≠ s 1 ∧ s 3 ≠ s 1) ∧
       ¬ (s 0 ≠ s 2 ∧ s 1 ≠ s 2 ∧ s 3 ≠ s 2) ∧
       ¬ (s 0 ≠ s 3 ∧ s 1 ≠ s 3 ∧ s 2 ≠ s 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      herase_a, herase_b, herase_c, herase_d, ha_in, hb_in, hc_in, hd_in, hmul_neg]
  rw [hall]
  have hseq : s = boolVec4 (s 0) (s 1) (s 2) (s 3) := by
    funext i; match i with | 0 | 1 | 2 | 3 => rfl
  have hres := bool_split22_iff_aux (s 0) (s 1) (s 2) (s 3) hnotalltrue hnotallfalse
  rw [← hseq] at hres
  exact hres

private lemma four_point_local {A T : Finset P} (hA : GeneralPosition A)
    (hT : T ∈ A.powersetCard 4) :
    2 * (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 1 else 0) +
      (quads T).card = 6 := by
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨hTsub, hTcard⟩ := hT
  obtain ⟨a, T₁, ha, rfl, hcard1⟩ := Finset.card_eq_succ.mp hTcard
  obtain ⟨b, T₂, hb, rfl, hcard2⟩ := Finset.card_eq_succ.mp hcard1
  obtain ⟨c, T₃, hc, rfl, hcard3⟩ := Finset.card_eq_succ.mp hcard2
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hcard3
  have hab : a ≠ b := fun h => ha (by simp [h])
  have hac : a ≠ c := fun h => ha (by simp [h])
  have had : a ≠ d := fun h => ha (by simp [h])
  have hbc : b ≠ c := fun h => hb (by simp [h])
  have hbd : b ≠ d := fun h => hb (by simp [h])
  have hcd : c ≠ d := fun h => hc (by simp [h])
  have haA : a ∈ A := hTsub (by simp)
  have hbA : b ∈ A := hTsub (by simp)
  have hcA : c ∈ A := hTsub (by simp)
  have hdA : d ∈ A := hTsub (by simp)
  have hw0 : w4 a b c d 0 ≠ 0 := side_ne_zero_of_gp hA hbA hcA hdA hbc hbd hcd
  have hw1 : w4 a b c d 1 ≠ 0 := side_ne_zero_of_gp hA hcA haA hdA hac.symm hcd had
  have hw2 : w4 a b c d 2 ≠ 0 := side_ne_zero_of_gp hA haA hbA hdA hab had hbd
  have hw3 : w4 a b c d 3 ≠ 0 := neg_ne_zero.mpr (side_ne_zero_of_gp hA haA hbA hcA hab hac hbc)
  have hw_ne : ∀ i : Fin 4, w4 a b c d i ≠ 0 := by intro i; fin_cases i <;> assumption
  have hw_sum : w4 a b c d 0 + w4 a b c d 1 + w4 a b c d 2 + w4 a b c d 3 = 0 := by
    dsimp only [w4]; unfold side; ring
  let s : Fin 4 → Bool := fun i => decide (0 < w4 a b c d i)
  have hs_true : ∀ i, s i = true ↔ 0 < w4 a b c d i := fun i => by simp [s]
  have hs_false : ∀ i, s i = false ↔ w4 a b c d i < 0 := fun i => by
    simp only [s, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hw_ne i), le_of_lt⟩
  have hnotalltrue : ¬ (s 0 = true ∧ s 1 = true ∧ s 2 = true ∧ s 3 = true) := by
    rintro ⟨h0, h1, h2, h3⟩; rw [hs_true] at h0 h1 h2 h3; linarith
  have hnotallfalse : ¬ (s 0 = false ∧ s 1 = false ∧ s 2 = false ∧ s 3 = false) := by
    rintro ⟨h0, h1, h2, h3⟩; rw [hs_false] at h0 h1 h2 h3; linarith
  have hquad_card := card_quads_four hab hac had hbc hbd hcd hw_ne
  have hconv_iff := convex_four_iff_split22 hab hac had hbc hbd hcd hw_ne
  rw [hquad_card]
  have hite :
      (if ∀ x ∈ ({a, b, c, d} : Finset P),
          x ∉ convexHull ℝ ((({a, b, c, d} : Finset P).erase x : Finset P) : Set P) then 1 else 0) =
      (if isSplit22 s then 1 else 0) := by
    by_cases hc' : isSplit22 s = true
    · rw [if_pos (hconv_iff.mpr hc'), if_pos hc']
    · rw [if_neg (fun h => hc' (hconv_iff.mp h)), if_neg hc']
  rw [hite]
  exact bool_quad_count s hnotalltrue hnotallfalse

private lemma h1_identity {A : Finset P} (hA : GeneralPosition A) :
    2 * rectCross A + score A = 6 * A.card.choose 4 := by
  rw [← card_quads_eq_score, card_quads_eq_sum_powersetCard]
  unfold rectCross
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h6 : 6 * A.card.choose 4 = ∑ _T ∈ A.powersetCard 4, 6 := by
    rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
  rw [h6]
  refine Finset.sum_congr rfl fun T hT => ?_
  simpa only [mul_ite, mul_one, mul_zero] using four_point_local hA hT

/-! ### Part 3: Extreme-point angular order, middle-element count, and Single-Jump Lemma -/

private def dot (u x : P) : ℝ := u 0 * x 0 + u 1 * x 1

private def det2 (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

private def mkP (x y : ℝ) : P := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

private lemma mkP_zero (x y : ℝ) : mkP x y 0 = x := rfl
private lemma mkP_one (x y : ℝ) : mkP x y 1 = y := rfl

private def perp (u : P) : P := mkP (-u 1) (u 0)

private noncomputable def ang (p u x : P) : ℝ :=
  dot (perp u) (x - p) / (-dot u (x - p))

private lemma side_eq_ang_diff (p u x y : P)
    (hx : dot u (x - p) ≠ 0) (hy : dot u (y - p) ≠ 0) :
    (u 0 ^ 2 + u 1 ^ 2) * side p x y =
      (-dot u (x - p)) * (-dot u (y - p)) * (ang p u x - ang p u y) := by
  have hx' : -dot u (x - p) ≠ 0 := neg_ne_zero.mpr hx
  have hy' : -dot u (y - p) ≠ 0 := neg_ne_zero.mpr hy
  unfold ang
  field_simp [hx', hy']
  unfold dot perp side
  simp only [mkP_zero, mkP_one, PiLp.sub_apply]
  ring

private lemma dot_ne_zero_sq_pos {u v : P} (h : dot u v ≠ 0) : 0 < u 0 ^ 2 + u 1 ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  apply h
  unfold dot
  rw [h0, h1]; ring

private lemma side_pos_iff_ang_lt {p u x y : P}
    (hx : dot u (x - p) < 0) (hy : dot u (y - p) < 0) :
    0 < side p x y ↔ ang p u y < ang p u x := by
  have hsq : 0 < u 0 ^ 2 + u 1 ^ 2 := dot_ne_zero_sq_pos hx.ne
  have heq := side_eq_ang_diff p u x y hx.ne hy.ne
  have hprod : 0 < (-dot u (x - p)) * (-dot u (y - p)) := mul_pos (by linarith) (by linarith)
  constructor
  · intro hs
    have : 0 < (-dot u (x - p)) * (-dot u (y - p)) * (ang p u x - ang p u y) := by
      rw [← heq]; exact mul_pos hsq hs
    nlinarith
  · intro ha
    have : 0 < (u 0 ^ 2 + u 1 ^ 2) * side p x y := by
      rw [heq]; exact mul_pos hprod (by linarith)
    nlinarith

private lemma sum_lt_gt_eq_choose_three (S : Finset P) (φ : P → ℝ)
    (hinj : Set.InjOn φ S) :
    ∑ x ∈ S, (S.filter (fun y => φ y < φ x)).card * (S.filter (fun y => φ x < φ y)).card =
      S.card.choose 3 := by
  let triples : Finset (P × P × P) :=
    (S ×ˢ S ×ˢ S).filter (fun t => φ t.2.1 < φ t.1 ∧ φ t.1 < φ t.2.2)
  have hcard_triples : triples.card =
      ∑ x ∈ S, (S.filter (fun y => φ y < φ x)).card * (S.filter (fun y => φ x < φ y)).card := by
    unfold triples
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_congr rfl]
    intro x _
    rw [Finset.sum_product, Finset.card_filter, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h1 : φ y < φ x <;> by_cases h2 : φ x < φ z <;> simp [h1, h2]
  rw [← hcard_triples, ← Finset.card_powersetCard 3 S]
  let supp3 : P × P × P → Finset P := fun t => {t.1, t.2.1, t.2.2}
  have hmaps : ∀ t ∈ triples, supp3 t ∈ S.powersetCard 3 := by
    rintro ⟨x, y, z⟩ ht
    simp only [triples, Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨hx, hy, hz⟩, h1, h2⟩ := ht
    have hxy : x ≠ y := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    have hxz : x ≠ z := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    have hyz : y ≠ z := fun h => by rw [h] at h1; linarith
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [supp3, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    · unfold supp3
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hyz
      · simp [hxy, hxz]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hone : ∀ T ∈ S.powersetCard 3, (triples.filter (fun t => supp3 t = T)).card = 1 := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨hTsub, hTcard⟩ := hT
    obtain ⟨a, T₁, ha, rfl, h1⟩ := Finset.card_eq_succ.mp hTcard
    obtain ⟨b, T₂, hb, rfl, h2⟩ := Finset.card_eq_succ.mp h1
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h2
    have hab : a ≠ b := fun e => ha (by simp [e])
    have hac : a ≠ c := fun e => ha (by simp [e])
    have hbc : b ≠ c := fun e => hb (by simp [e])
    have haS : a ∈ S := hTsub (by simp)
    have hbS : b ∈ S := hTsub (by simp)
    have hcS : c ∈ S := hTsub (by simp)
    have hφab : φ a ≠ φ b := fun e => hab (hinj haS hbS e)
    have hφac : φ a ≠ φ c := fun e => hac (hinj haS hcS e)
    have hφbc : φ b ≠ φ c := fun e => hbc (hinj hbS hcS e)
    have hex : ∃ m l u : P, {m, l, u} = ({a, b, c} : Finset P) ∧ φ l < φ m ∧ φ m < φ u := by
      rcases lt_or_gt_of_ne hφab with hab' | hba'
      · rcases lt_or_gt_of_ne hφbc with hbc' | hcb'
        · exact ⟨b, a, c, by ext x; simp; tauto, hab', hbc'⟩
        · rcases lt_or_gt_of_ne hφac with hac' | hca'
          · exact ⟨c, a, b, by ext x; simp; tauto, hac', hcb'⟩
          · exact ⟨a, c, b, by ext x; simp; tauto, hca', hab'⟩
      · rcases lt_or_gt_of_ne hφac with hac' | hca'
        · exact ⟨a, b, c, rfl, hba', hac'⟩
        · rcases lt_or_gt_of_ne hφbc with hbc' | hcb'
          · exact ⟨c, b, a, by ext x; simp; tauto, hbc', hca'⟩
          · exact ⟨b, c, a, by ext x; simp; tauto, hcb', hba'⟩
    obtain ⟨m, l, u, hmlu, hlm, hmu⟩ := hex
    rw [Finset.card_eq_one]
    refine ⟨(m, l, u), ?_⟩
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, triples, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy, hz⟩, hyx, hxz⟩, hsupp⟩
      have hmem : ∀ w ∈ ({x, y, z} : Finset P), w ∈ ({m, l, u} : Finset P) := by
        intro w hw; rw [hmlu, ← hsupp]; exact hw
      have hxm : x = m ∨ x = l ∨ x = u := by simpa using hmem x (by simp)
      have hym : y = m ∨ y = l ∨ y = u := by simpa using hmem y (by simp)
      have hzm : z = m ∨ z = l ∨ z = u := by simpa using hmem z (by simp)
      rcases hxm with rfl | rfl | rfl <;> rcases hym with rfl | rfl | rfl <;>
        rcases hzm with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl, rfl⟩ | linarith
    · rintro ⟨rfl, rfl, rfl⟩
      have hxS : x ∈ S := hTsub (by rw [← hmlu]; simp)
      have hyS : y ∈ S := hTsub (by rw [← hmlu]; simp)
      have hzS : z ∈ S := hTsub (by rw [← hmlu]; simp)
      exact ⟨⟨⟨hxS, hyS, hzS⟩, hlm, hmu⟩, hmlu⟩
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]

private lemma extreme_row_col_sum {A : Finset P} (hA : GeneralPosition A) {p u : P}
    (hp : p ∈ A) (hu : ∀ x ∈ A.erase p, dot u (x - p) < 0) :
    (∑ q ∈ A, (A.filter (fun r => 0 < side p q r)).card *
        (A.filter (fun r => side p q r < 0)).card) = (A.card - 1).choose 3 ∧
    (∑ q ∈ A, (A.filter (fun r => 0 < side q p r)).card *
        (A.filter (fun r => side q p r < 0)).card) = (A.card - 1).choose 3 := by
  have hcol_eq_row :
      (∑ q ∈ A, (A.filter (fun r => 0 < side q p r)).card *
        (A.filter (fun r => side q p r < 0)).card) =
      (∑ q ∈ A, (A.filter (fun r => 0 < side p q r)).card *
        (A.filter (fun r => side p q r < 0)).card) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1 : A.filter (fun r => 0 < side q p r) = A.filter (fun r => side p q r < 0) := by
      ext r; simp only [Finset.mem_filter]; constructor <;>
        · rintro ⟨hr, hs⟩; refine ⟨hr, ?_⟩
          have : side q p r = -side p q r := by unfold side; ring
          linarith
    have h2 : A.filter (fun r => side q p r < 0) = A.filter (fun r => 0 < side p q r) := by
      ext r; simp only [Finset.mem_filter]; constructor <;>
        · rintro ⟨hr, hs⟩; refine ⟨hr, ?_⟩
          have : side q p r = -side p q r := by unfold side; ring
          linarith
    rw [h1, h2, mul_comm]
  rw [hcol_eq_row]
  suffices hrow : (∑ q ∈ A, (A.filter (fun r => 0 < side p q r)).card *
      (A.filter (fun r => side p q r < 0)).card) = (A.card - 1).choose 3 from ⟨hrow, hrow⟩
  have herase_sum :
      (∑ q ∈ A, (A.filter (fun r => 0 < side p q r)).card *
        (A.filter (fun r => side p q r < 0)).card) =
      ∑ q ∈ A.erase p, ((A.erase p).filter (fun r => ang p u r < ang p u q)).card *
        ((A.erase p).filter (fun r => ang p u q < ang p u r)).card := by
    rw [← Finset.add_sum_erase A _ hp]
    have hpp : (A.filter (fun r => 0 < side p p r)).card *
        (A.filter (fun r => side p p r < 0)).card = 0 := by
      have : A.filter (fun r => 0 < side p p r) = ∅ := by
        ext r; simp [side_self_left]
      simp [this]
    rw [hpp, zero_add]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hpos : A.filter (fun r => 0 < side p q r) =
        (A.erase p).filter (fun r => ang p u r < ang p u q) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hr, hs⟩
        have hrp : r ≠ p := fun e => by rw [e, side_self_mid] at hs; linarith
        exact ⟨⟨hrp, hr⟩, (side_pos_iff_ang_lt (hu q hq) (hu r (Finset.mem_erase.mpr ⟨hrp, hr⟩))).mp hs⟩
      · rintro ⟨⟨hrp, hr⟩, ha⟩
        exact ⟨hr, (side_pos_iff_ang_lt (hu q hq) (hu r (Finset.mem_erase.mpr ⟨hrp, hr⟩))).mpr ha⟩
    have hneg : A.filter (fun r => side p q r < 0) =
        (A.erase p).filter (fun r => ang p u q < ang p u r) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hr, hs⟩
        have hrp : r ≠ p := fun e => by rw [e, side_self_mid] at hs; linarith
        have hs' : 0 < side p r q := by
          have : side p r q = -side p q r := by unfold side; ring
          linarith
        exact ⟨⟨hrp, hr⟩, (side_pos_iff_ang_lt (hu r (Finset.mem_erase.mpr ⟨hrp, hr⟩)) (hu q hq)).mp hs'⟩
      · rintro ⟨⟨hrp, hr⟩, ha⟩
        have hs' := (side_pos_iff_ang_lt (hu r (Finset.mem_erase.mpr ⟨hrp, hr⟩)) (hu q hq)).mpr ha
        have : side p r q = -side p q r := by unfold side; ring
        exact ⟨hr, by linarith⟩
    rw [hpos, hneg]
  rw [herase_sum]
  have hinj : Set.InjOn (ang p u) (A.erase p) := by
    intro x hx y hy hxy
    by_contra hne
    have hs := side_ne_zero_of_gp hA hp (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
      (Finset.ne_of_mem_erase hx).symm (Finset.ne_of_mem_erase hy).symm hne
    have heq := side_eq_ang_diff p u x y (hu x hx).ne (hu y hy).ne
    rw [hxy, sub_self, mul_zero] at heq
    have hsq := dot_ne_zero_sq_pos (hu x hx).ne
    have : side p x y = 0 := by nlinarith
    exact hs this
  rw [sum_lt_gt_eq_choose_three (A.erase p) (ang p u) hinj, Finset.card_erase_of_mem hp]

private lemma cramer_same_side {p u v x y z : P} {t : ℝ}
    (ht : 0 < t) (huv : 0 < dot u v)
    (hux : dot u (x - p) < 0) (huy : dot u (y - p) < 0) (huz : dot u (z - p) < 0)
    (hs1 : 0 < side x y p) (hs2 : side x y (p + t • v) < 0)
    (hxz : side p (p + v) x * side p (p + v) z < 0) :
    0 < side x y z := by
  have hlin : ∀ s : ℝ, side x y (p + s • v) = side x y p + s * det2 (y - x) v := by
    intro s
    unfold side det2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hdt : det2 (y - x) v < 0 := by
    have := hlin t; nlinarith
  let t' : ℝ := -side x y p / det2 (y - x) v
  have ht' : 0 < t' := div_pos_of_neg_of_neg (by linarith) hdt
  let c : P := p + t' • v
  have hsc : side x y c = 0 := by
    dsimp only [c]; rw [hlin t']; dsimp only [t']; field_simp [hdt.ne]; ring
  have hℓx : det2 v (x - p) ≠ 0 := by
    have h1 : side p (p + v) x = det2 v (x - p) := by
      unfold side det2; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
    intro h0; rw [h1, h0, zero_mul] at hxz; exact lt_irrefl 0 hxz
  have hℓxz : det2 v (x - p) * det2 v (z - p) < 0 := by
    have h1 : side p (p + v) x = det2 v (x - p) := by
      unfold side det2; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
    have h2 : side p (p + v) z = det2 v (z - p) := by
      unfold side det2; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
    rw [← h1, ← h2]; exact hxz
  let β : ℝ := det2 v (z - p) / det2 v (x - p)
  have hβ : β < 0 := by
    dsimp only [β]
    rcases lt_or_gt_of_ne hℓx with hlt | hgt
    · exact div_neg_of_pos_of_neg (by nlinarith) hlt
    · exact div_neg_of_neg_of_pos (by nlinarith) hgt
  let α : ℝ := det2 (z - p) (x - p) / det2 v (x - p)
  have hdecomp : z - p = α • v + β • (x - p) := by
    ext i
    match i with
    | 0 =>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      dsimp only [α, β]; field_simp [hℓx]; unfold det2; simp only [PiLp.sub_apply]; ring
    | 1 =>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      dsimp only [α, β]; field_simp [hℓx]; unfold det2; simp only [PiLp.sub_apply]; ring
  have hdot_dec : dot u (z - p) = α * dot u v + β * dot u (x - p) := by
    have h0 := congrArg (fun q : P => q 0) hdecomp
    have h1 := congrArg (fun q : P => q 1) hdecomp
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
    unfold dot
    simp only [PiLp.sub_apply] at h0 h1 ⊢
    rw [h0, h1]; ring
  have hα : α < 0 := by nlinarith
  have hcoef : 0 < (1 - β) * t' - α := by nlinarith
  have hdet_p : det2 (x - c) (p - c) = t' * det2 v (x - p) := by
    dsimp only [c]; unfold det2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hdet_z : det2 (x - c) (z - c) = ((1 - β) * t' - α) * det2 v (x - p) := by
    have hz0 := congrArg (fun q : P => q 0) hdecomp
    have hz1 := congrArg (fun q : P => q 1) hdecomp
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hz0 hz1
    dsimp only [c]; unfold det2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hzp0 : z 0 - (p 0 + t' * v 0) = (α - t') * v 0 + β * (x 0 - p 0) := by linarith
    have hzp1 : z 1 - (p 1 + t' * v 1) = (α - t') * v 1 + β * (x 1 - p 1) := by linarith
    rw [hzp0, hzp1]; ring
  -- Relate `side x y w` to `det2 (x - c) (w - c)` via collinearity `side x y c = 0`
  have hxc_dot : dot u (x - c) < 0 := by
    have : dot u (x - c) = dot u (x - p) - t' * dot u v := by
      dsimp only [c]; unfold dot
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    nlinarith
  have hyc_dot : dot u (y - c) < 0 := by
    have : dot u (y - c) = dot u (y - p) - t' * dot u v := by
      dsimp only [c]; unfold dot
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    nlinarith
  have hside_ratio : ∀ w : P,
      dot u (x - c) * side x y w = (dot u (y - c) - dot u (x - c)) * det2 (x - c) (w - c) := by
    intro w
    -- Since `side x y c = 0`, `det2 (x - c) (y - c) = 0`, so `(y - c) = μ (x - c)` with `μ = dot u (y - c) / dot u (x - c)`
    have hdetxy : det2 (x - c) (y - c) = 0 := by
      have : det2 (x - c) (y - c) = side x y c := by
        unfold side det2; simp only [PiLp.sub_apply]; ring
      rw [this, hsc]
    have hyc_eq : dot u (x - c) • (y - c) = dot u (y - c) • (x - c) := by
      ext i
      match i with
      | 0 =>
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        unfold det2 at hdetxy; unfold dot
        simp only [PiLp.sub_apply] at hdetxy ⊢
        linear_combination -(u 1) * hdetxy
      | 1 =>
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        unfold det2 at hdetxy; unfold dot
        simp only [PiLp.sub_apply] at hdetxy ⊢
        linear_combination (u 0) * hdetxy
    have hy0 := congrArg (fun q : P => q 0) hyc_eq
    have hy1 := congrArg (fun q : P => q 1) hyc_eq
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hy0 hy1
    have hside_c : side x y w = det2 (y - c) (w - c) - det2 (x - c) (w - c) := by
      have : side x y w = det2 (y - c - (x - c)) (w - c) - det2 (y - c) (x - c) := by
        unfold side det2; simp only [PiLp.sub_apply]; ring
      rw [this]
      have h0 : det2 (y - c) (x - c) = -det2 (x - c) (y - c) := by unfold det2; ring
      rw [h0, hdetxy, neg_zero, sub_zero]
      unfold det2; simp only [PiLp.sub_apply]; ring
    rw [hside_c]
    unfold det2
    simp only [PiLp.sub_apply]
    linear_combination (w 1 - c 1) * hy0 - (w 0 - c 0) * hy1
  have hrp := hside_ratio p
  have hrz := hside_ratio z
  rw [hdet_p] at hrp
  rw [hdet_z] at hrz
  -- From `hrp` and `hrz`: `t' * (dot u (x - c) * side x y z) = ((1 - β) * t' - α) * (dot u (x - c) * side x y p)`
  have hcomb : t' * (dot u (x - c) * side x y z) =
      ((1 - β) * t' - α) * (dot u (x - c) * side x y p) := by
    rw [hrp, hrz]; ring
  have hneg : dot u (x - c) * side x y p < 0 := mul_neg_of_neg_of_pos hxc_dot hs1
  have hnegz : dot u (x - c) * side x y z < 0 := by nlinarith
  nlinarith

private lemma single_jump_le_and_lt {A : Finset P} (hA : GeneralPosition A) {p u v : P} {t : ℝ}
    (hp : p ∈ A) (hu : ∀ x ∈ A.erase p, dot u (x - p) < 0) (huv : 0 < dot u v) (ht : 0 < t)
    (hsplit_ne : ∀ x ∈ A.erase p, side p (p + v) x ≠ 0)
    (hsplit_pos : A.card - 2 ≤ 2 * ((A.erase p).filter (fun x => 0 < side p (p + v) x)).card)
    (hsplit_neg : A.card - 2 ≤ 2 * ((A.erase p).filter (fun x => side p (p + v) x < 0)).card)
    (hA' : GeneralPosition (insert (p + t • v) (A.erase p))) :
    let p' := p + t • v
    let A' := insert p' (A.erase p)
    rectCross A' ≤ rectCross A ∧
    ((∃ x ∈ A.erase p, ∃ y ∈ A.erase p, side x y p * side x y p' < 0) →
      rectCross A' < rectCross A) := by
  intro p' A'
  have hp'_not_mem : p' ∉ A.erase p := by
    intro hmem
    have h1 := hu p' hmem
    have h2 : dot u (p' - p) = t * dot u v := by
      dsimp only [p']; unfold dot
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    nlinarith
  have hcard : A'.card = A.card := by
    dsimp only [A']
    rw [Finset.card_insert_of_notMem hp'_not_mem, Finset.card_erase_add_one hp]
  have hp'_mem : p' ∈ A' := Finset.mem_insert_self p' (A.erase p)
  have herase_A' : A'.erase p' = A.erase p := Finset.erase_insert hp'_not_mem
  have hu' : ∀ x ∈ A'.erase p', dot u (x - p') < 0 := by
    rw [herase_A']
    intro x hx
    have h1 := hu x hx
    have h2 : dot u (x - p') = dot u (x - p) - t * dot u v := by
      dsimp only [p']; unfold dot
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    nlinarith
  have hH1 := h1_identity hA
  have hH1' : 2 * rectCross A' + score A' = 6 * A'.card.choose 4 := h1_identity hA'
  rw [hcard] at hH1'
  -- Decompose `score A` and `score A'` into extreme-point rows/cols + `A.erase p × A.erase p`
  have hdecomp : ∀ (B : Finset P) (q : P), GeneralPosition B → q ∈ B →
      (∀ x ∈ B.erase q, dot u (x - q) < 0) →
      score B = 2 * (B.card - 1).choose 3 +
        ∑ x ∈ B.erase q, ∑ y ∈ B.erase q,
          (B.filter (fun r => 0 < side x y r)).card *
            (B.filter (fun r => side x y r < 0)).card := by
    intro B q hB hq hqu
    unfold score
    rw [← Finset.add_sum_erase B _ hq]
    have hrc := extreme_row_col_sum hB hq hqu
    have hrow : (∑ y ∈ B, (B.filter (fun r => 0 < side q y r)).card *
        (B.filter (fun r => side q y r < 0)).card) = (B.card - 1).choose 3 := hrc.1
    have hcol_split :
        (∑ x ∈ B.erase q, ∑ y ∈ B, (B.filter (fun r => 0 < side x y r)).card *
          (B.filter (fun r => side x y r < 0)).card) =
        (∑ x ∈ B.erase q, (B.filter (fun r => 0 < side x q r)).card *
          (B.filter (fun r => side x q r < 0)).card) +
        (∑ x ∈ B.erase q, ∑ y ∈ B.erase q, (B.filter (fun r => 0 < side x y r)).card *
          (B.filter (fun r => side x y r < 0)).card) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.add_sum_erase B _ hq]
    have hcol : (∑ x ∈ B.erase q, (B.filter (fun r => 0 < side x q r)).card *
        (B.filter (fun r => side x q r < 0)).card) = (B.card - 1).choose 3 := by
      have := hrc.2
      rw [← Finset.add_sum_erase B _ hq] at this
      have hqq : (B.filter (fun r => 0 < side q q r)).card *
          (B.filter (fun r => side q q r < 0)).card = 0 := by
        have : B.filter (fun r => 0 < side q q r) = ∅ := by ext r; simp [side_self_left]
        simp [this]
      linarith
    rw [hrow, hcol_split, hcol]
    omega
  have hscA := hdecomp A p hA hp hu
  have hscA' := hdecomp A' p' hA' hp'_mem hu'
  rw [hcard, herase_A'] at hscA'
  -- Compare each inner term `(x, y)` with `x, y ∈ A.erase p`
  let termA (x y : P) : ℕ :=
    (A.filter (fun r => 0 < side x y r)).card * (A.filter (fun r => side x y r < 0)).card
  let termA' (x y : P) : ℕ :=
    (A'.filter (fun r => 0 < side x y r)).card * (A'.filter (fun r => side x y r < 0)).card
  have hterm_le : ∀ x ∈ A.erase p, ∀ y ∈ A.erase p, termA x y ≤ termA' x y := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      have h0 : A.filter (fun r => 0 < side x x r) = ∅ := by ext r; simp [side_self_left]
      dsimp only [termA]; simp [h0]
    · have hsp : side x y p ≠ 0 := side_ne_zero_of_gp hA (Finset.mem_of_mem_erase hx)
        (Finset.mem_of_mem_erase hy) hp hxy (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy)
      have hsp' : side x y p' ≠ 0 := side_ne_zero_of_gp hA'
        (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hp'_mem hxy
        (fun e => hp'_not_mem (e ▸ hx)) (fun e => hp'_not_mem (e ▸ hy))
      let Lpos := (A.erase p).filter (fun r => 0 < side x y r)
      let Lneg := (A.erase p).filter (fun r => side x y r < 0)
      have hsumL : Lpos.card + Lneg.card = A.card - 3 := by
        have hdisj : Disjoint Lpos Lneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
        rw [← Finset.card_union_of_disjoint hdisj]
        have hun : Lpos ∪ Lneg = ((A.erase p).erase x).erase y := by
          ext r
          simp only [Lpos, Lneg, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro (⟨⟨hrp, hrA⟩, hs⟩ | ⟨⟨hrp, hrA⟩, hs⟩)
            · refine ⟨fun e => by rw [e, side_self_right] at hs; linarith,
                fun e => by rw [e, side_self_mid] at hs; linarith, hrp, hrA⟩
            · refine ⟨fun e => by rw [e, side_self_right] at hs; linarith,
                fun e => by rw [e, side_self_mid] at hs; linarith, hrp, hrA⟩
          · rintro ⟨hry, hrx, hrp, hrA⟩
            have hne := side_ne_zero_of_gp hA (Finset.mem_of_mem_erase hx)
              (Finset.mem_of_mem_erase hy) hrA hxy hrx.symm hry.symm
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inr ⟨⟨hrp, hrA⟩, hlt⟩
            · exact Or.inl ⟨⟨hrp, hrA⟩, hgt⟩
        rw [hun, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
          Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hp]
        omega
      have hA3 : 3 ≤ A.card := by
        have hsub : ({p, x, y} : Finset P) ⊆ A := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · exact hp
          · exact Finset.mem_of_mem_erase hx
          · exact Finset.mem_of_mem_erase hy
        have hc : ({p, x, y} : Finset P).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using hxy
          · simp [(Finset.ne_of_mem_erase hx).symm, (Finset.ne_of_mem_erase hy).symm]
        exact hc ▸ Finset.card_le_card hsub
      have hposA : (A.filter (fun r => 0 < side x y r)).card =
          Lpos.card + if 0 < side x y p then 1 else 0 := by
        have : A = insert p (A.erase p) := (Finset.insert_erase hp).symm
        conv_lhs => rw [this]
        rw [Finset.filter_insert]
        by_cases h1 : 0 < side x y p
        · rw [if_pos h1, if_pos h1, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg h1, if_neg h1, add_zero]
      have hnegA : (A.filter (fun r => side x y r < 0)).card =
          Lneg.card + if side x y p < 0 then 1 else 0 := by
        have : A = insert p (A.erase p) := (Finset.insert_erase hp).symm
        conv_lhs => rw [this]
        rw [Finset.filter_insert]
        by_cases h1 : side x y p < 0
        · rw [if_pos h1, if_pos h1, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg h1, if_neg h1, add_zero]
      have hposA' : (A'.filter (fun r => 0 < side x y r)).card =
          Lpos.card + if 0 < side x y p' then 1 else 0 := by
        dsimp only [A']
        rw [Finset.filter_insert]
        by_cases h1 : 0 < side x y p'
        · rw [if_pos h1, if_pos h1, Finset.card_insert_of_notMem (by simp [hp'_not_mem])]
        · rw [if_neg h1, if_neg h1, add_zero]
      have hnegA' : (A'.filter (fun r => side x y r < 0)).card =
          Lneg.card + if side x y p' < 0 then 1 else 0 := by
        dsimp only [A']
        rw [Finset.filter_insert]
        by_cases h1 : side x y p' < 0
        · rw [if_pos h1, if_pos h1, Finset.card_insert_of_notMem (by simp [hp'_not_mem])]
        · rw [if_neg h1, if_neg h1, add_zero]
      dsimp only [termA, termA']
      rw [hposA, hnegA, hposA', hnegA']
      rcases lt_or_gt_of_ne hsp with hp_neg | hp_pos <;>
        rcases lt_or_gt_of_ne hsp' with hp'_neg | hp'_pos
      · simp [hp_neg, hp'_neg, not_lt.mpr hp_neg.le, not_lt.mpr hp'_neg.le]
      · -- `side x y p < 0` and `0 < side x y p'`: swap `x` and `y`!
        have hsy1 : 0 < side y x p := by have : side y x p = -side x y p := by unfold side; ring
                                         linarith
        have hsy2 : side y x p' < 0 := by have : side y x p' = -side x y p' := by unfold side; ring
                                          linarith
        have hbound : A.card - 2 ≤ 2 * Lneg.card := by
          rcases lt_or_gt_of_ne (hsplit_ne y hy) with hly | hly
          · refine hsplit_pos.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
            intro z hz
            simp only [Finset.mem_filter] at hz
            simp only [Lneg, Finset.mem_filter]
            refine ⟨hz.1, ?_⟩
            have h1 := cramer_same_side ht huv (hu y hy) (hu x hx) (hu z hz.1) hsy1 hsy2
              (mul_neg_of_neg_of_pos hly hz.2)
            have : side y x z = -side x y z := by unfold side; ring
            linarith
          · refine hsplit_neg.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
            intro z hz
            simp only [Finset.mem_filter] at hz
            simp only [Lneg, Finset.mem_filter]
            refine ⟨hz.1, ?_⟩
            have h1 := cramer_same_side ht huv (hu y hy) (hu x hx) (hu z hz.1) hsy1 hsy2
              (mul_neg_of_pos_of_neg hly hz.2)
            have : side y x z = -side x y z := by unfold side; ring
            linarith
        simp only [hp_neg, hp'_pos, not_lt.mpr hp_neg.le, not_lt.mpr hp'_pos.le,
          ↓reduceIte, add_zero]
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      · -- `0 < side x y p` and `side x y p' < 0`
        have hbound : A.card - 2 ≤ 2 * Lpos.card := by
          rcases lt_or_gt_of_ne (hsplit_ne x hx) with hlx | hlx
          · refine hsplit_pos.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
            intro z hz
            simp only [Finset.mem_filter] at hz
            simp only [Lpos, Finset.mem_filter]
            exact ⟨hz.1, cramer_same_side ht huv (hu x hx) (hu y hy) (hu z hz.1) hp_pos hp'_neg
              (mul_neg_of_neg_of_pos hlx hz.2)⟩
          · refine hsplit_neg.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
            intro z hz
            simp only [Finset.mem_filter] at hz
            simp only [Lpos, Finset.mem_filter]
            exact ⟨hz.1, cramer_same_side ht huv (hu x hx) (hu y hy) (hu z hz.1) hp_pos hp'_neg
              (mul_neg_of_pos_of_neg hlx hz.2)⟩
        simp only [hp_pos, hp'_neg, not_lt.mpr hp_pos.le, not_lt.mpr hp'_neg.le,
          ↓reduceIte, add_zero]
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      · simp [hp_pos, hp'_pos, not_lt.mpr hp_pos.le, not_lt.mpr hp'_pos.le]
  have hterm_lt : ∀ x ∈ A.erase p, ∀ y ∈ A.erase p,
      side x y p * side x y p' < 0 → termA x y < termA' x y := by
    intro x hx y hy hflip
    have hxy : x ≠ y := fun e => by rw [e, side_self_left, zero_mul] at hflip; exact lt_irrefl 0 hflip
    let Lpos := (A.erase p).filter (fun r => 0 < side x y r)
    let Lneg := (A.erase p).filter (fun r => side x y r < 0)
    have hsumL : Lpos.card + Lneg.card = A.card - 3 := by
      have hdisj : Disjoint Lpos Lneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun : Lpos ∪ Lneg = ((A.erase p).erase x).erase y := by
        ext r
        simp only [Lpos, Lneg, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨⟨hrp, hrA⟩, hs⟩ | ⟨⟨hrp, hrA⟩, hs⟩)
          · refine ⟨fun e => by rw [e, side_self_right] at hs; linarith,
              fun e => by rw [e, side_self_mid] at hs; linarith, hrp, hrA⟩
          · refine ⟨fun e => by rw [e, side_self_right] at hs; linarith,
              fun e => by rw [e, side_self_mid] at hs; linarith, hrp, hrA⟩
        · rintro ⟨hry, hrx, hrp, hrA⟩
          have hne := side_ne_zero_of_gp hA (Finset.mem_of_mem_erase hx)
            (Finset.mem_of_mem_erase hy) hrA hxy hrx.symm hry.symm
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨⟨hrp, hrA⟩, hlt⟩
          · exact Or.inl ⟨⟨hrp, hrA⟩, hgt⟩
      rw [hun, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
        Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hp]
      omega
    have hcard_ge3 : 3 ≤ A.card := by
      have hsub : ({p, x, y} : Finset P) ⊆ A := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hp
        · exact Finset.mem_of_mem_erase hx
        · exact Finset.mem_of_mem_erase hy
      have hc : ({p, x, y} : Finset P).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hxy
        · simp [(Finset.ne_of_mem_erase hx).symm, (Finset.ne_of_mem_erase hy).symm]
      exact hc ▸ Finset.card_le_card hsub
    have hposA : (A.filter (fun r => 0 < side x y r)).card =
        Lpos.card + if 0 < side x y p then 1 else 0 := by
      have : A = insert p (A.erase p) := (Finset.insert_erase hp).symm
      conv_lhs => rw [this]
      rw [Finset.filter_insert]
      by_cases h1 : 0 < side x y p
      · rw [if_pos h1, if_pos h1, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg h1, if_neg h1, add_zero]
    have hnegA : (A.filter (fun r => side x y r < 0)).card =
        Lneg.card + if side x y p < 0 then 1 else 0 := by
      have : A = insert p (A.erase p) := (Finset.insert_erase hp).symm
      conv_lhs => rw [this]
      rw [Finset.filter_insert]
      by_cases h1 : side x y p < 0
      · rw [if_pos h1, if_pos h1, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg h1, if_neg h1, add_zero]
    have hposA' : (A'.filter (fun r => 0 < side x y r)).card =
        Lpos.card + if 0 < side x y p' then 1 else 0 := by
      dsimp only [A']
      rw [Finset.filter_insert]
      by_cases h1 : 0 < side x y p'
      · rw [if_pos h1, if_pos h1, Finset.card_insert_of_notMem (by simp [hp'_not_mem])]
      · rw [if_neg h1, if_neg h1, add_zero]
    have hnegA' : (A'.filter (fun r => side x y r < 0)).card =
        Lneg.card + if side x y p' < 0 then 1 else 0 := by
      dsimp only [A']
      rw [Finset.filter_insert]
      by_cases h1 : side x y p' < 0
      · rw [if_pos h1, if_pos h1, Finset.card_insert_of_notMem (by simp [hp'_not_mem])]
      · rw [if_neg h1, if_neg h1, add_zero]
    dsimp only [termA, termA']
    rw [hposA, hnegA, hposA', hnegA']
    have hsp : side x y p ≠ 0 := fun e => by rw [e, zero_mul] at hflip; exact lt_irrefl 0 hflip
    rcases lt_or_gt_of_ne hsp with hp_neg | hp_pos
    · have hp'_pos : 0 < side x y p' := by nlinarith
      have hsy1 : 0 < side y x p := by have : side y x p = -side x y p := by unfold side; ring
                                       linarith
      have hsy2 : side y x p' < 0 := by have : side y x p' = -side x y p' := by unfold side; ring
                                        linarith
      have hbound : A.card - 2 ≤ 2 * Lneg.card := by
        rcases lt_or_gt_of_ne (hsplit_ne y hy) with hly | hly
        · refine hsplit_pos.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
          intro z hz; simp only [Finset.mem_filter] at hz; simp only [Lneg, Finset.mem_filter]
          refine ⟨hz.1, ?_⟩
          have h1 := cramer_same_side ht huv (hu y hy) (hu x hx) (hu z hz.1) hsy1 hsy2
            (mul_neg_of_neg_of_pos hly hz.2)
          have : side y x z = -side x y z := by unfold side; ring
          linarith
        · refine hsplit_neg.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
          intro z hz; simp only [Finset.mem_filter] at hz; simp only [Lneg, Finset.mem_filter]
          refine ⟨hz.1, ?_⟩
          have h1 := cramer_same_side ht huv (hu y hy) (hu x hx) (hu z hz.1) hsy1 hsy2
            (mul_neg_of_pos_of_neg hly hz.2)
          have : side y x z = -side x y z := by unfold side; ring
          linarith
      simp only [hp_neg, hp'_pos, not_lt.mpr hp_neg.le, not_lt.mpr hp'_pos.le,
        ↓reduceIte, add_zero]
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    · have hp'_neg : side x y p' < 0 := by nlinarith
      have hbound : A.card - 2 ≤ 2 * Lpos.card := by
        rcases lt_or_gt_of_ne (hsplit_ne x hx) with hlx | hlx
        · refine hsplit_pos.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
          intro z hz; simp only [Finset.mem_filter] at hz; simp only [Lpos, Finset.mem_filter]
          exact ⟨hz.1, cramer_same_side ht huv (hu x hx) (hu y hy) (hu z hz.1) hp_pos hp'_neg
            (mul_neg_of_neg_of_pos hlx hz.2)⟩
        · refine hsplit_neg.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
          intro z hz; simp only [Finset.mem_filter] at hz; simp only [Lpos, Finset.mem_filter]
          exact ⟨hz.1, cramer_same_side ht huv (hu x hx) (hu y hy) (hu z hz.1) hp_pos hp'_neg
            (mul_neg_of_pos_of_neg hlx hz.2)⟩
      simp only [hp_pos, hp'_neg, not_lt.mpr hp_pos.le, not_lt.mpr hp'_neg.le,
        ↓reduceIte, add_zero]
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
  have hsc_le : score A ≤ score A' := by
    rw [hscA, hscA']
    refine Nat.add_le_add_left ?_ _
    exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm_le x hx y hy
  refine ⟨by omega, fun ⟨x₀, hx₀, y₀, hy₀, hflip⟩ => ?_⟩
  have hsc_lt : score A < score A' := by
    rw [hscA, hscA']
    refine Nat.add_lt_add_left ?_ _
    refine Finset.sum_lt_sum (fun x hx => Finset.sum_le_sum fun y hy => hterm_le x hx y hy) ?_
    refine ⟨x₀, hx₀, Finset.sum_lt_sum (fun y hy => hterm_le x₀ hx₀ y hy) ⟨y₀, hy₀, hterm_lt x₀ hx₀ y₀ hy₀ hflip⟩⟩
  omega

/-! ### Part 4: Minimal hull generators, supporting vectors, and halving rays -/

private lemma exists_supporting_vec {A S : Finset P}
    (hSA : S ⊆ A) (hcov : (A : Set P) ⊆ convexHull ℝ (S : Set P))
    (hmin : ∀ T ⊆ A, (A : Set P) ⊆ convexHull ℝ (T : Set P) → S.card ≤ T.card)
    {p : P} (hp : p ∈ S) (_hS2 : 2 ≤ S.card) :
    ∃ u : P, ∀ x ∈ A.erase p, dot u (x - p) < 0 := by
  have hp_not_mem : p ∉ convexHull ℝ ((S.erase p : Finset P) : Set P) := by
    intro hmem
    have hSsub : (S : Set P) ⊆ convexHull ℝ ((S.erase p : Finset P) : Set P) := by
      intro x hx
      by_cases hxp : x = p
      · exact hxp ▸ hmem
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxp, hx⟩))
    have hAcov : (A : Set P) ⊆ convexHull ℝ ((S.erase p : Finset P) : Set P) :=
      hcov.trans (convexHull_min hSsub (convex_convexHull ℝ _))
    have hle := hmin (S.erase p) ((Finset.erase_subset p S).trans hSA) hAcov
    have hlt : (S.erase p).card < S.card := Finset.card_erase_lt_of_mem hp
    omega
  have hcl : IsClosed (convexHull ℝ ((S.erase p : Finset P) : Set P)) :=
    (Finset.finite_toSet _).isClosed_convexHull ℝ
  obtain ⟨f, c, hfc, hfp⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hp_not_mem
  let u : P := mkP (f (mkP 1 0)) (f (mkP 0 1))
  have hf_eq : ∀ z : P, dot u z = f z := by
    intro z
    have hz : z = z 0 • mkP 1 0 + z 1 • mkP 0 1 := by
      ext i
      match i with
      | 0 => simp [mkP_zero]
      | 1 => simp [mkP_one]
    conv_rhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    unfold dot u
    simp only [mkP_zero, mkP_one]
    ring
  let C : Set P := {z : P | f z < f p ∨ z = p}
  have hC_conv : Convex ℝ C := by
    intro y hy z hz a b ha hb hab
    show f (a • y + b • z) < f p ∨ a • y + b • z = p
    rcases hy with hy | hyp <;> rcases hz with hz | hzp
    · left; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hsum : a * f p + b * f p = f p := by rw [← add_mul, hab, one_mul]
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1, zero_mul, one_mul, zero_add]; exact hz
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * f y < a * f p := mul_lt_mul_of_pos_left hy ha_pos
        have h2 : b * f z ≤ b * f p := mul_le_mul_of_nonneg_left hz.le hb
        linarith
    · rw [hzp]
      by_cases ha0 : a = 0
      · right; have hb1 : b = 1 := by linarith
        rw [ha0, hb1, zero_smul, one_smul, zero_add]
      · left; have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hsum : a * f p + b * f p = f p := by rw [← add_mul, hab, one_mul]
        have h1 : a * f y < a * f p := mul_lt_mul_of_pos_left hy ha_pos
        linarith
    · rw [hyp]
      by_cases hb0 : b = 0
      · right; have ha1 : a = 1 := by linarith
        rw [ha1, hb0, one_smul, zero_smul, add_zero]
      · left; have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hsum : a * f p + b * f p = f p := by rw [← add_mul, hab, one_mul]
        have h2 : b * f z < b * f p := mul_lt_mul_of_pos_left hz hb_pos
        linarith
    · right; rw [hyp, hzp, ← add_smul, hab, one_smul]
  have hSC : (S : Set P) ⊆ C := by
    intro z hz
    by_cases hzp : z = p
    · exact Or.inr hzp
    · left
      have hz_er : z ∈ convexHull ℝ ((S.erase p : Finset P) : Set P) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzp, hz⟩))
      exact (hfc z hz_er).trans hfp
  refine ⟨u, fun x hx => ?_⟩
  have hxA : x ∈ A := Finset.mem_of_mem_erase hx
  have hxp : x ≠ p := Finset.ne_of_mem_erase hx
  have hxC : x ∈ C := convexHull_min hSC hC_conv (hcov hxA)
  have hfx : f x < f p := hxC.resolve_right hxp
  have hsub : dot u (x - p) = f x - f p := by
    have := hf_eq (x - p)
    rw [map_sub] at this; exact this
  linarith

private lemma card_filter_orderEmb_lt {m : ℕ} {vals : Finset ℝ} (hcard : vals.card = m)
    (k : ℕ) (hk : k ≤ m) (c : ℝ)
    (hlo : ∀ i : Fin m, i.val < k → vals.orderEmbOfFin hcard i < c)
    (hhi : ∀ i : Fin m, k ≤ i.val → c < vals.orderEmbOfFin hcard i) :
    (vals.filter (· < c)).card = k ∧ (vals.filter (c < ·)).card = m - k := by
  let e := vals.orderEmbOfFin hcard
  have hlt : (vals.filter (· < c)).card = (Finset.univ.filter (fun i : Fin m => i.val < k)).card := by
    symm
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem vals hcard i, hlo i hi⟩
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro r hr
      simp only [Finset.mem_filter] at hr
      have hrange : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr.1
      obtain ⟨i, rfl⟩ := hrange
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
      by_contra hge
      have := hhi i (not_lt.mp hge)
      linarith [hr.2]
  have hgt : (vals.filter (c < ·)).card = (Finset.univ.filter (fun i : Fin m => k ≤ i.val)).card := by
    symm
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem vals hcard i, hhi i hi⟩
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro r hr
      simp only [Finset.mem_filter] at hr
      have hrange : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr.1
      obtain ⟨i, rfl⟩ := hrange
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
      by_contra hlt'
      have := hlo i (not_le.mp hlt')
      linarith [hr.2]
  have hfin_lt : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
    have hbij : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have hjk := Finset.mem_range.mp hj
        exact ⟨⟨j, lt_of_lt_of_le hjk hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hfin_ge : (Finset.univ.filter (fun i : Fin m => k ≤ i.val)).card = m - k := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => i.val < k))
        (Finset.univ.filter (fun i : Fin m => k ≤ i.val)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hun : (Finset.univ.filter (fun i : Fin m => i.val < k)) ∪
        (Finset.univ.filter (fun i : Fin m => k ≤ i.val)) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_fin, hfin_lt] at htot
    omega
  exact ⟨hlt.trans hfin_lt, hgt.trans hfin_ge⟩

private lemma exists_halving_ray_p {A : Finset P} (hA : GeneralPosition A) {p q u : P}
    (hp : p ∈ A) (hq : q ∈ A.erase p) (hu : ∀ x ∈ A.erase p, dot u (x - p) < 0)
    (hHpos : A.card - 2 ≤ 2 * ((A.erase p).filter (fun x => 0 < side p q x)).card)
    (hn4 : 4 ≤ A.card) :
    ∃ v : P,
      0 < dot u v ∧
      0 < side p q (p - v) ∧
      (∀ x ∈ A.erase p, side p (p + v) x ≠ 0) ∧
      A.card - 2 ≤ 2 * ((A.erase p).filter (fun x => 0 < side p (p + v) x)).card ∧
      A.card - 2 ≤ 2 * ((A.erase p).filter (fun x => side p (p + v) x < 0)).card ∧
      (∀ x ∈ A.erase p, 0 < side p (p - v) x → 0 < side p q x) := by
  have hinj : Set.InjOn (ang p u) (A.erase p) := by
    intro x hx y hy hxy
    by_contra hne
    have hs := side_ne_zero_of_gp hA hp (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
      (Finset.ne_of_mem_erase hx).symm (Finset.ne_of_mem_erase hy).symm hne
    have heq := side_eq_ang_diff p u x y (hu x hx).ne (hu y hy).ne
    rw [hxy, sub_self, mul_zero] at heq
    have hsq := dot_ne_zero_sq_pos (hu x hx).ne
    exact hs (by nlinarith)
  let vals : Finset ℝ := (A.erase p).image (ang p u)
  have hvals_card : vals.card = A.card - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hp]
  let e := vals.orderEmbOfFin hvals_card
  let k : ℕ := (A.card - 1) / 2
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hkm : k < A.card - 1 := by dsimp only [k]; omega
  let c_lo : ℝ := e ⟨k - 1, by omega⟩
  let c_hi : ℝ := e ⟨k, hkm⟩
  have hclo_hi : c_lo < c_hi := e.strictMono (by simp only [Fin.mk_lt_mk]; omega)
  let c : ℝ := (c_lo + c_hi) / 2
  have hlo : ∀ i : Fin (A.card - 1), i.val < k → e i < c := by
    intro i hi
    have hle : e i ≤ c_lo := e.monotone (Fin.le_def.mpr (by dsimp only; omega))
    dsimp only [c]; linarith
  have hhi : ∀ i : Fin (A.card - 1), k ≤ i.val → c < e i := by
    intro i hi
    have hle : c_hi ≤ e i := e.monotone (Fin.le_def.mpr (by dsimp only; omega))
    dsimp only [c]; linarith
  have hcards := card_filter_orderEmb_lt hvals_card k (le_of_lt hkm) c hlo hhi
  -- Show `c < ang p u q`
  have hq_mem : ang p u q ∈ vals := Finset.mem_image_of_mem _ hq
  have hq_range : ang p u q ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hq_mem
  obtain ⟨iq, hiq⟩ := hq_range
  have hH_eq : ((A.erase p).filter (fun x => 0 < side p q x)).card = iq.val := by
    have h1 : (A.erase p).filter (fun x => 0 < side p q x) =
        (A.erase p).filter (fun x => ang p u x < ang p u q) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hs⟩ => ⟨hx, (side_pos_iff_ang_lt (hu q hq) (hu x hx)).mp hs⟩,
        fun ⟨hx, ha⟩ => ⟨hx, (side_pos_iff_ang_lt (hu q hq) (hu x hx)).mpr ha⟩⟩
    rw [h1, ← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have himg : ((A.erase p).filter (fun x => ang p u x < ang p u q)).image (ang p u) =
        vals.filter (· < ang p u q) := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter, vals]
      constructor
      · rintro ⟨x, ⟨hx, ha⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, ha⟩
      · rintro ⟨⟨x, hx, rfl⟩, ha⟩; exact ⟨x, ⟨hx, ha⟩, rfl⟩
    rw [himg, ← hiq]
    have hlt_iq : (vals.filter (· < e iq)).card = (Finset.univ.filter (fun i : Fin (A.card - 1) => i.val < iq.val)).card := by
      symm
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem vals hvals_card i, e.strictMono hi⟩
      · intro i₁ _ i₂ _ h; exact e.injective h
      · intro r hr; simp only [Finset.mem_filter] at hr
        have hrg : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr.1
        obtain ⟨i, rfl⟩ := hrg
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, e.lt_iff_lt.mp hr.2⟩, rfl⟩
    rw [hlt_iq]
    have hbij : (Finset.univ.filter (fun i : Fin (A.card - 1) => i.val < iq.val)).card = (Finset.range iq.val).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj; have hjk := Finset.mem_range.mp hj
        exact ⟨⟨j, lt_trans hjk iq.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hiq_ge : k ≤ iq.val := by dsimp only [k]; omega
  have hc_lt_q : c < ang p u q := by rw [← hiq]; exact hhi iq hiq_ge
  -- Define `v = u - c • perp u` (so `w = -v = c • perp u - u`)
  let v : P := u - c • perp u
  have hsq : 0 < u 0 ^ 2 + u 1 ^ 2 := dot_ne_zero_sq_pos (hu q hq).ne
  have huv : 0 < dot u v := by
    have : dot u v = u 0 ^ 2 + u 1 ^ 2 := by
      dsimp only [v]; unfold dot perp
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]; ring
    linarith
  have hside_v : ∀ x ∈ A.erase p,
      side p (p + v) x = (-dot u (x - p)) * (ang p u x - c) := by
    intro x hx
    have hux : -dot u (x - p) ≠ 0 := neg_ne_zero.mpr (hu x hx).ne
    have hmul : (-dot u (x - p)) * (ang p u x - c) = dot (perp u) (x - p) + c * dot u (x - p) := by
      unfold ang; rw [mul_sub, mul_div_cancel₀ _ hux]; ring
    rw [hmul]
    dsimp only [v]; unfold side dot perp
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    ring
  have hside_negv : ∀ x ∈ A.erase p,
      side p (p - v) x = (-dot u (x - p)) * (c - ang p u x) := by
    intro x hx
    have h1 := hside_v x hx
    have h2 : side p (p - v) x = -side p (p + v) x := by
      unfold side; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
    linarith
  have hc_not_mem : ∀ x ∈ A.erase p, ang p u x ≠ c := by
    intro x hx hxc
    have hrg : ang p u x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨i, hi⟩ := hrg
    by_cases hik : i.val < k
    · have := hlo i hik; linarith
    · have := hhi i (not_lt.mp hik); linarith
  have hpos_card : ((A.erase p).filter (fun x => 0 < side p (p + v) x)).card = A.card - 1 - k := by
    have h1 : (A.erase p).filter (fun x => 0 < side p (p + v) x) =
        (A.erase p).filter (fun x => c < ang p u x) := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hs⟩; refine ⟨hx, ?_⟩
        have hux := hu x hx; rw [hside_v x hx] at hs; nlinarith
      · rintro ⟨hx, ha⟩; refine ⟨hx, ?_⟩
        have hux := hu x hx; rw [hside_v x hx]; nlinarith
    rw [h1, ← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have himg : ((A.erase p).filter (fun x => c < ang p u x)).image (ang p u) =
        vals.filter (c < ·) := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter, vals]
      exact ⟨fun ⟨x, ⟨hx, ha⟩, hr⟩ => ⟨⟨x, hx, hr⟩, hr ▸ ha⟩,
        fun ⟨⟨x, hx, hr⟩, ha⟩ => ⟨x, ⟨hx, hr.symm ▸ ha⟩, hr⟩⟩
    rw [himg, hcards.2]
  have hneg_card : ((A.erase p).filter (fun x => side p (p + v) x < 0)).card = k := by
    have h1 : (A.erase p).filter (fun x => side p (p + v) x < 0) =
        (A.erase p).filter (fun x => ang p u x < c) := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hs⟩; refine ⟨hx, ?_⟩
        have hux := hu x hx; rw [hside_v x hx] at hs; nlinarith
      · rintro ⟨hx, ha⟩; refine ⟨hx, ?_⟩
        have hux := hu x hx; rw [hside_v x hx]; nlinarith
    rw [h1, ← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have himg : ((A.erase p).filter (fun x => ang p u x < c)).image (ang p u) =
        vals.filter (· < c) := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter, vals]
      exact ⟨fun ⟨x, ⟨hx, ha⟩, hr⟩ => ⟨⟨x, hx, hr⟩, hr ▸ ha⟩,
        fun ⟨⟨x, hx, hr⟩, ha⟩ => ⟨x, ⟨hx, hr.symm ▸ ha⟩, hr⟩⟩
    rw [himg, hcards.1]
  refine ⟨v, huv, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hside_v q hq
    have h2 : side p q (p - v) = side p (p + v) q := by
      unfold side; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
    rw [h2, h1]
    exact mul_pos (by linarith [hu q hq]) (by linarith)
  · intro x hx
    rw [hside_v x hx]
    exact mul_ne_zero (by linarith [hu x hx]) (sub_ne_zero.mpr (hc_not_mem x hx))
  · rw [hpos_card]; dsimp only [k]; omega
  · rw [hneg_card]; dsimp only [k]; omega
  · intro x hx hsx
    rw [hside_negv x hx] at hsx
    have hax : ang p u x < c := by nlinarith [hu x hx]
    exact (side_pos_iff_ang_lt (hu q hq) (hu x hx)).mpr (lt_trans hax hc_lt_q)

private lemma exists_halving_ray_q {A : Finset P} (hA : GeneralPosition A) {p q u : P}
    (hq : q ∈ A) (hp : p ∈ A.erase q) (hu : ∀ x ∈ A.erase q, dot u (x - q) < 0)
    (hHpos : A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => 0 < side p q x)).card)
    (hn4 : 4 ≤ A.card) :
    ∃ v : P,
      0 < dot u v ∧
      0 < side p q (q - v) ∧
      (∀ x ∈ A.erase q, side q (q + v) x ≠ 0) ∧
      A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => 0 < side q (q + v) x)).card ∧
      A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => side q (q + v) x < 0)).card ∧
      (∀ x ∈ A.erase q, side q (q - v) x < 0 → 0 < side p q x) := by
  have hinj : Set.InjOn (ang q u) (A.erase q) := by
    intro x hx y hy hxy
    by_contra hne
    have hs := side_ne_zero_of_gp hA hq (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
      (Finset.ne_of_mem_erase hx).symm (Finset.ne_of_mem_erase hy).symm hne
    have heq := side_eq_ang_diff q u x y (hu x hx).ne (hu y hy).ne
    rw [hxy, sub_self, mul_zero] at heq
    have hsq := dot_ne_zero_sq_pos (hu x hx).ne
    exact hs (by nlinarith)
  let vals : Finset ℝ := (A.erase q).image (ang q u)
  have hvals_card : vals.card = A.card - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hq]
  let e := vals.orderEmbOfFin hvals_card
  let k : ℕ := (A.card - 1) / 2
  let k' : ℕ := A.card - 1 - k
  have hk'1 : 1 ≤ k' := by dsimp only [k', k]; omega
  have hk'm : k' < A.card - 1 := by dsimp only [k', k]; omega
  let c_lo : ℝ := e ⟨k' - 1, by omega⟩
  let c_hi : ℝ := e ⟨k', hk'm⟩
  have hclo_hi : c_lo < c_hi := e.strictMono (by simp only [Fin.mk_lt_mk]; omega)
  let c : ℝ := (c_lo + c_hi) / 2
  have hlo : ∀ i : Fin (A.card - 1), i.val < k' → e i < c := by
    intro i hi
    have hle : e i ≤ c_lo := e.monotone (Fin.le_def.mpr (by dsimp only; omega))
    dsimp only [c]; linarith
  have hhi : ∀ i : Fin (A.card - 1), k' ≤ i.val → c < e i := by
    intro i hi
    have hle : c_hi ≤ e i := e.monotone (Fin.le_def.mpr (by dsimp only; omega))
    dsimp only [c]; linarith
  have hcards := card_filter_orderEmb_lt hvals_card k' (le_of_lt hk'm) c hlo hhi
  -- Show `ang q u p < c`
  have hp_mem : ang q u p ∈ vals := Finset.mem_image_of_mem _ hp
  have hp_range : ang q u p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp_mem
  obtain ⟨ip, hip⟩ := hp_range
  have hH_eq : ((A.erase q).filter (fun x => 0 < side p q x)).card = A.card - 2 - ip.val := by
    have h1 : (A.erase q).filter (fun x => 0 < side p q x) =
        (A.erase q).filter (fun x => ang q u p < ang q u x) := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hs⟩
        have hs' : 0 < side q x p := by have : side q x p = side p q x := by unfold side; ring
                                        linarith
        exact ⟨hx, (side_pos_iff_ang_lt (hu x hx) (hu p hp)).mp hs'⟩
      · rintro ⟨hx, ha⟩
        have hs' := (side_pos_iff_ang_lt (hu x hx) (hu p hp)).mpr ha
        have : side q x p = side p q x := by unfold side; ring
        exact ⟨hx, by linarith⟩
    rw [h1, ← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have himg : ((A.erase q).filter (fun x => ang q u p < ang q u x)).image (ang q u) =
        vals.filter (ang q u p < ·) := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter, vals]
      exact ⟨fun ⟨x, ⟨hx, ha⟩, hr⟩ => ⟨⟨x, hx, hr⟩, hr ▸ ha⟩,
        fun ⟨⟨x, hx, hr⟩, ha⟩ => ⟨x, ⟨hx, hr.symm ▸ ha⟩, hr⟩⟩
    rw [himg, ← hip]
    have hgt_ip : (vals.filter (e ip < ·)).card =
        (Finset.univ.filter (fun i : Fin (A.card - 1) => ip.val < i.val)).card := by
      symm
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem vals hvals_card i, e.strictMono hi⟩
      · intro i₁ _ i₂ _ h; exact e.injective h
      · intro r hr; simp only [Finset.mem_filter] at hr
        have hrg : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr.1
        obtain ⟨i, rfl⟩ := hrg
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, e.lt_iff_lt.mp hr.2⟩, rfl⟩
    rw [hgt_ip]
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (A.card - 1) => i.val ≤ ip.val))
        (Finset.univ.filter (fun i : Fin (A.card - 1) => ip.val < i.val)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hun : (Finset.univ.filter (fun i : Fin (A.card - 1) => i.val ≤ ip.val)) ∪
        (Finset.univ.filter (fun i : Fin (A.card - 1) => ip.val < i.val)) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hle_card : (Finset.univ.filter (fun i : Fin (A.card - 1) => i.val ≤ ip.val)).card = ip.val + 1 := by
      have hbij : (Finset.univ.filter (fun i : Fin (A.card - 1) => i.val ≤ ip.val)).card =
          (Finset.range (ip.val + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro j hj; have hjk := Finset.mem_range.mp hj
          exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j ≤ ip.val by omega⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_fin, hle_card] at htot
    omega
  have hip_lt : ip.val < k' := by dsimp only [k', k]; omega
  have hp_lt_c : ang q u p < c := by rw [← hip]; exact hlo ip hip_lt
  let v : P := u - c • perp u
  have hsq : 0 < u 0 ^ 2 + u 1 ^ 2 := dot_ne_zero_sq_pos (hu p hp).ne
  have huv : 0 < dot u v := by
    have : dot u v = u 0 ^ 2 + u 1 ^ 2 := by
      dsimp only [v]; unfold dot perp
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]; ring
    linarith
  have hside_v : ∀ x ∈ A.erase q,
      side q (q + v) x = (-dot u (x - q)) * (ang q u x - c) := by
    intro x hx
    have hux : -dot u (x - q) ≠ 0 := neg_ne_zero.mpr (hu x hx).ne
    have hmul : (-dot u (x - q)) * (ang q u x - c) = dot (perp u) (x - q) + c * dot u (x - q) := by
      unfold ang; rw [mul_sub, mul_div_cancel₀ _ hux]; ring
    rw [hmul]
    dsimp only [v]; unfold side dot perp
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
    ring
  have hside_negv : ∀ x ∈ A.erase q,
      side q (q - v) x = (-dot u (x - q)) * (c - ang q u x) := by
    intro x hx
    have h1 := hside_v x hx
    have h2 : side q (q - v) x = -side q (q + v) x := by
      unfold side; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
    linarith
  have hc_not_mem : ∀ x ∈ A.erase q, ang q u x ≠ c := by
    intro x hx hxc
    have hrg : ang q u x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨i, hi⟩ := hrg
    by_cases hik : i.val < k'
    · have := hlo i hik; linarith
    · have := hhi i (not_lt.mp hik); linarith
  have hpos_card : ((A.erase q).filter (fun x => 0 < side q (q + v) x)).card = A.card - 1 - k' := by
    have h1 : (A.erase q).filter (fun x => 0 < side q (q + v) x) =
        (A.erase q).filter (fun x => c < ang q u x) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hs⟩ => ⟨hx, by rw [hside_v x hx] at hs; nlinarith [hu x hx]⟩,
        fun ⟨hx, ha⟩ => ⟨hx, by rw [hside_v x hx]; nlinarith [hu x hx]⟩⟩
    rw [h1, ← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have himg : ((A.erase q).filter (fun x => c < ang q u x)).image (ang q u) =
        vals.filter (c < ·) := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter, vals]
      exact ⟨fun ⟨x, ⟨hx, ha⟩, hr⟩ => ⟨⟨x, hx, hr⟩, hr ▸ ha⟩,
        fun ⟨⟨x, hx, hr⟩, ha⟩ => ⟨x, ⟨hx, hr.symm ▸ ha⟩, hr⟩⟩
    rw [himg, hcards.2]
  have hneg_card : ((A.erase q).filter (fun x => side q (q + v) x < 0)).card = k' := by
    have h1 : (A.erase q).filter (fun x => side q (q + v) x < 0) =
        (A.erase q).filter (fun x => ang q u x < c) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hs⟩ => ⟨hx, by rw [hside_v x hx] at hs; nlinarith [hu x hx]⟩,
        fun ⟨hx, ha⟩ => ⟨hx, by rw [hside_v x hx]; nlinarith [hu x hx]⟩⟩
    rw [h1, ← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have himg : ((A.erase q).filter (fun x => ang q u x < c)).image (ang q u) =
        vals.filter (· < c) := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter, vals]
      exact ⟨fun ⟨x, ⟨hx, ha⟩, hr⟩ => ⟨⟨x, hx, hr⟩, hr ▸ ha⟩,
        fun ⟨⟨x, hx, hr⟩, ha⟩ => ⟨x, ⟨hx, hr.symm ▸ ha⟩, hr⟩⟩
    rw [himg, hcards.1]
  refine ⟨v, huv, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hside_v p hp
    have h2 : side p q (q - v) = -side q (q + v) p := by
      unfold side; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
    rw [h2, h1]
    have : (-dot u (p - q)) * (ang q u p - c) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [hu p hp]) (by linarith)
    linarith
  · intro x hx
    rw [hside_v x hx]
    exact mul_ne_zero (by linarith [hu x hx]) (sub_ne_zero.mpr (hc_not_mem x hx))
  · rw [hpos_card]; dsimp only [k', k]; omega
  · rw [hneg_card]; dsimp only [k', k]; omega
  · intro x hx hsx
    rw [hside_negv x hx] at hsx
    have hax : c < ang q u x := by nlinarith [hu x hx]
    have hs' := (side_pos_iff_ang_lt (hu x hx) (hu p hp)).mpr (lt_trans hp_lt_c hax)
    have : side q x p = side p q x := by unfold side; ring
    linarith

private lemma halving_rays_cross {A : Finset P} {p q r₀ wp wq : P}
    (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q)
    (hr₀ : r₀ ∈ A) (hr₀_neg : side p q r₀ < 0)
    (hwp : 0 < side p q (p + wp)) (hwq : 0 < side p q (q + wq))
    (hRp_card : A.card - 2 ≤ 2 * ((A.erase p).filter (fun x => 0 < side p (p + wp) x)).card)
    (hRq_card : A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => side q (q + wq) x < 0)).card)
    (hRp_H : ∀ x ∈ A.erase p, 0 < side p (p + wp) x → 0 < side p q x)
    (hRq_H : ∀ x ∈ A.erase q, side q (q + wq) x < 0 → 0 < side p q x) :
    0 < det2 wp wq := by
  by_contra hle
  push Not at hle
  let Rp := (A.erase p).filter (fun x => 0 < side p (p + wp) x)
  let Rq := (A.erase q).filter (fun x => side q (q + wq) x < 0)
  have hdisj : Disjoint Rp Rq := by
    rw [Finset.disjoint_left]
    intro z hzp hzq
    simp only [Rp, Rq, Finset.mem_filter] at hzp hzq
    have hzp_pos : 0 < side p q z := hRp_H z hzp.1 hzp.2
    -- Pure algebraic identity:
    -- `side p q (q + wq) * side p (p + wp) z - side p q (p + wp) * side q (q + wq) z`
    -- `= side p q z * det2 wp wq - side p q (p + wp) * side p q (q + wq)`
    have hid : side p q (q + wq) * side p (p + wp) z -
        side p q (p + wp) * side q (q + wq) z =
        side p q z * det2 wp wq - side p q (p + wp) * side p q (q + wq) := by
      unfold side det2; simp only [PiLp.add_apply]; ring
    have hL : 0 < side p q (q + wq) * side p (p + wp) z -
        side p q (p + wp) * side q (q + wq) z := by
      have h1 : 0 < side p q (q + wq) * side p (p + wp) z := mul_pos hwq hzp.2
      have h2 : side p q (p + wp) * side q (q + wq) z < 0 := mul_neg_of_pos_of_neg hwp hzq.2
      linarith
    have hR : side p q z * det2 wp wq - side p q (p + wp) * side p q (q + wq) < 0 := by
      have h1 : side p q z * det2 wp wq ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hzp_pos.le hle
      have h2 : 0 < side p q (p + wp) * side p q (q + wq) := mul_pos hwp hwq
      linarith
    linarith
  have hdisj3 : Disjoint (Rp ∪ Rq) ({p, q, r₀} : Finset P) := by
    rw [Finset.disjoint_left]
    intro z hz h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    simp only [Finset.mem_union, Rp, Rq, Finset.mem_filter] at hz
    rcases hz with ⟨hzp, hsp⟩ | ⟨hzq, hsq⟩
    · have hH := hRp_H z hzp hsp
      rcases h3 with rfl | rfl | rfl
      · rw [side_self_mid] at hH; linarith
      · rw [side_self_right] at hH; linarith
      · linarith
    · have hH := hRq_H z hzq hsq
      rcases h3 with rfl | rfl | rfl
      · rw [side_self_mid] at hH; linarith
      · rw [side_self_right] at hH; linarith
      · linarith
  have hr₀p : r₀ ≠ p := fun e => by rw [e, side_self_mid] at hr₀_neg; linarith
  have hr₀q : r₀ ≠ q := fun e => by rw [e, side_self_right] at hr₀_neg; linarith
  have hcard3 : ({p, q, r₀} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hr₀q.symm
    · simp [hpq, hr₀p.symm]
  have hsub : (Rp ∪ Rq) ∪ {p, q, r₀} ⊆ A := by
    intro z hz
    simp only [Finset.mem_union, Rp, Rq, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at hz
    rcases hz with (⟨hzp, _⟩ | ⟨hzq, _⟩) | (rfl | rfl | rfl)
    · exact Finset.mem_of_mem_erase hzp
    · exact Finset.mem_of_mem_erase hzq
    · exact hp
    · exact hq
    · exact hr₀
  have hleA := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj, hcard3] at hleA
  dsimp only [Rp, Rq] at hleA
  omega

private lemma exists_large_avoiding_lines (A : Finset P) (hA : GeneralPosition A)
    {p q vp vq : P} (hp : p ∈ A) (hq : q ∈ A) (M₀ : ℝ) :
    ∃ M : ℝ, M₀ < M ∧
      (∀ x ∈ A.erase p, ∀ y ∈ A.erase p, x ≠ y → side x y (p + M • vp) ≠ 0) ∧
      (∀ x ∈ A.erase q, ∀ y ∈ A.erase q, x ≠ y → side x y (q + M • vq) ≠ 0) := by
  let rootOf (a b c d : P) : ℝ :=
    if det2 (b - a) d = 0 then 0 else -side a b c / det2 (b - a) d
  let bad1 : Finset ℝ :=
    ((A.erase p) ×ˢ (A.erase p)).image (fun xy => rootOf xy.1 xy.2 p vp)
  let bad2 : Finset ℝ :=
    ((A.erase q) ×ˢ (A.erase q)).image (fun xy => rootOf xy.1 xy.2 q vq)
  let bad : Finset ℝ := bad1 ∪ bad2
  let M : ℝ := max (M₀ + 1) (if h : bad.Nonempty then bad.max' h + 1 else M₀ + 1)
  have hM0 : M₀ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_gt : ∀ r ∈ bad, r < M := by
    intro r hr
    have hne : bad.Nonempty := ⟨r, hr⟩
    have hle : r ≤ bad.max' hne := Finset.le_max' bad r hr
    have hle2 : bad.max' hne + 1 ≤ M := by
      dsimp only [M]; rw [dif_pos hne]; exact le_max_right _ _
    linarith
  refine ⟨M, hM0, ?_, ?_⟩
  · intro x hx y hy hxy h0
    have hsp : side x y p ≠ 0 := side_ne_zero_of_gp hA (Finset.mem_of_mem_erase hx)
      (Finset.mem_of_mem_erase hy) hp hxy (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy)
    have hlin : side x y (p + M • vp) = side x y p + M * det2 (y - x) vp := by
      unfold side det2; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hlin] at h0
    have hdt : det2 (y - x) vp ≠ 0 := by intro hd; rw [hd, mul_zero, add_zero] at h0; exact hsp h0
    have hMeq : M = rootOf x y p vp := by
      dsimp only [rootOf]; rw [if_neg hdt]; field_simp [hdt]; linarith
    have hmem : rootOf x y p vp ∈ bad :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
    linarith [hM_gt _ hmem]
  · intro x hx y hy hxy h0
    have hsq : side x y q ≠ 0 := side_ne_zero_of_gp hA (Finset.mem_of_mem_erase hx)
      (Finset.mem_of_mem_erase hy) hq hxy (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy)
    have hlin : side x y (q + M • vq) = side x y q + M * det2 (y - x) vq := by
      unfold side det2; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hlin] at h0
    have hdt : det2 (y - x) vq ≠ 0 := by intro hd; rw [hd, mul_zero, add_zero] at h0; exact hsq h0
    have hMeq : M = rootOf x y q vq := by
      dsimp only [rootOf]; rw [if_neg hdt]; field_simp [hdt]; linarith
    have hmem : rootOf x y q vq ∈ bad :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
    linarith [hM_gt _ hmem]

private lemma gp_insert_p' {A : Finset P} (hA : GeneralPosition A) {p p' : P}
    (hM_p : ∀ x ∈ A.erase p, ∀ y ∈ A.erase p, x ≠ y → side x y p' ≠ 0) :
    GeneralPosition (insert p' (A.erase p)) := by
  refine gp_of_forall_side_ne_zero fun x hx y hy z hz hxy hxz hyz => ?_
  rw [Finset.mem_insert] at hx hy hz
  by_cases hxp' : x = p'
  · rw [hxp'] at hxy hxz ⊢
    have hy' : y ∈ A.erase p := hy.resolve_left hxy.symm
    have hz' : z ∈ A.erase p := hz.resolve_left hxz.symm
    have hrot : side p' y z = side y z p' := by unfold side; ring
    rw [hrot]; exact hM_p y hy' z hz' hyz
  · have hx' : x ∈ A.erase p := hx.resolve_left hxp'
    by_cases hyp' : y = p'
    · rw [hyp'] at hyz ⊢
      have hz' : z ∈ A.erase p := hz.resolve_left hyz.symm
      have hrot : side x p' z = -side x z p' := by unfold side; ring
      rw [hrot]; exact neg_ne_zero.mpr (hM_p x hx' z hz' hxz)
    · have hy' : y ∈ A.erase p := hy.resolve_left hyp'
      by_cases hzp' : z = p'
      · rw [hzp']; exact hM_p x hx' y hy' hxy
      · have hz' : z ∈ A.erase p := hz.resolve_left hzp'
        exact side_ne_zero_of_gp hA (Finset.mem_of_mem_erase hx')
          (Finset.mem_of_mem_erase hy') (Finset.mem_of_mem_erase hz') hxy hxz hyz

private lemma gp_insert_q' {A : Finset P} (hA : GeneralPosition A) {p q p' q' : P}
    (hM_p : ∀ x ∈ A.erase p, ∀ y ∈ A.erase p, x ≠ y → side x y p' ≠ 0)
    (hM_q : ∀ x ∈ A.erase q, ∀ y ∈ A.erase q, x ≠ y → side x y q' ≠ 0)
    (hside_p'q'_pos : ∀ z ∈ A, 0 < side p' q' z) :
    GeneralPosition (insert q' (insert p' ((A.erase q).erase p))) := by
  have hS0_q : ∀ w ∈ (A.erase q).erase p, w ∈ A.erase q := fun _ hw => Finset.mem_of_mem_erase hw
  have hS0_A : ∀ w ∈ (A.erase q).erase p, w ∈ A := fun _ hw => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
  have hgp1 : GeneralPosition (insert p' (A.erase p)) := gp_insert_p' hA hM_p
  have hsub1 : ∀ w ∈ insert p' ((A.erase q).erase p), w ∈ insert p' (A.erase p) := by
    intro w hw; rw [Finset.mem_insert] at hw ⊢
    rcases hw with rfl | hw
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, hS0_A w hw⟩)
  refine gp_of_forall_side_ne_zero fun x hx y hy z hz hxy hxz hyz => ?_
  rw [Finset.mem_insert] at hx hy hz
  by_cases hxq' : x = q'
  · rw [hxq'] at hxy hxz ⊢
    have hy1 := Finset.mem_insert.mp (hy.resolve_left hxy.symm)
    have hz1 := Finset.mem_insert.mp (hz.resolve_left hxz.symm)
    by_cases hyp' : y = p'
    · rw [hyp'] at hyz ⊢
      have hz0 := hz1.resolve_left hyz.symm
      have : side q' p' z = -side p' q' z := by unfold side; ring
      rw [this]; exact neg_ne_zero.mpr (hside_p'q'_pos z (hS0_A z hz0)).ne'
    · have hy0 := hy1.resolve_left hyp'
      by_cases hzp' : z = p'
      · rw [hzp']; have : side q' y p' = side p' q' y := by unfold side; ring
        rw [this]; exact (hside_p'q'_pos y (hS0_A y hy0)).ne'
      · have hz0 := hz1.resolve_left hzp'
        have : side q' y z = side y z q' := by unfold side; ring
        rw [this]; exact hM_q y (hS0_q y hy0) z (hS0_q z hz0) hyz
  · have hx1 := hx.resolve_left hxq'
    by_cases hyq' : y = q'
    · rw [hyq'] at hxy hyz ⊢
      have hx1' := Finset.mem_insert.mp hx1
      have hz1 := Finset.mem_insert.mp (hz.resolve_left hyz.symm)
      by_cases hxp' : x = p'
      · rw [hxp'] at hxz ⊢
        have hz0 := hz1.resolve_left hxz.symm
        exact (hside_p'q'_pos z (hS0_A z hz0)).ne'
      · have hx0 := hx1'.resolve_left hxp'
        by_cases hzp' : z = p'
        · rw [hzp']; have : side x q' p' = -side p' q' x := by unfold side; ring
          rw [this]; exact neg_ne_zero.mpr (hside_p'q'_pos x (hS0_A x hx0)).ne'
        · have hz0 := hz1.resolve_left hzp'
          have : side x q' z = -side x z q' := by unfold side; ring
          rw [this]; exact neg_ne_zero.mpr (hM_q x (hS0_q x hx0) z (hS0_q z hz0) hxz)
    · have hy1 := hy.resolve_left hyq'
      by_cases hzq' : z = q'
      · rw [hzq'] at hxz hyz ⊢
        have hx1' := Finset.mem_insert.mp hx1
        have hy1' := Finset.mem_insert.mp hy1
        by_cases hxp' : x = p'
        · rw [hxp'] at hxy ⊢
          have hy0 := hy1'.resolve_left hxy.symm
          have : side p' y q' = -side p' q' y := by unfold side; ring
          rw [this]; exact neg_ne_zero.mpr (hside_p'q'_pos y (hS0_A y hy0)).ne'
        · have hx0 := hx1'.resolve_left hxp'
          by_cases hyp' : y = p'
          · rw [hyp']; have : side x p' q' = side p' q' x := by unfold side; ring
            rw [this]; exact (hside_p'q'_pos x (hS0_A x hx0)).ne'
          · have hy0 := hy1'.resolve_left hyp'
            exact hM_q x (hS0_q x hx0) y (hS0_q y hy0) hxy
      · have hz1 := hz.resolve_left hzq'
        exact side_ne_zero_of_gp hgp1 (hsub1 x hx1) (hsub1 y hy1) (hsub1 z hz1) hxy hxz hyz

private lemma side_p'q'_identity (p q vp vq z : P) (D M : ℝ)
    (hdp' : side p q (p + (-vp)) = D) (hdq' : side p q (q + (-vq)) = D) :
    D * side (p + M • vp) (q + M • vq) z =
      (D + M * det2 (-vp) (-vq)) * (side p q z + M * D) := by
  have hv_diff : D • (vq - vp) = det2 (-vp) (-vq) • (q - p) := by
    ext i
    match i with
    | 0 =>
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      unfold side at hdp' hdq'
      unfold det2
      simp only [PiLp.add_apply, PiLp.neg_apply] at hdp' hdq' ⊢
      linear_combination -(vq 0) * hdp' + (vp 0) * hdq'
    | 1 =>
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      unfold side at hdp' hdq'
      unfold det2
      simp only [PiLp.add_apply, PiLp.neg_apply] at hdp' hdq' ⊢
      linear_combination -(vq 1) * hdp' + (vp 1) * hdq'
  have h0 := congrArg (fun w : P => w 0) hv_diff
  have h1 := congrArg (fun w : P => w 1) hv_diff
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
  unfold side at hdp' ⊢
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hdp' ⊢
  linear_combination M * (z 1 - p 1 - M * vp 1) * h0 - M * (z 0 - p 0 - M * vp 0) * h1 +
    M * (D + M * det2 (-vp) (-vq)) * hdp'

private lemma dot_uq_p'_neg {A : Finset P} {p q uq r₀ p' : P}
    (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q)
    (huq : ∀ x ∈ A.erase q, dot uq (x - q) < 0)
    (hr₀ : r₀ ∈ A) (hr₀_neg : side p q r₀ < 0)
    (hHpos_q : A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => 0 < side p q x)).card)
    (hn4 : 4 ≤ A.card)
    (hno_flip1 : ∀ x ∈ A.erase p, ∀ y ∈ A.erase p, x ≠ y → 0 < side x y p * side x y p') :
    dot uq (p' - q) < 0 := by
  have hq_erase : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hp_erase : p ∈ A.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
  have hHpos_ne : ((A.erase q).filter (fun x => 0 < side p q x)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨y₁, hy₁⟩ := hHpos_ne
  simp only [Finset.mem_filter] at hy₁
  have hy₁_ang : ang q uq p < ang q uq y₁ := by
    have hs' : 0 < side q y₁ p := by
      have : side q y₁ p = side p q y₁ := by unfold side; ring
      linarith [hy₁.2]
    exact (side_pos_iff_ang_lt (huq y₁ hy₁.1) (huq p hp_erase)).mp hs'
  have hr₀_erase : r₀ ∈ A.erase q :=
    Finset.mem_erase.mpr ⟨fun e => by rw [e, side_self_right] at hr₀_neg; linarith, hr₀⟩
  have hr₀_ang : ang q uq r₀ < ang q uq p := by
    have hs' : 0 < side q p r₀ := by
      have : side q p r₀ = -side p q r₀ := by unfold side; ring
      linarith
    exact (side_pos_iff_ang_lt (huq p hp_erase) (huq r₀ hr₀_erase)).mp hs'
  obtain ⟨ymin, hymin, hymin_le⟩ := Finset.exists_min_image (A.erase q) (ang q uq) ⟨p, hp_erase⟩
  obtain ⟨ymax, hymax, hymax_ge⟩ := Finset.exists_max_image (A.erase q) (ang q uq) ⟨p, hp_erase⟩
  have hymin_lt_p : ang q uq ymin < ang q uq p := lt_of_le_of_lt (hymin_le r₀ hr₀_erase) hr₀_ang
  have hp_lt_ymax : ang q uq p < ang q uq ymax := lt_of_lt_of_le hy₁_ang (hymax_ge y₁ hy₁.1)
  have hymin_ne_p : ymin ≠ p := fun e => by rw [e] at hymin_lt_p; exact lt_irrefl _ hymin_lt_p
  have hymax_ne_p : ymax ≠ p := fun e => by rw [e] at hp_lt_ymax; exact lt_irrefl _ hp_lt_ymax
  have hymin_ep : ymin ∈ A.erase p := Finset.mem_erase.mpr ⟨hymin_ne_p, Finset.mem_of_mem_erase hymin⟩
  have hymax_ep : ymax ∈ A.erase p := Finset.mem_erase.mpr ⟨hymax_ne_p, Finset.mem_of_mem_erase hymax⟩
  have hs_max_min : 0 < side q ymax ymin :=
    (side_pos_iff_ang_lt (huq ymax hymax) (huq ymin hymin)).mpr (lt_trans hymin_lt_p hp_lt_ymax)
  have hs_max_p : 0 < side q ymax p :=
    (side_pos_iff_ang_lt (huq ymax hymax) (huq p hp_erase)).mpr hp_lt_ymax
  have hs_min_p : side q ymin p < 0 := by
    have : 0 < side q p ymin := (side_pos_iff_ang_lt (huq p hp_erase) (huq ymin hymin)).mpr hymin_lt_p
    have hsw : side q p ymin = -side q ymin p := by unfold side; ring
    linarith
  have hs_max_p' : 0 < side q ymax p' := by
    have := hno_flip1 q hq_erase ymax hymax_ep (Finset.ne_of_mem_erase hymax).symm
    nlinarith
  have hs_p'_min : 0 < side q p' ymin := by
    have := hno_flip1 q hq_erase ymin hymin_ep (Finset.ne_of_mem_erase hymin).symm
    have h1 : side q ymin p' < 0 := by nlinarith
    have h2 : side q p' ymin = -side q ymin p' := by unfold side; ring
    linarith
  have hcramer : side q ymax ymin * dot uq (p' - q) =
      side q ymax p' * dot uq (ymin - q) + side q p' ymin * dot uq (ymax - q) := by
    unfold side dot; simp only [PiLp.sub_apply]; ring
  have hneg_rhs : side q ymax p' * dot uq (ymin - q) + side q p' ymin * dot uq (ymax - q) < 0 := by
    have h1 : side q ymax p' * dot uq (ymin - q) < 0 := mul_neg_of_pos_of_neg hs_max_p' (huq ymin hymin)
    have h2 : side q p' ymin * dot uq (ymax - q) < 0 := mul_neg_of_pos_of_neg hs_p'_min (huq ymax hymax)
    linarith
  nlinarith

private lemma jump2_contradiction {A : Finset P} (hA : GeneralPosition A)
    (hminA : ∀ B : Finset P, GeneralPosition B → B.card = A.card → rectCross A ≤ rectCross B)
    {p q uq vp vq r₀ : P} {D M : ℝ}
    (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q)
    (huq : ∀ x ∈ A.erase q, dot uq (x - q) < 0)
    (hr₀ : r₀ ∈ A) (hr₀_neg : side p q r₀ < 0)
    (hD : 0 < D) (huq_vq : 0 < dot uq vq) (hwq_D : side p q (q + (-vq)) = D)
    (hvq_ne : ∀ x ∈ A.erase q, side q (q + vq) x ≠ 0)
    (hvq_pos_card : A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => 0 < side q (q + vq) x)).card)
    (hvq_neg_card : A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => side q (q + vq) x < 0)).card)
    (hcross : 0 < det2 (-vp) (-vq)) (hM_pos : 0 < M)
    (hM_p : ∀ x ∈ A.erase p, ∀ y ∈ A.erase p, x ≠ y → side x y (p + M • vp) ≠ 0)
    (hM_q : ∀ x ∈ A.erase q, ∀ y ∈ A.erase q, x ≠ y → side x y (q + M • vq) ≠ 0)
    (hp'_not_A : p + M • vp ∉ A.erase p)
    (hA₁_card : (insert (p + M • vp) (A.erase p)).card = A.card)
    (hA₁_gp : GeneralPosition (insert (p + M • vp) (A.erase p)))
    (hle1 : rectCross (insert (p + M • vp) (A.erase p)) ≤ rectCross A)
    (hno_flip1 : ∀ x ∈ A.erase p, ∀ y ∈ A.erase p, x ≠ y → 0 < side x y p * side x y (p + M • vp))
    (hside_p'q'_pos : ∀ z ∈ A, 0 < side (p + M • vp) (q + M • vq) z)
    (huq_p' : dot uq ((p + M • vp) - q) < 0) : False := by
  let p' : P := p + M • vp
  let q' : P := q + M • vq
  let A₁ : Finset P := insert p' (A.erase p)
  let A₂ : Finset P := insert q' (A₁.erase q)
  have hq_erase : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hp_erase : p ∈ A.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
  have hq_A₁ : q ∈ A₁ := Finset.mem_insert_of_mem hq_erase
  have herase_A₁_q : A₁.erase q = insert p' ((A.erase q).erase p) := by
    ext x
    simp only [A₁, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxq, rfl | ⟨hxp, hxA⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxp, hxq, hxA⟩
    · rintro (rfl | ⟨hxp, hxq, hxA⟩)
      · exact ⟨fun e => hp'_not_A (show p' ∈ A.erase p from e ▸ hq_erase), Or.inl rfl⟩
      · exact ⟨hxq, Or.inr ⟨hxp, hxA⟩⟩
  have huq_A₁ : ∀ x ∈ A₁.erase q, dot uq (x - q) < 0 := by
    rw [herase_A₁_q]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_erase] at hx
    rcases hx with rfl | ⟨_, hxq, hxA⟩
    · exact huq_p'
    · exact huq x (Finset.mem_erase.mpr ⟨hxq, hxA⟩)
  have hq'_not_A₁ : q' ∉ A₁.erase q := fun hmem => by
    have h1 := huq_A₁ q' hmem
    have h2 : dot uq (q' - q) = M * dot uq vq := by
      dsimp only [q']; unfold dot; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    nlinarith
  have hA₂_card : A₂.card = A.card := by
    dsimp only [A₂]; rw [Finset.card_insert_of_notMem hq'_not_A₁, Finset.card_erase_add_one hq_A₁, hA₁_card]
  have hA₂_gp : GeneralPosition A₂ := by
    dsimp only [A₂]; rw [herase_A₁_q]
    exact gp_insert_q' hA hM_p hM_q hside_p'q'_pos
  have hsp_vq : side q (q + vq) p < 0 := by
    have : side q (q + vq) p = -side p q (q + (-vq)) := by
      unfold side; simp only [PiLp.add_apply, PiLp.neg_apply]; ring
    rw [this, hwq_D]; linarith
  have hsp'_vq : side q (q + vq) p' < 0 := by
    have h1 : side q (q + vq) p' = side q (q + vq) p - M * det2 (-vp) (-vq) := by
      dsimp only [p']; unfold side det2
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    nlinarith
  have hvq_ne_A₁ : ∀ x ∈ A₁.erase q, side q (q + vq) x ≠ 0 := by
    rw [herase_A₁_q]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_erase] at hx
    rcases hx with rfl | ⟨_, hxq, hxA⟩
    · exact hsp'_vq.ne
    · exact hvq_ne x (Finset.mem_erase.mpr ⟨hxq, hxA⟩)
  have hbase_p'_not_mem : p' ∉ (A.erase q).erase p := fun h => hp'_not_A (Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp h).1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)⟩)
  have hvq_pos_A₁ : A₁.card - 2 ≤ 2 * ((A₁.erase q).filter (fun x => 0 < side q (q + vq) x)).card := by
    rw [hA₁_card, herase_A₁_q, Finset.filter_insert, if_neg (not_lt.mpr hsp'_vq.le)]
    have heq : ((A.erase q).filter (fun x => 0 < side q (q + vq) x)) =
        ((A.erase q).erase p).filter (fun x => 0 < side q (q + vq) x) := by
      have : A.erase q = insert p ((A.erase q).erase p) := (Finset.insert_erase hp_erase).symm
      conv_lhs => rw [this]
      rw [Finset.filter_insert, if_neg (not_lt.mpr hsp_vq.le)]
    rw [← heq]; exact hvq_pos_card
  have hvq_neg_A₁ : A₁.card - 2 ≤ 2 * ((A₁.erase q).filter (fun x => side q (q + vq) x < 0)).card := by
    rw [hA₁_card, herase_A₁_q, Finset.filter_insert, if_pos hsp'_vq,
      Finset.card_insert_of_notMem (by simp [hbase_p'_not_mem])]
    have heq : ((A.erase q).filter (fun x => side q (q + vq) x < 0)).card =
        (((A.erase q).erase p).filter (fun x => side q (q + vq) x < 0)).card + 1 := by
      have : A.erase q = insert p ((A.erase q).erase p) := (Finset.insert_erase hp_erase).symm
      conv_lhs => rw [this]
      rw [Finset.filter_insert, if_pos hsp_vq, Finset.card_insert_of_notMem (by simp)]
    rw [← heq]; exact hvq_neg_card
  have hJ2 := single_jump_le_and_lt hA₁_gp hq_A₁ huq_A₁ huq_vq hM_pos hvq_ne_A₁ hvq_pos_A₁ hvq_neg_A₁ hA₂_gp
  have hr₀_A₁q : r₀ ∈ A₁.erase q := by
    rw [herase_A₁_q]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun e => by rw [e, side_self_mid] at hr₀_neg; linarith,
       Finset.mem_erase.mpr ⟨fun e => by rw [e, side_self_right] at hr₀_neg; linarith, hr₀⟩⟩)
  have hp'_A₁q : p' ∈ A₁.erase q := by rw [herase_A₁_q]; exact Finset.mem_insert_self _ _
  have hflip2 : side p' r₀ q * side p' r₀ q' < 0 := by
    have hr₀_ep : r₀ ∈ A.erase p :=
      Finset.mem_erase.mpr ⟨fun e => by rw [e, side_self_mid] at hr₀_neg; linarith, hr₀⟩
    have hr₀q : r₀ ≠ q := fun e => by rw [e, side_self_right] at hr₀_neg; linarith
    have hnf := hno_flip1 r₀ hr₀_ep q hq_erase hr₀q
    have hs_old : 0 < side r₀ q p := by
      have : side r₀ q p = -side p q r₀ := by unfold side; ring
      linarith
    have hs1 : 0 < side p' r₀ q := by
      have : side p' r₀ q = side r₀ q p' := by unfold side; ring
      rw [this]; nlinarith
    have hs2 : side p' r₀ q' < 0 := by
      have : side p' r₀ q' = -side p' q' r₀ := by unfold side; ring
      rw [this]; linarith [hside_p'q'_pos r₀ hr₀]
    exact mul_neg_of_pos_of_neg hs1 hs2
  have hlt2 : rectCross A₂ < rectCross A₁ := hJ2.2 ⟨p', hp'_A₁q, r₀, hr₀_A₁q, hflip2⟩
  have hle1' : rectCross A₁ ≤ rectCross A := hle1
  have hmin2 : rectCross A ≤ rectCross A₂ := hminA A₂ hA₂_gp hA₂_card
  omega

private lemma two_jump_contradiction {A : Finset P} (hA : GeneralPosition A)
    (hminA : ∀ B : Finset P, GeneralPosition B → B.card = A.card → rectCross A ≤ rectCross B)
    {p q up uq r₀ : P} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q)
    (hup : ∀ x ∈ A.erase p, dot up (x - p) < 0)
    (huq : ∀ x ∈ A.erase q, dot uq (x - q) < 0)
    (hr₀ : r₀ ∈ A) (hr₀_neg : side p q r₀ < 0)
    (hHpos : A.card - 2 ≤ 2 * ((A.erase p).filter (fun x => 0 < side p q x)).card)
    (hn4 : 4 ≤ A.card) : False := by
  have hq_erase : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hp_erase : p ∈ A.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
  have hHpos_q : A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => 0 < side p q x)).card := by
    have heq : (A.erase q).filter (fun x => 0 < side p q x) =
        (A.erase p).filter (fun x => 0 < side p q x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨hxq, hxA⟩, hs⟩ => ⟨⟨fun e => by rw [e, side_self_mid] at hs; linarith, hxA⟩, hs⟩,
        fun ⟨⟨hxp, hxA⟩, hs⟩ => ⟨⟨fun e => by rw [e, side_self_right] at hs; linarith, hxA⟩, hs⟩⟩
    rw [heq]; exact hHpos
  obtain ⟨vp0, hup_vp0, hwp0_pos, hvp0_ne, hvp0_pos, hvp0_neg, hRp0_H⟩ :=
    exists_halving_ray_p hA hp hq_erase hup hHpos hn4
  obtain ⟨vq0, huq_vq0, hwq0_pos, hvq0_ne, hvq0_pos, hvq0_neg, hRq0_H⟩ :=
    exists_halving_ray_q hA hq hp_erase huq hHpos_q hn4
  -- Rescale `vp, vq` so `side p q (p - vp) = side p q (q - vq) = D > 0`
  let dp : ℝ := side p q (p - vp0)
  let dq : ℝ := side p q (q - vq0)
  have hdp : 0 < dp := hwp0_pos
  have hdq : 0 < dq := hwq0_pos
  let vp : P := dq • vp0
  let vq : P := dp • vq0
  let D : ℝ := dp * dq
  have hD : 0 < D := mul_pos hdp hdq
  have hscale_side_p : ∀ x : P, side p (p + vp) x = dq * side p (p + vp0) x := by
    intro x; dsimp only [vp]; unfold side
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hscale_side_q : ∀ x : P, side q (q + vq) x = dp * side q (q + vq0) x := by
    intro x; dsimp only [vq]; unfold side
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hscale_neg_p : ∀ x : P, side p (p - vp) x = dq * side p (p - vp0) x := by
    intro x; dsimp only [vp]; unfold side
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hscale_neg_q : ∀ x : P, side q (q - vq) x = dp * side q (q - vq0) x := by
    intro x; dsimp only [vq]; unfold side
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hup_vp : 0 < dot up vp := by
    have : dot up vp = dq * dot up vp0 := by
      dsimp only [vp]; unfold dot; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos hdq hup_vp0
  have huq_vq : 0 < dot uq vq := by
    have : dot uq vq = dp * dot uq vq0 := by
      dsimp only [vq]; unfold dot; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos hdp huq_vq0
  have hwp_D : side p q (p + (-vp)) = D := by
    have h1 : side p q (p + (-vp)) = dq * side p q (p - vp0) := by
      dsimp only [vp]; unfold side
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1]; dsimp only [D, dp]; ring
  have hwq_D : side p q (q + (-vq)) = D := by
    have h1 : side p q (q + (-vq)) = dp * side p q (q - vq0) := by
      dsimp only [vq]; unfold side
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact h1
  have hvp_ne : ∀ x ∈ A.erase p, side p (p + vp) x ≠ 0 := fun x hx => by
    rw [hscale_side_p]; exact mul_ne_zero hdq.ne' (hvp0_ne x hx)
  have hvq_ne : ∀ x ∈ A.erase q, side q (q + vq) x ≠ 0 := fun x hx => by
    rw [hscale_side_q]; exact mul_ne_zero hdp.ne' (hvq0_ne x hx)
  have hvp_pos_card : A.card - 2 ≤ 2 * ((A.erase p).filter (fun x => 0 < side p (p + vp) x)).card := by
    convert hvp0_pos using 3; ext x; simp only [Finset.mem_filter, hscale_side_p]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, by nlinarith⟩, fun ⟨hx, h⟩ => ⟨hx, mul_pos hdq h⟩⟩
  have hvp_neg_card : A.card - 2 ≤ 2 * ((A.erase p).filter (fun x => side p (p + vp) x < 0)).card := by
    convert hvp0_neg using 3; ext x; simp only [Finset.mem_filter, hscale_side_p]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, by nlinarith⟩, fun ⟨hx, h⟩ => ⟨hx, mul_neg_of_pos_of_neg hdq h⟩⟩
  have hvq_pos_card : A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => 0 < side q (q + vq) x)).card := by
    convert hvq0_pos using 3; ext x; simp only [Finset.mem_filter, hscale_side_q]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, by nlinarith⟩, fun ⟨hx, h⟩ => ⟨hx, mul_pos hdp h⟩⟩
  have hvq_neg_card : A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => side q (q + vq) x < 0)).card := by
    convert hvq0_neg using 3; ext x; simp only [Finset.mem_filter, hscale_side_q]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, by nlinarith⟩, fun ⟨hx, h⟩ => ⟨hx, mul_neg_of_pos_of_neg hdp h⟩⟩
  have hcross : 0 < det2 (-vp) (-vq) := by
    refine halving_rays_cross hp hq hpq hr₀ hr₀_neg (hwp_D ▸ hD) (hwq_D ▸ hD) ?_ ?_ ?_ ?_
    · convert hvp_neg_card using 3; ext x; simp only [Finset.mem_filter]
      have : side p (p + (-vp)) x = -side p (p + vp) x := by
        unfold side; simp only [PiLp.add_apply, PiLp.neg_apply]; ring
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, by linarith⟩, fun ⟨hx, h⟩ => ⟨hx, by linarith⟩⟩
    · convert hvq_pos_card using 3; ext x; simp only [Finset.mem_filter]
      have : side q (q + (-vq)) x = -side q (q + vq) x := by
        unfold side; simp only [PiLp.add_apply, PiLp.neg_apply]; ring
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, by linarith⟩, fun ⟨hx, h⟩ => ⟨hx, by linarith⟩⟩
    · intro x hx hsx
      have h1 : side p (p + (-vp)) x = dq * side p (p - vp0) x := by
        rw [show p + (-vp) = p - vp by abel]; exact hscale_neg_p x
      rw [h1] at hsx
      exact hRp0_H x hx (by nlinarith)
    · intro x hx hsx
      have h1 : side q (q + (-vq)) x = dp * side q (q - vq0) x := by
        rw [show q + (-vq) = q - vq by abel]; exact hscale_neg_q x
      rw [h1] at hsx
      exact hRq0_H x hx (by nlinarith)
  -- Choose `M > M₀` large enough that `side p q z + M * D > 0` for all `z ∈ A`, avoiding all bad lines
  let M₀ : ℝ := max 1 ((A.image (fun z => -side p q z / D)).max' (Finset.Nonempty.image ⟨p, hp⟩ _))
  obtain ⟨M, hM_gt, hM_p, hM_q⟩ := exists_large_avoiding_lines A hA (vp := vp) (vq := vq) hp hq M₀
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hM_gt.le)
  have hM_above : ∀ z ∈ A, 0 < side p q z + M * D := by
    intro z hz
    have hle : -side p q z / D ≤ M₀ :=
      le_trans (Finset.le_max' (A.image (fun z => -side p q z / D)) (-side p q z / D)
        (Finset.mem_image_of_mem (fun z => -side p q z / D) hz)) (le_max_right _ _)
    have hlt : -side p q z / D < M := lt_of_le_of_lt hle hM_gt
    have := (div_lt_iff₀ hD).mp hlt
    linarith
  let p' : P := p + M • vp
  let q' : P := q + M • vq
  let A₁ : Finset P := insert p' (A.erase p)
  have hp'_not_A : p' ∉ A.erase p := fun hmem => by
    have h1 := hup p' hmem
    have h2 : dot up (p' - p) = M * dot up vp := by
      dsimp only [p']; unfold dot; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    nlinarith
  have hA₁_card : A₁.card = A.card := by
    dsimp only [A₁]; rw [Finset.card_insert_of_notMem hp'_not_A, Finset.card_erase_add_one hp]
  have hA₁_gp : GeneralPosition A₁ := gp_insert_p' hA hM_p
  -- Jump 1: `A → A₁`
  have hJ1 := single_jump_le_and_lt hA hp hup hup_vp hM_pos hvp_ne hvp_pos_card hvp_neg_card hA₁_gp
  have hno_flip1 : ∀ x ∈ A.erase p, ∀ y ∈ A.erase p, x ≠ y → 0 < side x y p * side x y p' := by
    intro x hx y hy hxy
    have h1 : side x y p ≠ 0 := side_ne_zero_of_gp hA (Finset.mem_of_mem_erase hx)
      (Finset.mem_of_mem_erase hy) hp hxy (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase hy)
    have h2 : side x y p' ≠ 0 := hM_p x hx y hy hxy
    rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with hneg | hpos
    · exfalso
      have hlt : rectCross A₁ < rectCross A := hJ1.2 ⟨x, hx, y, hy, hneg⟩
      have hle : rectCross A ≤ rectCross A₁ := hminA A₁ hA₁_gp hA₁_card
      omega
    · exact hpos
  have hside_p'q'_pos : ∀ z ∈ A, 0 < side p' q' z := by
    intro z hz
    have h1 := side_p'q'_identity p q vp vq z D M hwp_D hwq_D
    have h2 : 0 < D + M * det2 (-vp) (-vq) := by nlinarith
    have h3 : 0 < side p q z + M * D := hM_above z hz
    nlinarith
  have huq_p' : dot uq (p' - q) < 0 :=
    dot_uq_p'_neg hp hq hpq huq hr₀ hr₀_neg hHpos_q hn4 hno_flip1
  exact jump2_contradiction hA hminA hp hq hpq huq hr₀ hr₀_neg hD huq_vq hwq_D
    hvq_ne hvq_pos_card hvq_neg_card hcross hM_pos hM_p hM_q hp'_not_A hA₁_card
    hA₁_gp hJ1.1 hno_flip1 hside_p'q'_pos huq_p'

end ClassicalSection

end WP_Crossing_H2

open scoped Classical in
theorem OMA.solution : OMA.R_wp_crossing_number_R1.H2 := by
  intro A hA hminA
  by_contra hno
  push Not at hno
  -- Choose `S ⊆ A` of minimum cardinality such that `(A : Set P) ⊆ convexHull ℝ (S : Set P)`
  let cands : Finset (Finset P) :=
    A.powerset.filter (fun T => (A : Set P) ⊆ convexHull ℝ (T : Set P))
  have hcands_ne : cands.Nonempty :=
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl A), subset_convexHull ℝ _⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image cands Finset.card hcands_ne
  simp only [cands, Finset.mem_filter, Finset.mem_powerset] at hS_mem
  obtain ⟨hSA, hScov⟩ := hS_mem
  have hS_min' : ∀ T ⊆ A, (A : Set P) ⊆ convexHull ℝ (T : Set P) → S.card ≤ T.card := by
    intro T hTA hTcov
    exact hS_min T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTA, hTcov⟩)
  have hS4 : 4 ≤ S.card := by
    by_contra hlt
    exact hno S hSA (by omega) hScov
  have hA4 : 4 ≤ A.card := le_trans hS4 (Finset.card_le_card hSA)
  -- Pick 4 distinct elements `{a, b, c, d} ⊆ S`
  obtain ⟨T4, hT4S, hT4card⟩ := Finset.exists_subset_card_eq hS4
  obtain ⟨a, T₁, ha, rfl, hcard1⟩ := Finset.card_eq_succ.mp hT4card
  obtain ⟨b, T₂, hb, rfl, hcard2⟩ := Finset.card_eq_succ.mp hcard1
  obtain ⟨c, T₃, hc, rfl, hcard3⟩ := Finset.card_eq_succ.mp hcard2
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hcard3
  have hab : a ≠ b := fun h => ha (by simp [h])
  have hac : a ≠ c := fun h => ha (by simp [h])
  have had : a ≠ d := fun h => ha (by simp [h])
  have hbc : b ≠ c := fun h => hb (by simp [h])
  have hbd : b ≠ d := fun h => hb (by simp [h])
  have hcd : c ≠ d := fun h => hc (by simp [h])
  have haS : a ∈ S := hT4S (by simp)
  have hbS : b ∈ S := hT4S (by simp)
  have hcS : c ∈ S := hT4S (by simp)
  have hdS : d ∈ S := hT4S (by simp)
  have haA : a ∈ A := hSA haS
  have hbA : b ∈ A := hSA hbS
  have hcA : c ∈ A := hSA hcS
  have hdA : d ∈ A := hSA hdS
  -- Supporting vectors for every point of `S`
  have hsupp : ∀ x ∈ S, ∃ u : P, ∀ y ∈ A.erase x, WP_Crossing_H2.dot u (y - x) < 0 :=
    fun x hx => WP_Crossing_H2.exists_supporting_vec hSA hScov hS_min' hx (by omega)
  have hw_ne : ∀ i : Fin 4, WP_Crossing_H2.w4 a b c d i ≠ 0 := by
    intro i; fin_cases i
    · exact WP_Crossing_H2.side_ne_zero_of_gp hA hbA hcA hdA hbc hbd hcd
    · exact WP_Crossing_H2.side_ne_zero_of_gp hA hcA haA hdA hac.symm hcd had
    · exact WP_Crossing_H2.side_ne_zero_of_gp hA haA hbA hdA hab had hbd
    · exact neg_ne_zero.mpr (WP_Crossing_H2.side_ne_zero_of_gp hA haA hbA hcA hab hac hbc)
  -- Extract a diagonal `{p, q} ⊆ {a, b, c, d}` separating the other two points
  let s : Fin 4 → Bool := fun i => decide (0 < WP_Crossing_H2.w4 a b c d i)
  have hs_true : ∀ i, s i = true ↔ 0 < WP_Crossing_H2.w4 a b c d i := fun i => by simp [s]
  have hs_false : ∀ i, s i = false ↔ WP_Crossing_H2.w4 a b c d i < 0 := fun i => by
    simp only [s, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hw_ne i), le_of_lt⟩
  have hdiag : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ r₁ ∈ A, ∃ r₂ ∈ A,
      side p q r₁ < 0 ∧ 0 < side p q r₂ := by
    have hmul_pos : ∀ i j : Fin 4, s i = s j → 0 < WP_Crossing_H2.w4 a b c d i * WP_Crossing_H2.w4 a b c d j := by
      intro i j hij
      cases hi : s i
      · have hj : s j = false := hij.symm.trans hi
        exact mul_pos_of_neg_of_neg ((hs_false i).mp hi) ((hs_false j).mp hj)
      · have hj : s j = true := hij.symm.trans hi
        exact mul_pos ((hs_true i).mp hi) ((hs_true j).mp hj)
    have hcases : s 2 = s 3 ∨ s 1 = s 3 ∨ s 1 = s 2 := by
      cases s 1 <;> cases s 2 <;> cases s 3 <;> simp
    rcases hcases with h23 | h13 | h12
    · have hp23 := hmul_pos 2 3 h23
      have hprod : side a b c * side a b d < 0 := by
        dsimp only [WP_Crossing_H2.w4] at hp23; linarith
      rcases lt_or_gt_of_ne (WP_Crossing_H2.side_ne_zero_of_gp hA haA hbA hcA hab hac hbc) with hc_neg | hc_pos
      · exact ⟨a, haS, b, hbS, hab, c, hcA, d, hdA, hc_neg, by nlinarith⟩
      · exact ⟨a, haS, b, hbS, hab, d, hdA, c, hcA, by nlinarith, hc_pos⟩
    · have hp13 := hmul_pos 1 3 h13
      have hprod : side a c b * side a c d < 0 := by
        have e1 : side a c b = WP_Crossing_H2.w4 a b c d 3 := by dsimp only [WP_Crossing_H2.w4]; unfold side; ring
        have e2 : side a c d = -WP_Crossing_H2.w4 a b c d 1 := by dsimp only [WP_Crossing_H2.w4]; unfold side; ring
        rw [e1, e2]; linarith
      rcases lt_or_gt_of_ne (WP_Crossing_H2.side_ne_zero_of_gp hA haA hcA hbA hac hab hbc.symm) with hb_neg | hb_pos
      · exact ⟨a, haS, c, hcS, hac, b, hbA, d, hdA, hb_neg, by nlinarith⟩
      · exact ⟨a, haS, c, hcS, hac, d, hdA, b, hbA, by nlinarith, hb_pos⟩
    · have hp12 := hmul_pos 1 2 h12
      have hprod : side a d b * side a d c < 0 := by
        have e1 : side a d b = -WP_Crossing_H2.w4 a b c d 2 := by dsimp only [WP_Crossing_H2.w4]; unfold side; ring
        have e2 : side a d c = WP_Crossing_H2.w4 a b c d 1 := by dsimp only [WP_Crossing_H2.w4]; unfold side; ring
        rw [e1, e2]; linarith
      rcases lt_or_gt_of_ne (WP_Crossing_H2.side_ne_zero_of_gp hA haA hdA hbA had hab hbd.symm) with hb_neg | hb_pos
      · exact ⟨a, haS, d, hdS, had, b, hbA, c, hcA, hb_neg, by nlinarith⟩
      · exact ⟨a, haS, d, hdS, had, c, hcA, b, hbA, by nlinarith, hb_pos⟩
  obtain ⟨p, hpS, q, hqS, hpq, r₁, hr₁A, r₂, hr₂A, hr₁_neg, hr₂_pos⟩ := hdiag
  obtain ⟨up, hup⟩ := hsupp p hpS
  obtain ⟨uq, huq⟩ := hsupp q hqS
  -- Orient `(p, q)` so the positive side `side p q x > 0` has at least `(A.card - 2) / 2` points
  have hsum_sides :
      ((A.erase p).filter (fun x => 0 < side p q x)).card +
      ((A.erase q).filter (fun x => 0 < side q p x)).card = A.card - 2 := by
    have heq : (A.erase q).filter (fun x => 0 < side q p x) =
        (A.erase p).filter (fun x => side p q x < 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      have hsw : side q p x = -side p q x := by unfold side; ring
      constructor
      · rintro ⟨⟨hxq, hxA⟩, hs⟩
        exact ⟨⟨fun e => by rw [e, WP_Crossing_H2.side_self_right] at hs; linarith, hxA⟩, by linarith⟩
      · rintro ⟨⟨hxp, hxA⟩, hs⟩
        exact ⟨⟨fun e => by rw [e, WP_Crossing_H2.side_self_right] at hs; linarith, hxA⟩, by linarith⟩
    rw [heq]
    have hdisj : Disjoint ((A.erase p).filter (fun x => 0 < side p q x))
        ((A.erase p).filter (fun x => side p q x < 0)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : ((A.erase p).filter (fun x => 0 < side p q x)) ∪
        ((A.erase p).filter (fun x => side p q x < 0)) = (A.erase p).erase q := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨⟨hxp, hxA⟩, hs⟩ | ⟨⟨hxp, hxA⟩, hs⟩)
        · exact ⟨fun e => by rw [e, WP_Crossing_H2.side_self_right] at hs; linarith, hxp, hxA⟩
        · exact ⟨fun e => by rw [e, WP_Crossing_H2.side_self_right] at hs; linarith, hxp, hxA⟩
      · rintro ⟨hxq, hxp, hxA⟩
        have hne := WP_Crossing_H2.side_ne_zero_of_gp hA (hSA hpS) (hSA hqS) hxA hpq hxp.symm hxq.symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨⟨hxp, hxA⟩, hlt⟩
        · exact Or.inl ⟨⟨hxp, hxA⟩, hgt⟩
    rw [hun, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hSA hqS⟩),
      Finset.card_erase_of_mem (hSA hpS)]
    omega
  by_cases hH : A.card - 2 ≤ 2 * ((A.erase p).filter (fun x => 0 < side p q x)).card
  · exact WP_Crossing_H2.two_jump_contradiction hA hminA (hSA hpS) (hSA hqS) hpq hup huq
      hr₁A hr₁_neg hH hA4
  · have hH' : A.card - 2 ≤ 2 * ((A.erase q).filter (fun x => 0 < side q p x)).card := by omega
    have hr₂_neg : side q p r₂ < 0 := by
      have : side q p r₂ = -side p q r₂ := by unfold side; ring
      linarith
    exact WP_Crossing_H2.two_jump_contradiction hA hminA (hSA hqS) (hSA hpS) hpq.symm huq hup
      hr₂A hr₂_neg hH' hA4

