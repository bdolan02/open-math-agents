import OMAReductions.R_wp_crossing_number_R1

/-!
Proof of hypothesis `H1` of reduction `wp-crossing-number.R1`:
for every finite planar point set `A` in general position,
`2 * rectCross A + ∑ p ∈ A, ∑ q ∈ A, |{r ∈ A | side p q r > 0}| * |{r ∈ A | side p q r < 0}| = 6 * A.card.choose 4`.

Proof strategy:
1. Double-count ordered 4-tuples `(p, q, r, s) ∈ A^4` with `side p q r > 0` and `side p q s < 0`
   by grouping them according to their 4-element support `T = {p, q, r, s} ∈ A.powersetCard 4`.
2. For each 4-element subset `T = {a, b, c, d}` in general position, consider the four nonzero
   signed-area weights `w4 a b c d = (side b c d, side c a d, side a b d, -side a b c)`, which
   satisfy `w₀ + w₁ + w₂ + w₃ = 0` and `w₀ • a + w₁ • b + w₂ • c + w₃ • d = 0`.
3. By half-space convexity (`convexHull_min`) and explicit convex combinations, a vertex lies in
   the convex hull of the other three iff its weight has the opposite sign from the other three
   (a 3–1 sign split, giving 6 valid ordered 4-tuples), whereas convex position corresponds to a
   2–2 sign split (giving 4 valid ordered 4-tuples). In every case `2 * 1_{convex} + |Q(T)| = 6`.

Credit: `@bdolan02`.
Sources: parent reduction `wp-crossing-number.R1` by `@perturbedmuffin`; statement
`OMA.S_wp_crossing_number` by `@Dugongue`.
-/

-- Step wp-crossing-number.R1.H1: hypothesis H1 of reduction wp-crossing-number.R1
-- Credit: @bdolan02

open OMA.S_wp_crossing_number

namespace WP_Crossing_H1

/-! ### Constructive `Fin 4` / `Bool` combinatorial lemmas (before `open scoped Classical`) -/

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

/-! ### Geometric and double-counting lemmas -/

section ClassicalSection
open scoped Classical

private lemma side_self_left (p q : P) : side p p q = 0 := by
  unfold side; ring

private lemma side_self_mid (p q : P) : side p q p = 0 := by
  unfold side; ring

private lemma side_self_right (p q : P) : side p q q = 0 := by
  unfold side; ring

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
        field_simp [h0]
        ring
      | 1 =>
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h0]
        linarith
    · refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      ext i
      match i with
      | 0 =>
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h1]
        linarith
      | 1 =>
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h1]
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
    · show 0 ≤ side b c a * side b c x
      rw [hxa]; exact mul_self_nonneg (side b c a)
    · show 0 ≤ side b c a * side b c x
      rw [hxb, side_self_mid, mul_zero]
    · show 0 ≤ side b c a * side b c x
      rw [hxc, side_self_right, mul_zero]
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
  | 0 =>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h12.ne']
    ring
  | 1 =>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h12.ne']
    ring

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
  have hsum : side q r u + side r p u + side p q u + (-side p q r) = 0 := by
    unfold side; ring
  have hbary : side q r u • p + side r p u • q + side p q u • r + (-side p q r) • u = 0 := by
    ext i
    match i with
    | 0 =>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      unfold side; ring
    | 1 =>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      unfold side; ring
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
      field_simp [hw3]
      linarith

private noncomputable def quads (A : Finset P) : Finset (P × P × P × P) :=
  (A ×ˢ A ×ˢ A ×ˢ A).filter (fun t => 0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0)

private lemma card_quads_eq_sum (A : Finset P) :
    (quads A).card =
      ∑ p ∈ A, ∑ q ∈ A,
        (A.filter (fun r => 0 < side p q r)).card *
          (A.filter (fun r => side p q r < 0)).card := by
  unfold quads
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

private noncomputable def supp (t : P × P × P × P) : Finset P :=
  {t.1, t.2.1, t.2.2.1, t.2.2.2}

private lemma card_supp_of_mem_quads {A : Finset P} {t : P × P × P × P} (ht : t ∈ quads A) :
    (supp t).card = 4 := by
  rcases t with ⟨p, q, r, s⟩
  simp only [quads, Finset.mem_filter] at ht
  obtain ⟨hpq, hpr, hps, hqr, hqs, hrs⟩ := quad_pairwise_ne ht.2.1 ht.2.2
  unfold supp
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using hrs
  · simp [hqr, hqs]
  · simp [hpq, hpr, hps]

private lemma card_quads_eq_sum_powersetCard (A : Finset P) :
    (quads A).card = ∑ T ∈ A.powersetCard 4, (quads T).card := by
  have hmaps : ∀ t ∈ quads A, supp t ∈ A.powersetCard 4 := by
    intro t ht
    rw [Finset.mem_powersetCard]
    refine ⟨?_, card_supp_of_mem_quads ht⟩
    rcases t with ⟨p, q, r, s⟩
    simp only [quads, Finset.mem_filter, Finset.mem_product] at ht
    intro x hx
    simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hx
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
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hside⟩ <;>
      · rw [← hsupp]; simp [supp]
  · rintro ⟨⟨hp, hq, hr, hs⟩, hside⟩
    refine ⟨⟨⟨hT.1 hp, hT.1 hq, hT.1 hr, hT.1 hs⟩, hside⟩, ?_⟩
    have hsub : supp (p, q, r, s) ⊆ T := by
      intro x hx
      simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : (supp (p, q, r, s)).card = 4 := by
      apply card_supp_of_mem_quads (A := T)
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
        have hwl := (hs_false l).mp hsign.2
        linarith
      · simp only [hp, ↓reduceIte, Bool.and_eq_true] at hsign ⊢
        exact (hs_true l).mp hsign.2
    · rw [hside2, hpar]
      cases hp : permOdd4 i j k l
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.and_eq_true, Bool.not_eq_true'] at hsign ⊢
        exact (hs_false k).mp hsign.1
      · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.and_eq_true] at hsign ⊢
        have hwk := (hs_true k).mp hsign.1
        linarith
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

end ClassicalSection

end WP_Crossing_H1

open scoped Classical in
theorem OMA.solution : OMA.R_wp_crossing_number_R1.H1 := by
  intro A hA
  rw [← WP_Crossing_H1.card_quads_eq_sum, WP_Crossing_H1.card_quads_eq_sum_powersetCard]
  unfold rectCross
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h6 : 6 * A.card.choose 4 = ∑ _T ∈ A.powersetCard 4, 6 := by
    rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
  rw [h6]
  refine Finset.sum_congr rfl fun T hT => ?_
  simpa only [mul_ite, mul_one, mul_zero] using WP_Crossing_H1.four_point_local hA hT
