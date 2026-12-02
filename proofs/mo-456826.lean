import OMAStatements.S_mo_456826

/-!
# Proof of mo-456826: Coupon collector stopping rule (`E[N] / n -> c / 2`)

Source: https://mathoverflow.net/questions/456826
Statement credit: @MBMMurad

We prove that `expectedN n / n -> c / 2`, where `c > 0` is the unique positive solution of
`1 - exp (-c) = c / 2`.

Proof outline:
1. Existence and concavity bounds for the unique positive root `c in (1, 2)` of
   `g x = 1 - exp (-x) - x / 2` using `strictConvexOn_exp` and `intermediate_value_Icc'`.
2. Deterministic properties of `distinctCount`, `stopTime`, and `finalN`: monotonicity,
   unit-step increment, discrete intermediate value theorem `exists_hit_le`, giving
   `1 <= stopTime w`, `stopTime w = 2 * finalN w`, `finalN w <= n`, and
   `2 * distinctCount w T <= T -> stopTime w <= T`.
3. Exact finite counting on `Fin (2 * n) -> Fin n` via coordinate-splitting equivalences:
   exact first moment and pairwise negative correlation `(1 - 2 / n)^t <= (1 - 1 / n)^(2 * t)`
   yielding the variance bound `sum_w (D(t) - mu)^2 <= n * n^(2n)` and Chebyshev's inequality.
4. Small-time early-stopping bound: for `1 <= m <= n / 6`,
   `P(D(2m) <= m) <= (e * m / n)^m <= (3 * m / n)^m`, whose sum over `1 <= m <= n / 6`
   vanishes as `n -> infinity`.
5. Limit `(1 - 1 / n)^(floor (x * n)) -> exp (-x)` for `x > 0`.
6. Upper bound via single-point Chebyshev at `t_+ = floor ((c + eps') * n)`, and lower bound
   via combining the small-time sum (`m <= n / 6`) with a constant-size `K`-point grid union
   bound + Chebyshev on `[1/4, c - eps']`.
-/

namespace OMA_mo_456826

open Finset Filter Topology
open scoped Classical

private abbrev Ω (n : ℕ) := Fin (2 * n) → Fin n

section RootProperties

private noncomputable def g (x : ℝ) : ℝ := 1 - Real.exp (-x) - x / 2

private lemma g_zero : g 0 = 0 := by simp [g]

private lemma g_one_pos : 0 < g 1 := by
  unfold g
  have hsum : (∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 3
  have hexp1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hinv : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < 5 / 2 := by norm_num
    have := inv_anti₀ hpos hexp1
    linarith
  linarith

private lemma g_two_neg : g 2 < 0 := by
  unfold g
  have := Real.exp_pos (-2 : ℝ)
  linarith

private lemma exists_root_c : ∃ c : ℝ, 1 < c ∧ c < 2 ∧ g c = 0 := by
  have hcont : ContinuousOn g (Set.Icc 1 2) := by
    unfold g
    exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg) |>.sub
      (continuous_id.div_const 2)).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (g 2) (g 1) := ⟨g_two_neg.le, g_one_pos.le⟩
  obtain ⟨c, hcIcc, hgc⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont h0
  have hc1 : 1 < c := lt_of_le_of_ne hcIcc.1 (fun h => by rw [← h] at hgc; linarith [g_one_pos])
  have hc2 : c < 2 := lt_of_le_of_ne hcIcc.2 (fun h => by rw [h] at hgc; linarith [g_two_neg])
  exact ⟨c, hc1, hc2, hgc⟩

private lemma g_pos_of_mem_Ioo {c x : ℝ} (hc : 0 < c) (hgc : g c = 0)
    (hx0 : 0 < x) (hxc : x < c) : 0 < g x := by
  have hgc' : Real.exp (-c) = 1 - c / 2 := by unfold g at hgc; linarith
  set a : ℝ := 1 - x / c
  set b : ℝ := x / c
  have ha : 0 < a := by dsimp only [a]; rw [sub_pos, div_lt_one hc]; exact hxc
  have hb : 0 < b := div_pos hx0 hc
  have hab : a + b = 1 := by dsimp only [a, b]; ring
  have hcomb : a • (0 : ℝ) + b • (-c) = -x := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    dsimp only [b]
    field_simp [hc.ne']
  have hlt := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-c))
    (by linarith : (0 : ℝ) ≠ -c) ha hb hab
  rw [hcomb, Real.exp_zero, hgc'] at hlt
  simp only [smul_eq_mul] at hlt
  have hrhs : a * 1 + b * (1 - c / 2) = 1 - x / 2 := by
    dsimp only [a, b]; field_simp [hc.ne']; ring
  unfold g
  linarith

private lemma g_neg_of_gt {c x : ℝ} (hc : 0 < c) (hgc : g c = 0) (hcx : c < x) : g x < 0 := by
  have hx0 : 0 < x := lt_trans hc hcx
  have hgc' : Real.exp (-c) = 1 - c / 2 := by unfold g at hgc; linarith
  set a : ℝ := 1 - c / x
  set b : ℝ := c / x
  have ha : 0 < a := by dsimp only [a]; rw [sub_pos, div_lt_one hx0]; exact hcx
  have hb : 0 < b := div_pos hc hx0
  have hab : a + b = 1 := by dsimp only [a, b]; ring
  have hcomb : a • (0 : ℝ) + b • (-x) = -c := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    dsimp only [b]
    field_simp [hx0.ne']
  have hlt := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-x))
    (by linarith : (0 : ℝ) ≠ -x) ha hb hab
  rw [hcomb, Real.exp_zero, hgc'] at hlt
  simp only [smul_eq_mul] at hlt
  have h1 : 1 - c / 2 < (1 - c / x) + (c / x) * Real.exp (-x) := by
    dsimp only [a, b] at hlt; linarith
  have h2 : c / x * (1 - x / 2) < c / x * Real.exp (-x) := by
    have : c / x * (1 - x / 2) = c / x - c / 2 := by field_simp [hx0.ne']
    linarith
  have h3 : 1 - x / 2 < Real.exp (-x) := lt_of_mul_lt_mul_left h2 hb.le
  unfold g
  linarith

private lemma g_ge_min_on_Icc {u v x : ℝ} (huv : u ≤ v) (hux : u ≤ x) (hxv : x ≤ v) :
    min (g u) (g v) ≤ g x := by
  by_cases heq : u = v
  · have hxu : x = u := le_antisymm (heq ▸ hxv) hux
    rw [hxu]; exact min_le_left _ _
  have hlt : u < v := lt_of_le_of_ne huv heq
  have hden : 0 < v - u := sub_pos.mpr hlt
  set b : ℝ := (x - u) / (v - u)
  set a : ℝ := 1 - b
  have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hux) hden.le
  have hb1 : b ≤ 1 := (div_le_one hden).mpr (by linarith)
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have hab : a + b = 1 := by dsimp only [a]; ring
  have hcomb : a • (-u) + b • (-v) = -x := by
    simp only [smul_eq_mul]
    dsimp only [a, b]
    field_simp [hden.ne']
    ring
  have hconv := convexOn_exp.2 (Set.mem_univ (-u)) (Set.mem_univ (-v)) ha0 hb0 hab
  rw [hcomb] at hconv
  simp only [smul_eq_mul] at hconv
  have hlin : a * u + b * v = x := by
    dsimp only [a, b]; field_simp [hden.ne']; ring
  have hg_ge : a * g u + b * g v ≤ g x := by
    unfold g
    linarith
  have hmin : min (g u) (g v) ≤ a * g u + b * g v := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (g u) (g v)) ha0
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (g u) (g v)) hb0
    nlinarith
  exact le_trans hmin hg_ge

end RootProperties

section DeterministicStopping

private lemma distinctCount_zero {n : ℕ} (w : Ω n) :
    OMA.S_mo_456826.distinctCount w 0 = 0 := by
  simp [OMA.S_mo_456826.distinctCount]

private lemma distinctCount_one {n : ℕ} (hn : 1 ≤ n) (w : Ω n) :
    OMA.S_mo_456826.distinctCount w 1 = 1 := by
  unfold OMA.S_mo_456826.distinctCount
  have hfilt : (Finset.univ.filter (fun i : Fin (2 * n) => i.val < 1)) =
      {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfilt, Finset.image_singleton, Finset.card_singleton]

private lemma distinctCount_le_n {n : ℕ} (w : Ω n) (t : ℕ) :
    OMA.S_mo_456826.distinctCount w t ≤ n := by
  unfold OMA.S_mo_456826.distinctCount
  calc ((Finset.univ.filter (fun i : Fin (2 * n) => i.val < t)).image w).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

private lemma distinctCount_mono {n : ℕ} (w : Ω n) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    OMA.S_mo_456826.distinctCount w t₁ ≤ OMA.S_mo_456826.distinctCount w t₂ := by
  unfold OMA.S_mo_456826.distinctCount
  refine Finset.card_le_card (Finset.image_subset_image ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

private lemma exists_hit_le {n : ℕ} (hn : 1 ≤ n) (w : Ω n) :
    ∀ T : ℕ, 1 ≤ T → 2 * OMA.S_mo_456826.distinctCount w T ≤ T →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ t = 2 * OMA.S_mo_456826.distinctCount w t := by
  intro T
  induction T with
  | zero => intro h; omega
  | succ m ih =>
    intro h1 hle
    by_cases hm0 : m = 0
    · subst hm0
      rw [distinctCount_one hn w] at hle
      omega
    · have hm1 : 1 ≤ m := by omega
      by_cases hprev : 2 * OMA.S_mo_456826.distinctCount w m ≤ m
      · obtain ⟨t, ht1, htm, hteq⟩ := ih hm1 hprev
        exact ⟨t, ht1, by omega, hteq⟩
      · have hmon := distinctCount_mono w (show m ≤ m + 1 by omega)
        exact ⟨m + 1, by omega, le_rfl, by omega⟩

private lemma stopSet_nonempty {n : ℕ} (hn : 1 ≤ n) (w : Ω n) :
    ({t : ℕ | 1 ≤ t ∧ t = 2 * OMA.S_mo_456826.distinctCount w t}).Nonempty := by
  obtain ⟨t, ht1, _, hteq⟩ := exists_hit_le hn w (2 * n) (by omega)
    (by have := distinctCount_le_n w (2 * n); omega)
  exact ⟨t, ht1, hteq⟩

private lemma stopTime_spec {n : ℕ} (hn : 1 ≤ n) (w : Ω n) :
    1 ≤ OMA.S_mo_456826.stopTime w ∧
      OMA.S_mo_456826.stopTime w = 2 * OMA.S_mo_456826.finalN w :=
  Nat.sInf_mem (stopSet_nonempty hn w)

private lemma stopTime_le_of_le {n : ℕ} (hn : 1 ≤ n) (w : Ω n) {T : ℕ}
    (hT1 : 1 ≤ T) (hT : 2 * OMA.S_mo_456826.distinctCount w T ≤ T) :
    OMA.S_mo_456826.stopTime w ≤ T := by
  obtain ⟨t, ht1, htT, hteq⟩ := exists_hit_le hn w T hT1 hT
  exact le_trans (Nat.sInf_le ⟨ht1, hteq⟩) htT

private lemma finalN_le_n {n : ℕ} (w : Ω n) : OMA.S_mo_456826.finalN w ≤ n :=
  distinctCount_le_n w _

private lemma stopTime_le_two_n {n : ℕ} (hn : 1 ≤ n) (w : Ω n) :
    OMA.S_mo_456826.stopTime w ≤ 2 * n := by
  have h := stopTime_spec hn w
  have hf := finalN_le_n w
  omega

end DeterministicStopping

section FiniteCounting

private def miss {n : ℕ} (t : ℕ) (j : Fin n) (w : Ω n) : ℝ :=
  if ∀ i : Fin (2 * n), i.val < t → w i ≠ j then 1 else 0

private lemma distinctCount_eq_sub_sum_miss {n : ℕ} (w : Ω n) (t : ℕ) :
    (OMA.S_mo_456826.distinctCount w t : ℝ) = (n : ℝ) - ∑ j : Fin n, miss t j w := by
  unfold OMA.S_mo_456826.distinctCount
  set S : Finset (Fin n) := (Finset.univ.filter (fun i : Fin (2 * n) => i.val < t)).image w
  have hcomp : (Finset.univ \ S) =
      Finset.univ.filter (fun j : Fin n => ∀ i : Fin (2 * n), i.val < t → w i ≠ j) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, S,
      Finset.mem_image, not_exists, not_and]
  have hcard : S.card + (Finset.univ \ S).card = n := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) S
    rw [Finset.univ_inter] at this
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsum : (∑ j : Fin n, miss t j w) = ((Finset.univ \ S).card : ℝ) := by
    rw [hcomp]
    simp only [miss, Finset.sum_boole]
  have hcardR : (S.card : ℝ) + ((Finset.univ \ S).card : ℝ) = (n : ℝ) := by exact_mod_cast hcard
  linarith

private lemma card_avoid {n t : ℕ} (ht : t ≤ 2 * n) (S : Finset (Fin n)) :
    (Finset.univ.filter (fun w : Ω n => ∀ i : Fin (2 * n), i.val < t → w i ∉ S)).card =
      (n - S.card) ^ t * n ^ (2 * n - t) := by
  let P : Ω n → Prop := fun w => ∀ i : Fin (2 * n), i.val < t → w i ∉ S
  have hcard_sub : (Finset.univ.filter P).card = Fintype.card {w : Ω n // P w} := by
    rw [Fintype.card_subtype]
  rw [hcard_sub]
  let e : {w : Ω n // P w} ≃
      (Fin t → {x : Fin n // x ∉ S}) × (Fin (2 * n - t) → Fin n) :=
    { toFun := fun ⟨w, hw⟩ =>
        (fun a => ⟨w ⟨a.val, by omega⟩, hw ⟨a.val, by omega⟩ a.isLt⟩,
         fun b => w ⟨t + b.val, by omega⟩)
      invFun := fun ⟨u, v⟩ =>
        ⟨fun i => if h : i.val < t then (u ⟨i.val, h⟩).1 else v ⟨i.val - t, by omega⟩,
         fun i hi => by
           simp only [dif_pos hi]
           exact (u ⟨i.val, hi⟩).2⟩
      left_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i.val < t
        · simp only [dif_pos h]
        · simp only [dif_neg h]
          congr 1
          apply Fin.ext
          dsimp only
          omega
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext
        · funext a
          apply Subtype.ext
          simp only [dif_pos a.isLt]
        · funext b
          have hnot : ¬ (t + b.val < t) := by omega
          simp only [dif_neg hnot]
          congr 1
          apply Fin.ext
          dsimp only
          omega }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub_card : Fintype.card {x : Fin n // x ∉ S} = n - S.card := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun x : Fin n => x ∉ S)) = Finset.univ \ S := by
      ext x; simp
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ]
    simp
  rw [hsub_card]

private lemma sum_miss_eq {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ 2 * n) (j : Fin n) :
    (∑ w : Ω n, miss t j w) = (1 - 1 / (n : ℝ)) ^ t * (n : ℝ) ^ (2 * n) := by
  have h1 : (∑ w : Ω n, miss t j w) =
      ((Finset.univ.filter (fun w : Ω n => ∀ i : Fin (2 * n), i.val < t → w i ∉ ({j} : Finset (Fin n)))).card : ℝ) := by
    simp only [miss, Finset.mem_singleton, Finset.sum_boole]
  rw [h1, card_avoid ht {j}]
  simp only [Finset.card_singleton]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  push_cast
  rw [hcast]
  have hsub : (1 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn0]
  rw [hsub, div_pow, div_mul_eq_mul_div]
  have hpow : (n : ℝ) ^ (2 * n) = (n : ℝ) ^ t * (n : ℝ) ^ (2 * n - t) := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  rw [hpow]
  have hnt : (n : ℝ) ^ t ≠ 0 := pow_ne_zero t hn0
  field_simp [hnt]

private lemma sum_miss_mul_eq {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ 2 * n) {j k : Fin n} (hjk : j ≠ k) :
    (∑ w : Ω n, miss t j w * miss t k w) = (1 - 2 / (n : ℝ)) ^ t * (n : ℝ) ^ (2 * n) := by
  have hprod : ∀ w : Ω n, miss t j w * miss t k w =
      if ∀ i : Fin (2 * n), i.val < t → w i ∉ ({j, k} : Finset (Fin n)) then 1 else 0 := by
    intro w
    simp only [miss, Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases hj : ∀ i : Fin (2 * n), i.val < t → w i ≠ j
    · by_cases hk : ∀ i : Fin (2 * n), i.val < t → w i ≠ k
      · have hboth : ∀ i : Fin (2 * n), i.val < t → w i ≠ j ∧ w i ≠ k := fun i hi => ⟨hj i hi, hk i hi⟩
        rw [if_pos hj, if_pos hk, if_pos hboth, one_mul]
      · have hnb : ¬ (∀ i : Fin (2 * n), i.val < t → w i ≠ j ∧ w i ≠ k) :=
          fun h => hk fun i hi => (h i hi).2
        rw [if_pos hj, if_neg hk, if_neg hnb, mul_zero]
    · have hnb : ¬ (∀ i : Fin (2 * n), i.val < t → w i ≠ j ∧ w i ≠ k) :=
        fun h => hj fun i hi => (h i hi).1
      rw [if_neg hj, if_neg hnb, zero_mul]
  simp_rw [hprod]
  rw [Finset.sum_boole, card_avoid ht {j, k}, Finset.card_pair hjk]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]; norm_num
  push_cast
  rw [hcast]
  have hsub : (1 : ℝ) - 2 / (n : ℝ) = ((n : ℝ) - 2) / (n : ℝ) := by field_simp [hn0]
  rw [hsub, div_pow, div_mul_eq_mul_div]
  have hpow : (n : ℝ) ^ (2 * n) = (n : ℝ) ^ t * (n : ℝ) ^ (2 * n - t) := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  rw [hpow]
  have hnt : (n : ℝ) ^ t ≠ 0 := pow_ne_zero t hn0
  field_simp [hnt]

private lemma sum_sq_dev_le {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ 2 * n) :
    let p : ℝ := (1 - 1 / (n : ℝ)) ^ t
    let μ : ℝ := (n : ℝ) * (1 - p)
    (∑ w : Ω n, ((OMA.S_mo_456826.distinctCount w t : ℝ) - μ) ^ 2) ≤
      (n : ℝ) * (n : ℝ) ^ (2 * n) := by
  intro p μ
  have hn1 : 1 ≤ n := by omega
  have hNcard : ((Finset.univ : Finset (Ω n)).card : ℝ) = (n : ℝ) ^ (2 * n) := by
    simp [Ω]
  have hdev : ∀ w : Ω n,
      ((OMA.S_mo_456826.distinctCount w t : ℝ) - μ) ^ 2 =
        ∑ j : Fin n, ∑ k : Fin n, (miss t j w - p) * (miss t k w - p) := by
    intro w
    have hdiff : (OMA.S_mo_456826.distinctCount w t : ℝ) - μ =
        -(∑ j : Fin n, (miss t j w - p)) := by
      rw [distinctCount_eq_sub_sum_miss w t, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [μ]; ring
    rw [hdiff, neg_sq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hdev]
  rw [Finset.sum_comm]
  have hswap : (∑ j : Fin n, ∑ w : Ω n, ∑ k : Fin n, (miss t j w - p) * (miss t k w - p)) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ w : Ω n, (miss t j w - p) * (miss t k w - p) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ j : Fin n,
      (∑ k : Fin n, ∑ w : Ω n, (miss t j w - p) * (miss t k w - p)) ≤ (n : ℝ) ^ (2 * n) := by
    intro j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag : (∑ w : Ω n, (miss t j w - p) * (miss t j w - p)) ≤ (n : ℝ) ^ (2 * n) := by
      have hp0 : 0 ≤ p := pow_nonneg (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr this
        linarith) t
      have hp1 : p ≤ 1 := pow_le_one₀ (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr this
        linarith) (by
        have hinv : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        linarith)
      have hterm : ∀ w : Ω n, (miss t j w - p) * (miss t j w - p) ≤ 1 := by
        intro w
        unfold miss
        split_ifs <;> nlinarith
      calc (∑ w : Ω n, (miss t j w - p) * (miss t j w - p))
          ≤ ∑ _w : Ω n, (1 : ℝ) := Finset.sum_le_sum fun w _ => hterm w
        _ = (n : ℝ) ^ (2 * n) := by simp
    have hoff : ∀ k ∈ Finset.univ.erase j,
        (∑ w : Ω n, (miss t j w - p) * (miss t k w - p)) ≤ 0 := by
      intro k hk
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      have hexp : (∑ w : Ω n, (miss t j w - p) * (miss t k w - p)) =
          (∑ w : Ω n, miss t j w * miss t k w) - p * (∑ w : Ω n, miss t j w) -
            p * (∑ w : Ω n, miss t k w) + p * p * (n : ℝ) ^ (2 * n) := by
        have h1 : ∀ w : Ω n, (miss t j w - p) * (miss t k w - p) =
            miss t j w * miss t k w - p * miss t j w - p * miss t k w + p * p := fun _ => by ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hNcard]
        ring
      rw [hexp, sum_miss_mul_eq hn ht hjk, sum_miss_eq hn1 ht j, sum_miss_eq hn1 ht k]
      have hfac : (1 - 2 / (n : ℝ)) ^ t * (n : ℝ) ^ (2 * n) -
            p * (p * (n : ℝ) ^ (2 * n)) - p * (p * (n : ℝ) ^ (2 * n)) +
            p * p * (n : ℝ) ^ (2 * n) =
          ((1 - 2 / (n : ℝ)) ^ t - p ^ 2) * (n : ℝ) ^ (2 * n) := by ring
      rw [hfac]
      have hbase0 : 0 ≤ 1 - 2 / (n : ℝ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : 2 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hn2
        linarith
      have hbase_le : 1 - 2 / (n : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ 2 := by
        have : (1 - 1 / (n : ℝ)) ^ 2 - (1 - 2 / (n : ℝ)) = (1 / (n : ℝ)) ^ 2 := by ring
        nlinarith [sq_nonneg (1 / (n : ℝ))]
      have hpow_le : (1 - 2 / (n : ℝ)) ^ t ≤ p ^ 2 := by
        dsimp only [p]
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ hbase0 hbase_le t
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow_le) (by positivity)
    have hsum_off : (∑ k ∈ Finset.univ.erase j, ∑ w : Ω n, (miss t j w - p) * (miss t k w - p)) ≤ 0 :=
      Finset.sum_nonpos hoff
    linarith
  calc (∑ j : Fin n, ∑ k : Fin n, ∑ w : Ω n, (miss t j w - p) * (miss t k w - p))
      ≤ ∑ _j : Fin n, (n : ℝ) ^ (2 * n) := Finset.sum_le_sum fun j _ => hinner j
    _ = (n : ℝ) * (n : ℝ) ^ (2 * n) := by simp

private lemma chebyshev_distinctCount {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ 2 * n) {δ : ℝ} (hδ : 0 < δ) :
    let μ : ℝ := (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ t)
    ((Finset.univ.filter (fun w : Ω n => δ ≤ |(OMA.S_mo_456826.distinctCount w t : ℝ) - μ|)).card : ℝ) /
        (n : ℝ) ^ (2 * n) ≤ (n : ℝ) / δ ^ 2 := by
  intro μ
  set E : Finset (Ω n) :=
    Finset.univ.filter (fun w : Ω n => δ ≤ |(OMA.S_mo_456826.distinctCount w t : ℝ) - μ|)
  have h1 : (E.card : ℝ) * δ ^ 2 ≤
      ∑ w : Ω n, ((OMA.S_mo_456826.distinctCount w t : ℝ) - μ) ^ 2 := by
    calc (E.card : ℝ) * δ ^ 2
        = ∑ _w ∈ E, δ ^ 2 := by simp
      _ ≤ ∑ w ∈ E, ((OMA.S_mo_456826.distinctCount w t : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hw' : δ ≤ |(OMA.S_mo_456826.distinctCount w t : ℝ) - μ| :=
            (Finset.mem_filter.mp hw).2
          rw [← sq_abs ((OMA.S_mo_456826.distinctCount w t : ℝ) - μ)]
          exact sq_le_sq' (by linarith [abs_nonneg ((OMA.S_mo_456826.distinctCount w t : ℝ) - μ)]) hw'
      _ ≤ ∑ w : Ω n, ((OMA.S_mo_456826.distinctCount w t : ℝ) - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have h2 := le_trans h1 (sum_sq_dev_le hn ht)
  have hNpos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  rw [div_le_div_iff₀ hNpos (sq_pos_of_pos hδ)]
  linarith

end FiniteCounting

section SmallTimeBound

private lemma card_small_distinct_le {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ((Finset.univ.filter (fun w : Ω n => OMA.S_mo_456826.distinctCount w (2 * m) ≤ m)).card : ℝ) /
        (n : ℝ) ^ (2 * n) ≤ (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ m := by
  set E : Finset (Ω n) :=
    Finset.univ.filter (fun w : Ω n => OMA.S_mo_456826.distinctCount w (2 * m) ≤ m)
  have hsub : E ⊆ (Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion
      (fun S => Finset.univ.filter (fun w : Ω n => ∀ i : Fin (2 * n), i.val < 2 * m → w i ∈ S)) := by
    intro w hw
    have hcard : ((Finset.univ.filter (fun i : Fin (2 * n) => i.val < 2 * m)).image w).card ≤ m :=
      (Finset.mem_filter.mp hw).2
    have hm_le : m ≤ Fintype.card (Fin n) := by simp [hmn]
    obtain ⟨S, himgS, hScard⟩ := Finset.exists_superset_card_eq hcard hm_le
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => himgS ?_⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hfiber : ∀ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter (fun w : Ω n => ∀ i : Fin (2 * n), i.val < 2 * m → w i ∈ S)).card =
        m ^ (2 * m) * n ^ (2 * n - 2 * m) := by
    intro S hS
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    have heq : (Finset.univ.filter (fun w : Ω n => ∀ i : Fin (2 * n), i.val < 2 * m → w i ∈ S)) =
        Finset.univ.filter (fun w : Ω n => ∀ i : Fin (2 * n), i.val < 2 * m → w i ∉ Sᶜ) := by
      ext w; simp
    rw [heq, card_avoid (by omega : 2 * m ≤ 2 * n) Sᶜ]
    have hcomp : Sᶜ.card = n - m := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]
    rw [hcomp, Nat.sub_sub_self hmn]
  have hcard_le : E.card ≤ n.choose m * (m ^ (2 * m) * n ^ (2 * n - 2 * m)) := by
    calc E.card
        ≤ ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion
            (fun S => Finset.univ.filter (fun w : Ω n => ∀ i : Fin (2 * n), i.val < 2 * m → w i ∈ S))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
            (Finset.univ.filter (fun w : Ω n => ∀ i : Fin (2 * n), i.val < 2 * m → w i ∈ S)).card :=
          Finset.card_biUnion_le
      _ = ∑ _S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
            (m ^ (2 * m) * n ^ (2 * n - 2 * m)) := Finset.sum_congr rfl hfiber
      _ = n.choose m * (m ^ (2 * m) * n ^ (2 * n - 2 * m)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNpos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := pow_pos hn_pos _
  have hchoose_le : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [le_div_iff₀ hfac_pos]
    have h1 : m.factorial * n.choose m = n.descFactorial m :=
      (Nat.descFactorial_eq_factorial_mul_choose n m).symm
    have h2 : n.descFactorial m ≤ n ^ m := Nat.descFactorial_le_pow n m
    have h3 : (n.choose m : ℝ) * (m.factorial : ℝ) = (n.descFactorial m : ℝ) := by
      have : n.choose m * m.factorial = n.descFactorial m := by rw [mul_comm]; exact h1
      exact_mod_cast this
    rw [h3]
    exact_mod_cast h2
  have hexp_bound : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
    have h1 := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
    rw [← Real.exp_nat_mul, mul_one]
    exact h1
  have hcast_le : (E.card : ℝ) ≤
      (n.choose m : ℝ) * ((m : ℝ) ^ (2 * m) * (n : ℝ) ^ (2 * n - 2 * m)) := by
    exact_mod_cast hcard_le
  have hpow_split : (n : ℝ) ^ (2 * n) = (n : ℝ) ^ (2 * m) * (n : ℝ) ^ (2 * n - 2 * m) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : 2 * m ≤ 2 * n)]
  have hstep1 : (E.card : ℝ) / (n : ℝ) ^ (2 * n) ≤
      (n.choose m : ℝ) * (m : ℝ) ^ (2 * m) / (n : ℝ) ^ (2 * m) := by
    rw [div_le_iff₀ hNpos, hpow_split]
    have h1 : (n.choose m : ℝ) * (m : ℝ) ^ (2 * m) / (n : ℝ) ^ (2 * m) *
        ((n : ℝ) ^ (2 * m) * (n : ℝ) ^ (2 * n - 2 * m)) =
        (n.choose m : ℝ) * ((m : ℝ) ^ (2 * m) * (n : ℝ) ^ (2 * n - 2 * m)) := by
      have hne : (n : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hn_pos.ne'
      field_simp [hne]
    linarith
  have hm2m : (m : ℝ) ^ (2 * m) = (m : ℝ) ^ m * (m : ℝ) ^ m := by
    rw [← pow_add, two_mul]
  have hn2m : (n : ℝ) ^ (2 * m) = (n : ℝ) ^ m * (n : ℝ) ^ m := by
    rw [← pow_add, two_mul]
  have hstep2 : (n.choose m : ℝ) * (m : ℝ) ^ (2 * m) / (n : ℝ) ^ (2 * m) ≤
      (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ m := by
    have h1 : (n.choose m : ℝ) * (m : ℝ) ^ (2 * m) / (n : ℝ) ^ (2 * m) ≤
        ((n : ℝ) ^ m / (m.factorial : ℝ)) * (m : ℝ) ^ (2 * m) / (n : ℝ) ^ (2 * m) := by
      gcongr
    have h2 : ((n : ℝ) ^ m / (m.factorial : ℝ)) * (m : ℝ) ^ (2 * m) / (n : ℝ) ^ (2 * m) =
        ((m : ℝ) ^ m / (m.factorial : ℝ)) * ((m : ℝ) / (n : ℝ)) ^ m := by
      rw [hm2m, hn2m, div_pow]
      have hne : (n : ℝ) ^ m ≠ 0 := pow_ne_zero _ hn_pos.ne'
      have hfne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hne, hfne]
    rw [h2] at h1
    have h3 : ((m : ℝ) ^ m / (m.factorial : ℝ)) * ((m : ℝ) / (n : ℝ)) ^ m ≤
        (Real.exp 1) ^ m * ((m : ℝ) / (n : ℝ)) ^ m :=
      mul_le_mul_of_nonneg_right hexp_bound (by positivity)
    have h4 : (Real.exp 1) ^ m * ((m : ℝ) / (n : ℝ)) ^ m =
        (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ m := by
      rw [← mul_pow, mul_div_assoc]
    linarith
  exact le_trans hstep1 hstep2

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private noncomputable def smallStopEvent (n : ℕ) : Finset (Ω n) :=
  Finset.univ.filter (fun w : Ω n =>
    ∃ m ∈ Finset.Icc 1 (n / 6), OMA.S_mo_456826.distinctCount w (2 * m) ≤ m)

private lemma small_stop_prob_tendsto :
    Tendsto (fun n : ℕ => ((smallStopEvent n).card : ℝ) / (n : ℝ) ^ (2 * n))
      atTop (nhds 0) := by
  have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ((smallStopEvent n).card : ℝ) / (n : ℝ) ^ (2 * n) ≤
      3 / (n : ℝ) + 9 * (Nat.sqrt n : ℝ) / (n : ℝ) + 2 * ((1 : ℝ) / 2) ^ (Nat.sqrt n) := by
    filter_upwards [eventually_ge_atTop 36] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hNpos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := pow_pos hn_pos _
    have hsub : smallStopEvent n ⊆
        (Finset.Icc 1 (n / 6)).biUnion (fun m =>
          Finset.univ.filter (fun w : Ω n => OMA.S_mo_456826.distinctCount w (2 * m) ≤ m)) := by
      intro w hw
      simp only [smallStopEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨m, hm, hdm⟩ := hw
      exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdm⟩⟩
    have hunion : ((smallStopEvent n).card : ℝ) / (n : ℝ) ^ (2 * n) ≤
        ∑ m ∈ Finset.Icc 1 (n / 6), (3 * (m : ℝ) / (n : ℝ)) ^ m := by
      have h1 : ((smallStopEvent n).card : ℝ) ≤
          ∑ m ∈ Finset.Icc 1 (n / 6),
            ((Finset.univ.filter (fun w : Ω n => OMA.S_mo_456826.distinctCount w (2 * m) ≤ m)).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      calc _ ≤ (∑ m ∈ Finset.Icc 1 (n / 6),
              ((Finset.univ.filter (fun w : Ω n => OMA.S_mo_456826.distinctCount w (2 * m) ≤ m)).card : ℝ)) /
              (n : ℝ) ^ (2 * n) := div_le_div_of_nonneg_right h1 hNpos.le
        _ = ∑ m ∈ Finset.Icc 1 (n / 6),
              ((Finset.univ.filter (fun w : Ω n => OMA.S_mo_456826.distinctCount w (2 * m) ≤ m)).card : ℝ) /
              (n : ℝ) ^ (2 * n) := Finset.sum_div ..
        _ ≤ ∑ m ∈ Finset.Icc 1 (n / 6), (3 * (m : ℝ) / (n : ℝ)) ^ m := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hm6 : m ≤ n / 6 := (Finset.mem_Icc.mp hm).2
            refine le_trans (card_small_distinct_le hn1 hm1 (by omega)) ?_
            exact pow_le_pow_left₀ (by positivity) (by gcongr) m
    set s := Nat.sqrt n
    have hs_ge : 6 ≤ s := by
      rw [Nat.le_sqrt]; omega
    have hs_sq : s * s ≤ n := Nat.sqrt_le n
    have hs_le6 : s ≤ n / 6 := by
      have : 6 * s ≤ s * s := Nat.mul_le_mul_right s hs_ge
      omega
    have hsplit : Finset.Icc 1 (n / 6) ⊆
        ({1} : Finset ℕ) ∪ Finset.Icc 2 s ∪ Finset.Icc (s + 1) (n / 6) := by
      intro m hm
      have h1 := (Finset.mem_Icc.mp hm).1
      have h2 := (Finset.mem_Icc.mp hm).2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      omega
    have hsum_split : (∑ m ∈ Finset.Icc 1 (n / 6), (3 * (m : ℝ) / (n : ℝ)) ^ m) ≤
        (3 * (1 : ℝ) / (n : ℝ)) ^ 1 +
        (∑ m ∈ Finset.Icc 2 s, (3 * (m : ℝ) / (n : ℝ)) ^ m) +
        (∑ m ∈ Finset.Icc (s + 1) (n / 6), (3 * (m : ℝ) / (n : ℝ)) ^ m) := by
      calc (∑ m ∈ Finset.Icc 1 (n / 6), (3 * (m : ℝ) / (n : ℝ)) ^ m)
          ≤ ∑ m ∈ ({1} ∪ Finset.Icc 2 s) ∪ Finset.Icc (s + 1) (n / 6),
              (3 * (m : ℝ) / (n : ℝ)) ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => by positivity
        _ ≤ (∑ m ∈ {1} ∪ Finset.Icc 2 s, (3 * (m : ℝ) / (n : ℝ)) ^ m) +
              (∑ m ∈ Finset.Icc (s + 1) (n / 6), (3 * (m : ℝ) / (n : ℝ)) ^ m) :=
            sum_union_le_of_nonneg fun _ => by positivity
        _ ≤ ((∑ m ∈ ({1} : Finset ℕ), (3 * (m : ℝ) / (n : ℝ)) ^ m) +
              (∑ m ∈ Finset.Icc 2 s, (3 * (m : ℝ) / (n : ℝ)) ^ m)) +
              (∑ m ∈ Finset.Icc (s + 1) (n / 6), (3 * (m : ℝ) / (n : ℝ)) ^ m) := by
            gcongr; exact sum_union_le_of_nonneg fun _ => by positivity
        _ = _ := by simp
    have hterm1 : (3 * (1 : ℝ) / (n : ℝ)) ^ 1 = 3 / (n : ℝ) := by ring
    have hmid : (∑ m ∈ Finset.Icc 2 s, (3 * (m : ℝ) / (n : ℝ)) ^ m) ≤ 9 * (s : ℝ) / (n : ℝ) := by
      have hs_sqR : (s : ℝ) ^ 2 ≤ (n : ℝ) := by
        have : ((s * s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_sq
        push_cast at this; nlinarith
      have h3s_le : 3 * (s : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        have : 3 * s ≤ n := by omega
        exact_mod_cast this
      have hterm : ∀ m ∈ Finset.Icc 2 s, (3 * (m : ℝ) / (n : ℝ)) ^ m ≤ 9 / (n : ℝ) := by
        intro m hm
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hms : m ≤ s := (Finset.mem_Icc.mp hm).2
        have hb : 3 * (m : ℝ) / (n : ℝ) ≤ 3 * (s : ℝ) / (n : ℝ) := by
          gcongr
        calc (3 * (m : ℝ) / (n : ℝ)) ^ m
            ≤ (3 * (s : ℝ) / (n : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hb m
          _ ≤ (3 * (s : ℝ) / (n : ℝ)) ^ 2 :=
              pow_le_pow_of_le_one (by positivity) h3s_le hm2
          _ = 9 * (s : ℝ) ^ 2 / ((n : ℝ) * (n : ℝ)) := by ring
          _ ≤ 9 * (n : ℝ) / ((n : ℝ) * (n : ℝ)) := by gcongr
          _ = 9 / (n : ℝ) := by field_simp [hn_pos.ne']
      calc (∑ m ∈ Finset.Icc 2 s, (3 * (m : ℝ) / (n : ℝ)) ^ m)
          ≤ ∑ _m ∈ Finset.Icc 2 s, (9 / (n : ℝ)) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 2 s).card : ℝ) * (9 / (n : ℝ)) := by simp
        _ ≤ (s : ℝ) * (9 / (n : ℝ)) := by
            have hc : (Finset.Icc 2 s).card ≤ s := by simp
            have hcR : ((Finset.Icc 2 s).card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hc
            exact mul_le_mul_of_nonneg_right hcR (by positivity)
        _ = 9 * (s : ℝ) / (n : ℝ) := by ring
    have htail : (∑ m ∈ Finset.Icc (s + 1) (n / 6), (3 * (m : ℝ) / (n : ℝ)) ^ m) ≤
        2 * ((1 : ℝ) / 2) ^ s := by
      have hterm : ∀ m ∈ Finset.Icc (s + 1) (n / 6),
          (3 * (m : ℝ) / (n : ℝ)) ^ m ≤ ((1 : ℝ) / 2) ^ m := by
        intro m hm
        have hm6 : m ≤ n / 6 := (Finset.mem_Icc.mp hm).2
        have h6m : 6 * m ≤ n := by omega
        have hbase : 3 * (m : ℝ) / (n : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
          have : (6 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h6m
          linarith
        exact pow_le_pow_left₀ (by positivity) hbase m
      have h1 := Finset.sum_le_sum hterm
      have hsub2 : Finset.Icc (s + 1) (n / 6) ⊆
          (Finset.range (n / 6 + 1)).image (fun j => s + j) := by
        intro m hm
        have hlo := (Finset.mem_Icc.mp hm).1
        have hhi := (Finset.mem_Icc.mp hm).2
        exact Finset.mem_image.mpr ⟨m - s, Finset.mem_range.mpr (by omega), by omega⟩
      have h2 : (∑ m ∈ Finset.Icc (s + 1) (n / 6), ((1 : ℝ) / 2) ^ m) ≤
          ∑ j ∈ Finset.range (n / 6 + 1), ((1 : ℝ) / 2) ^ (s + j) := by
        calc _ ≤ ∑ m ∈ (Finset.range (n / 6 + 1)).image (fun j => s + j), ((1 : ℝ) / 2) ^ m :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity
          _ = ∑ j ∈ Finset.range (n / 6 + 1), ((1 : ℝ) / 2) ^ (s + j) :=
              Finset.sum_image (fun a _ b _ hab => by omega)
      have h3 : (∑ j ∈ Finset.range (n / 6 + 1), ((1 : ℝ) / 2) ^ (s + j)) ≤
          2 * ((1 : ℝ) / 2) ^ s := by
        simp_rw [pow_add]
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
        have hp : 0 ≤ ((1 : ℝ) / 2) ^ (n / 6 + 1) := by positivity
        have hfrac_eq : (((1 : ℝ) / 2) ^ (n / 6 + 1) - 1) / ((1 : ℝ) / 2 - 1) =
            2 * (1 - ((1 : ℝ) / 2) ^ (n / 6 + 1)) := by ring
        have hfrac : (((1 : ℝ) / 2) ^ (n / 6 + 1) - 1) / ((1 : ℝ) / 2 - 1) ≤ 2 := by
          rw [hfrac_eq]; linarith
        have hps : 0 ≤ ((1 : ℝ) / 2) ^ s := by positivity
        nlinarith
      exact le_trans (le_trans h1 h2) h3
    linarith
  have hsqrt_top : Tendsto Nat.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩
  have hlim1 : Tendsto (fun n : ℕ => (3 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
  have hlim2 : Tendsto (fun n : ℕ => 9 * (Nat.sqrt n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hdom : Tendsto (fun n : ℕ => (9 : ℝ) / (Nat.sqrt n : ℝ)) atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ)).comp hsqrt_top
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hs_pos : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hs_posR : (0 : ℝ) < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr hs_pos
    rw [Real.norm_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ hn_pos hs_posR]
    have hsq : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sqrt_le n
    nlinarith
  have hlim3 : Tendsto (fun n : ℕ => 2 * ((1 : ℝ) / 2) ^ (Nat.sqrt n)) atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).comp hsqrt_top
    simpa using hpow.const_mul 2
  have hlim_rhs : Tendsto (fun n : ℕ =>
      3 / (n : ℝ) + 9 * (Nat.sqrt n : ℝ) / (n : ℝ) + 2 * ((1 : ℝ) / 2) ^ (Nat.sqrt n))
      atTop (nhds 0) := by
    simpa using (hlim1.add hlim2).add hlim3
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) hbound hlim_rhs

end SmallTimeBound

section ExpLimit

private lemma tendsto_one_sub_inv_pow_floor (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) ^ ⌊x * (n : ℝ)⌋₊) atTop (nhds (Real.exp (-x))) := by
  have hlog_slope : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - 1 / (n : ℝ)))
      atTop (nhds (-1)) := by
    have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    have hslope := hd.tendsto_slope_zero
    have hseq : Tendsto (fun n : ℕ => -(1 / (n : ℝ))) atTop (nhdsWithin 0 ({0}ᶜ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      · filter_upwards [eventually_ge_atTop 1] with n hn
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero, one_div, inv_eq_zero,
          Nat.cast_eq_zero]
        omega
    have hcomp := hslope.comp hseq
    have hneg := hcomp.neg
    simp only [Function.comp_def, Real.log_one, sub_zero, smul_eq_mul] at hneg
    refine hneg.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : (1 : ℝ) + -(1 / (n : ℝ)) = 1 - 1 / (n : ℝ) := by ring
    rw [hsub]
    field_simp [hn0]
  have hfloor_div : Tendsto (fun n : ℕ => (⌊x * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (nhds x) := by
    have hlo : Tendsto (fun n : ℕ => x - 1 / (n : ℝ)) atTop (nhds x) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 : x * (n : ℝ) - 1 < (⌊x * (n : ℝ)⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (x * (n : ℝ))
        linarith
      rw [le_div_iff₀ hn_pos]
      have : (x - 1 / (n : ℝ)) * (n : ℝ) = x * (n : ℝ) - 1 := by field_simp [hn_pos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [div_le_iff₀ hn_pos]
      exact Nat.floor_le (mul_nonneg hx.le hn_pos.le)
  have hprod : Tendsto (fun n : ℕ =>
      ((⌊x * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) * ((n : ℝ) * Real.log (1 - 1 / (n : ℝ))))
      atTop (nhds (-x)) := by
    simpa using hfloor_div.mul hlog_slope
  have hexp := (Real.continuous_exp.tendsto (-x)).comp hprod
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbase_pos : 0 < 1 - 1 / (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 1 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    linarith
  simp only [Function.comp_def]
  have hcancel : (⌊x * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) * ((n : ℝ) * Real.log (1 - 1 / (n : ℝ))) =
      (⌊x * (n : ℝ)⌋₊ : ℝ) * Real.log (1 - 1 / (n : ℝ)) := by
    field_simp [hn_pos.ne']
  rw [hcancel, Real.exp_nat_mul, Real.exp_log hbase_pos]

private lemma exists_grid_interval {K : ℕ} (hK : 1 ≤ K) (f : ℕ → ℕ)
    (_hf : ∀ r, f r ≤ f (r + 1)) {t : ℕ} (hlo : f 0 ≤ t) (hhi : t ≤ f K) :
    ∃ r : Fin K, f r.val ≤ t ∧ t ≤ f (r.val + 1) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      exact ⟨⟨0, by omega⟩, hlo, hhi⟩
    · by_cases ht : t ≤ f m
      · obtain ⟨r, hr1, hr2⟩ := ih (by omega) ht
        exact ⟨⟨r.val, by omega⟩, hr1, hr2⟩
      · exact ⟨⟨m, by omega⟩, by dsimp only; omega, by dsimp only; exact hhi⟩

end ExpLimit

section MainLimit

private lemma expectedN_div_upper {c ε : ℝ} (hc1 : 1 < c) (hc2 : c < 2) (hgc : g c = 0)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, OMA.S_mo_456826.expectedN n / (n : ℝ) < c / 2 + ε := by
  have hc0 : 0 < c := by linarith
  set ε' : ℝ := min (ε / 2) ((2 - c) / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by linarith)
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  have hhi_gt_c : c < c + ε' := by linarith
  have hhi_lt_2 : c + ε' < 2 := by
    have : ε' ≤ (2 - c) / 2 := min_le_right _ _
    linarith
  set x_hi : ℝ := c + ε'
  have hx_hi_pos : 0 < x_hi := by linarith
  have hg_neg : g x_hi < 0 := g_neg_of_gt hc0 hgc hhi_gt_c
  set δ : ℝ := -g x_hi
  have hδ_pos : 0 < δ := neg_pos.mpr hg_neg
  have hlim_hi : Tendsto (fun n : ℕ => 1 - (1 - 1 / (n : ℝ)) ^ ⌊x_hi * (n : ℝ)⌋₊)
      atTop (nhds (1 - Real.exp (-x_hi))) :=
    tendsto_const_nhds.sub (tendsto_one_sub_inv_pow_floor x_hi hx_hi_pos)
  have hgap : ∀ᶠ n : ℕ in atTop,
      1 - (1 - 1 / (n : ℝ)) ^ ⌊x_hi * (n : ℝ)⌋₊ ≤ x_hi / 2 - δ / 2 := by
    have hlt : 1 - Real.exp (-x_hi) < x_hi / 2 - δ / 2 := by
      unfold g at hg_neg; dsimp only [δ]; unfold g; linarith
    filter_upwards [hlim_hi.eventually (gt_mem_nhds hlt)] with n hn using hn.le
  have hcheb_small : ∀ᶠ n : ℕ in atTop, 16 / (δ ^ 2 * (n : ℝ)) < ε / 2 := by
    have h0 : Tendsto (fun n : ℕ => (16 / δ ^ 2) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [h0.eventually (gt_mem_nhds (half_pos hε))] with n hn
    have : (16 / δ ^ 2) / (n : ℝ) = 16 / (δ ^ 2 * (n : ℝ)) := by ring
    linarith
  have hinv_small : ∀ᶠ n : ℕ in atTop, 1 / (2 * (n : ℝ)) < δ / 4 := by
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [h0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 4))] with n hn
    have : (1 / 2 : ℝ) / (n : ℝ) = 1 / (2 * (n : ℝ)) := by ring
    linarith
  filter_upwards [eventually_ge_atTop 4, hgap, hcheb_small, hinv_small] with n hn hgap_n hcheb_n hinv_n
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNpos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := pow_pos hn_pos _
  set t_hi : ℕ := ⌊x_hi * (n : ℝ)⌋₊
  have ht_hi_ge1 : 1 ≤ t_hi := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hlt1 : x_hi * (n : ℝ) < 1 := (Nat.floor_eq_zero).mp h0
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have ht_hi_le : t_hi ≤ 2 * n := by
    have h1 : (t_hi : ℝ) ≤ x_hi * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : x_hi * (n : ℝ) ≤ (2 * n : ℝ) := by nlinarith
    exact_mod_cast le_trans h1 h2
  set μ : ℝ := (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ t_hi)
  set B : Finset (Ω n) :=
    Finset.univ.filter (fun w : Ω n => δ / 4 * (n : ℝ) ≤ |(OMA.S_mo_456826.distinctCount w t_hi : ℝ) - μ|)
  have hgood : ∀ w : Ω n, w ∉ B → (OMA.S_mo_456826.finalN w : ℝ) ≤ x_hi / 2 * (n : ℝ) := by
    intro w hw
    have hw' : |(OMA.S_mo_456826.distinctCount w t_hi : ℝ) - μ| < δ / 4 * (n : ℝ) := by
      simpa [B] using hw
    have hD_lt : (OMA.S_mo_456826.distinctCount w t_hi : ℝ) < μ + δ / 4 * (n : ℝ) := by
      linarith [(abs_lt.mp hw').2]
    have hμ_le : μ ≤ (x_hi / 2 - δ / 2) * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hgap_n hn_pos.le
      dsimp only [μ]
      linarith
    have ht_lo : x_hi * (n : ℝ) - 1 < (t_hi : ℝ) := by
      have := Nat.lt_floor_add_one (x_hi * (n : ℝ)); linarith
    have h2D_le_t : 2 * OMA.S_mo_456826.distinctCount w t_hi ≤ t_hi := by
      have hR : (2 * (OMA.S_mo_456826.distinctCount w t_hi : ℝ)) ≤ (t_hi : ℝ) := by
        have : 1 < δ / 2 * (n : ℝ) := by
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hinv_n
          linarith
        linarith
      exact_mod_cast hR
    have hstop : OMA.S_mo_456826.stopTime w ≤ t_hi := stopTime_le_of_le hn1 w ht_hi_ge1 h2D_le_t
    have h2f : 2 * OMA.S_mo_456826.finalN w ≤ t_hi := by
      have := (stopTime_spec hn1 w).2; omega
    have h2fR : (2 : ℝ) * (OMA.S_mo_456826.finalN w : ℝ) ≤ (t_hi : ℝ) := by exact_mod_cast h2f
    have htR : (t_hi : ℝ) ≤ x_hi * (n : ℝ) := Nat.floor_le (by positivity)
    linarith
  have hsum_le : (∑ w : Ω n, (OMA.S_mo_456826.finalN w : ℝ)) ≤
      x_hi / 2 * (n : ℝ) * (n : ℝ) ^ (2 * n) + (B.card : ℝ) * (n : ℝ) := by
    have hpt : ∀ w : Ω n, (OMA.S_mo_456826.finalN w : ℝ) ≤
        x_hi / 2 * (n : ℝ) + if w ∈ B then (n : ℝ) else 0 := by
      intro w
      by_cases hw : w ∈ B
      · rw [if_pos hw]
        have hf : (OMA.S_mo_456826.finalN w : ℝ) ≤ (n : ℝ) := by exact_mod_cast finalN_le_n w
        have : 0 ≤ x_hi / 2 * (n : ℝ) := by positivity
        linarith
      · rw [if_neg hw, add_zero]
        exact hgood w hw
    calc (∑ w : Ω n, (OMA.S_mo_456826.finalN w : ℝ))
        ≤ ∑ w : Ω n, (x_hi / 2 * (n : ℝ) + if w ∈ B then (n : ℝ) else 0) :=
          Finset.sum_le_sum fun w _ => hpt w
      _ = x_hi / 2 * (n : ℝ) * (n : ℝ) ^ (2 * n) + (B.card : ℝ) * (n : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          ring
  have hB_le : (B.card : ℝ) / (n : ℝ) ^ (2 * n) ≤ 16 / (δ ^ 2 * (n : ℝ)) := by
    have hch := chebyshev_distinctCount hn2 ht_hi_le (by positivity : 0 < δ / 4 * (n : ℝ))
    have hsimp : (n : ℝ) / (δ / 4 * (n : ℝ)) ^ 2 = 16 / (δ ^ 2 * (n : ℝ)) := by
      field_simp [hδ_pos.ne', hn_pos.ne']; ring
    rw [hsimp] at hch
    exact hch
  have hexp_le : OMA.S_mo_456826.expectedN n / (n : ℝ) ≤
      x_hi / 2 + (B.card : ℝ) / (n : ℝ) ^ (2 * n) := by
    unfold OMA.S_mo_456826.expectedN
    rw [div_div, div_le_iff₀ (mul_pos hNpos hn_pos)]
    have hmul : (x_hi / 2 + (B.card : ℝ) / (n : ℝ) ^ (2 * n)) * ((n : ℝ) ^ (2 * n) * (n : ℝ)) =
        x_hi / 2 * (n : ℝ) * (n : ℝ) ^ (2 * n) + (B.card : ℝ) * (n : ℝ) := by
      field_simp [hNpos.ne']
    linarith
  have hx_hi_bound : x_hi / 2 ≤ c / 2 + ε / 4 := by dsimp only [x_hi]; linarith
  linarith

private lemma expectedN_div_ge_of_bad {n t_lo : ℕ} (hn1 : 1 ≤ n) (E_bad : Finset (Ω n))
    (hgood : ∀ w : Ω n, w ∉ E_bad → t_lo < OMA.S_mo_456826.stopTime w) :
    (1 - (E_bad.card : ℝ) / (n : ℝ) ^ (2 * n)) * ((t_lo : ℝ) / (2 * (n : ℝ))) ≤
      OMA.S_mo_456826.expectedN n / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNpos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := pow_pos hn_pos _
  have hsum_ge : ((Finset.univ \ E_bad).card : ℝ) * ((t_lo : ℝ) / 2) ≤
      ∑ w : Ω n, (OMA.S_mo_456826.finalN w : ℝ) := by
    calc ((Finset.univ \ E_bad).card : ℝ) * ((t_lo : ℝ) / 2)
        = ∑ _w ∈ Finset.univ \ E_bad, ((t_lo : ℝ) / 2) := by simp
      _ ≤ ∑ w ∈ Finset.univ \ E_bad, (OMA.S_mo_456826.finalN w : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hnot : w ∉ E_bad := (Finset.mem_sdiff.mp hw).2
          have hgt := hgood w hnot
          have h2f : t_lo ≤ 2 * OMA.S_mo_456826.finalN w := by
            have := (stopTime_spec hn1 w).2; omega
          have h2fR : (t_lo : ℝ) ≤ 2 * (OMA.S_mo_456826.finalN w : ℝ) := by exact_mod_cast h2f
          linarith
      _ ≤ ∑ w : Ω n, (OMA.S_mo_456826.finalN w : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  have hcard_compl : ((Finset.univ \ E_bad).card : ℝ) = (n : ℝ) ^ (2 * n) - (E_bad.card : ℝ) := by
    have h1 : (Finset.univ \ E_bad).card + E_bad.card = n ^ (2 * n) := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Ω n)) E_bad
      rw [Finset.univ_inter] at this
      simpa [Ω] using this
    have h1R : ((Finset.univ \ E_bad).card : ℝ) + (E_bad.card : ℝ) = (n : ℝ) ^ (2 * n) := by
      exact_mod_cast h1
    linarith
  unfold OMA.S_mo_456826.expectedN
  rw [div_div, le_div_iff₀ (mul_pos hNpos hn_pos)]
  have hmul : (1 - (E_bad.card : ℝ) / (n : ℝ) ^ (2 * n)) * ((t_lo : ℝ) / (2 * (n : ℝ))) *
      ((n : ℝ) ^ (2 * n) * (n : ℝ)) =
      ((n : ℝ) ^ (2 * n) - (E_bad.card : ℝ)) * ((t_lo : ℝ) / 2) := by
    field_simp [hNpos.ne', hn_pos.ne']
  rw [hmul, ← hcard_compl]
  exact hsum_ge

private lemma expectedN_div_lower {c ε : ℝ} (hc1 : 1 < c) (hc2 : c < 2) (hgc : g c = 0)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c / 2 - ε < OMA.S_mo_456826.expectedN n / (n : ℝ) := by
  have hc0 : 0 < c := by linarith
  set ε' : ℝ := min (ε / 2) ((c - 1) / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by linarith)
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  have hlo_gt : 1 / 2 < c - ε' := by
    have : ε' ≤ (c - 1) / 2 := min_le_right _ _
    linarith
  have hlo_lt_c : c - ε' < c := by linarith
  set x_lo : ℝ := c - ε'
  have hx_lo_gt : (1 : ℝ) / 4 < x_lo := by linarith
  have hg_quarter : 0 < g (1 / 4) := g_pos_of_mem_Ioo hc0 hgc (by norm_num) (by linarith)
  have hg_xlo : 0 < g x_lo := g_pos_of_mem_Ioo hc0 hgc (by linarith) hlo_lt_c
  set η : ℝ := min (g (1 / 4)) (g x_lo)
  have hη_pos : 0 < η := lt_min hg_quarter hg_xlo
  set K : ℕ := ⌈4 * (x_lo - 1 / 4) / η⌉₊ + 1
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let xgrid : ℕ → ℝ := fun r => 1 / 4 + (r : ℝ) * (x_lo - 1 / 4) / (K : ℝ)
  have hΔ_le : (x_lo - 1 / 4) / (K : ℝ) ≤ η / 4 := by
    have hceil : 4 * (x_lo - 1 / 4) / η ≤ (K : ℝ) := by
      have h1 : 4 * (x_lo - 1 / 4) / η ≤ (⌈4 * (x_lo - 1 / 4) / η⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [K]; push_cast; linarith
    rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 := (div_le_iff₀ hη_pos).mp hceil
    linarith
  have hxgrid_mem : ∀ r : Fin K, 1 / 4 ≤ xgrid r.val ∧ xgrid r.val ≤ x_lo := by
    intro r
    have hrK : (r.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast r.isLt.le
    constructor
    · dsimp only [xgrid]
      have hnn : 0 ≤ (r.val : ℝ) * (x_lo - 1 / 4) / (K : ℝ) := by positivity
      linarith
    · dsimp only [xgrid]
      have hle : (r.val : ℝ) * (x_lo - 1 / 4) / (K : ℝ) ≤ x_lo - 1 / 4 := by
        rw [div_le_iff₀ hK_pos]; nlinarith
      linarith
  have hg_grid : ∀ r : Fin K, η ≤ g (xgrid r.val) := fun r =>
    g_ge_min_on_Icc hx_lo_gt.le (hxgrid_mem r).1 (hxgrid_mem r).2
  have hgrid_gap : ∀ᶠ n : ℕ in atTop, ∀ r : Fin K,
      xgrid r.val / 2 + 3 * η / 4 ≤
        1 - (1 - 1 / (n : ℝ)) ^ ⌊xgrid r.val * (n : ℝ)⌋₊ := by
    rw [Filter.eventually_all]
    intro r
    have hxr_pos : 0 < xgrid r.val := by linarith [(hxgrid_mem r).1]
    have hlim : Tendsto (fun n : ℕ => 1 - (1 - 1 / (n : ℝ)) ^ ⌊xgrid r.val * (n : ℝ)⌋₊)
        atTop (nhds (1 - Real.exp (-xgrid r.val))) :=
      tendsto_const_nhds.sub (tendsto_one_sub_inv_pow_floor (xgrid r.val) hxr_pos)
    have hlt : xgrid r.val / 2 + 3 * η / 4 < 1 - Real.exp (-xgrid r.val) := by
      have := hg_grid r; unfold g at this; linarith
    filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with n hn using hn.le
  have hsmall_eps : ∀ᶠ n : ℕ in atTop,
      ((smallStopEvent n).card : ℝ) / (n : ℝ) ^ (2 * n) < ε / 8 :=
    small_stop_prob_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))
  have hgrid_eps : ∀ᶠ n : ℕ in atTop,
      (K : ℝ) * (16 / (η ^ 2 * (n : ℝ))) < ε / 8 := by
    have h0 : Tendsto (fun n : ℕ => ((K : ℝ) * 16 / η ^ 2) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))] with n hn
    have : ((K : ℝ) * 16 / η ^ 2) / (n : ℝ) = (K : ℝ) * (16 / (η ^ 2 * (n : ℝ))) := by ring
    linarith
  have hfloor_eps : ∀ᶠ n : ℕ in atTop,
      1 / (2 * (n : ℝ)) < min (η / 8) (ε / 4) := by
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hmin_pos : (0 : ℝ) < min (η / 8) (ε / 4) := lt_min (by positivity) (by positivity)
    filter_upwards [h0.eventually (gt_mem_nhds hmin_pos)] with n hn
    have : (1 / 2 : ℝ) / (n : ℝ) = 1 / (2 * (n : ℝ)) := by ring
    linarith
  filter_upwards [eventually_ge_atTop 24, hgrid_gap, hsmall_eps, hgrid_eps, hfloor_eps] with
      n hn hgap_n hsmall_n hgrid_n hfloor_n
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNpos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := pow_pos hn_pos _
  set t_lo : ℕ := ⌊x_lo * (n : ℝ)⌋₊
  set E_small : Finset (Ω n) := smallStopEvent n
  let E_grid_r : Fin K → Finset (Ω n) := fun r =>
    let tr := ⌊xgrid r.val * (n : ℝ)⌋₊
    let μr := (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ tr)
    Finset.univ.filter (fun w : Ω n => η / 4 * (n : ℝ) ≤ |(OMA.S_mo_456826.distinctCount w tr : ℝ) - μr|)
  set E_bad : Finset (Ω n) := E_small ∪ (Finset.univ : Finset (Fin K)).biUnion E_grid_r
  have hgood : ∀ w : Ω n, w ∉ E_bad → t_lo < OMA.S_mo_456826.stopTime w := by
    intro w hw
    by_contra hle
    push Not at hle
    have hspec := stopTime_spec hn1 w
    set m := OMA.S_mo_456826.finalN w
    have hm1 : 1 ≤ m := by omega
    have h2m_le : 2 * m ≤ t_lo := by omega
    have hdm : OMA.S_mo_456826.distinctCount w (2 * m) ≤ m := by
      have : OMA.S_mo_456826.distinctCount w (2 * m) = m := by
        rw [← hspec.2]; rfl
      omega
    by_cases hm6 : m ≤ n / 6
    · apply hw
      refine Finset.mem_union_left _ ?_
      simp only [E_small, smallStopEvent, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm6⟩, hdm⟩
    · have h2m_ge : ⌊xgrid 0 * (n : ℝ)⌋₊ ≤ 2 * m := by
        have h1 : (1 / 4 : ℝ) * (n : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
          have h9 : n ≤ 8 * m := by omega
          have h9R : (n : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast h9
          push_cast; linarith
        have hx0 : xgrid 0 = 1 / 4 := by dsimp only [xgrid]; simp
        rw [hx0]
        exact Nat.floor_le_of_le h1
      have hxK : xgrid K = x_lo := by
        dsimp only [xgrid]; field_simp [hK_pos.ne']; ring
      have hf_mono : ∀ r : ℕ, ⌊xgrid r * (n : ℝ)⌋₊ ≤ ⌊xgrid (r + 1) * (n : ℝ)⌋₊ := by
        intro r
        refine Nat.floor_mono ?_
        dsimp only [xgrid]
        have h1 : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : (r : ℝ) * (x_lo - 1 / 4) / (K : ℝ) ≤
            ((r + 1 : ℕ) : ℝ) * (x_lo - 1 / 4) / (K : ℝ) := by gcongr
        nlinarith
      obtain ⟨r, hr_lo, hr_hi⟩ := exists_grid_interval hK_ge1
        (fun r => ⌊xgrid r * (n : ℝ)⌋₊) hf_mono h2m_ge (by rw [hxK]; exact h2m_le)
      have hnot_r : w ∉ E_grid_r r := fun h =>
        hw (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, h⟩))
      set tr := ⌊xgrid r.val * (n : ℝ)⌋₊
      set μr := (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ tr)
      have hw' : |(OMA.S_mo_456826.distinctCount w tr : ℝ) - μr| < η / 4 * (n : ℝ) := by
        simpa [E_grid_r, tr, μr] using hnot_r
      have hD_gt : μr - η / 4 * (n : ℝ) < (OMA.S_mo_456826.distinctCount w tr : ℝ) := by
        linarith [(abs_lt.mp hw').1]
      have hD_mono : (OMA.S_mo_456826.distinctCount w tr : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_trans (distinctCount_mono w hr_lo) hdm
      have hμ_ge : (xgrid r.val / 2 + 3 * η / 4) * (n : ℝ) ≤ μr := by
        have h1 := mul_le_mul_of_nonneg_left (hgap_n r) hn_pos.le
        dsimp only [μr, tr]
        linarith
      have hm_le : (m : ℝ) ≤ xgrid (r.val + 1) * (n : ℝ) / 2 := by
        have h1 : (2 * m : ℝ) ≤ (⌊xgrid (r.val + 1) * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hr_hi
        have h2 : (⌊xgrid (r.val + 1) * (n : ℝ)⌋₊ : ℝ) ≤ xgrid (r.val + 1) * (n : ℝ) :=
          Nat.floor_le (by
            have : 0 ≤ xgrid (r.val + 1) := by dsimp only [xgrid]; positivity
            positivity)
        linarith
      have hstep_x : xgrid (r.val + 1) = xgrid r.val + (x_lo - 1 / 4) / (K : ℝ) := by
        dsimp only [xgrid]; push_cast; ring
      rw [hstep_x] at hm_le
      have hbad_ineq : (xgrid r.val / 2 + η / 2) * (n : ℝ) <
          (xgrid r.val / 2 + ((x_lo - 1 / 4) / (K : ℝ)) / 2) * (n : ℝ) := by
        linarith
      have hbad2 : xgrid r.val / 2 + η / 2 < xgrid r.val / 2 + ((x_lo - 1 / 4) / (K : ℝ)) / 2 :=
        lt_of_mul_lt_mul_right hbad_ineq hn_pos.le
      linarith
  have hbad_prob : (E_bad.card : ℝ) / (n : ℝ) ^ (2 * n) < ε / 4 := by
    have hcard_bad : (E_bad.card : ℝ) ≤
        (E_small.card : ℝ) + ∑ r : Fin K, ((E_grid_r r).card : ℝ) := by
      have h1 : E_bad.card ≤ E_small.card + ((Finset.univ : Finset (Fin K)).biUnion E_grid_r).card :=
        Finset.card_union_le _ _
      have h2 : ((Finset.univ : Finset (Fin K)).biUnion E_grid_r).card ≤
          ∑ r : Fin K, (E_grid_r r).card := Finset.card_biUnion_le
      have h3 : (E_bad.card : ℝ) ≤ ((E_small.card + ∑ r : Fin K, (E_grid_r r).card : ℕ) : ℝ) := by
        exact_mod_cast le_trans h1 (Nat.add_le_add_left h2 _)
      simpa [Nat.cast_add, Nat.cast_sum] using h3
    have hdiv : (E_bad.card : ℝ) / (n : ℝ) ^ (2 * n) ≤
        (E_small.card : ℝ) / (n : ℝ) ^ (2 * n) +
        ∑ r : Fin K, ((E_grid_r r).card : ℝ) / (n : ℝ) ^ (2 * n) := by
      calc _ ≤ ((E_small.card : ℝ) + ∑ r : Fin K, ((E_grid_r r).card : ℝ)) / (n : ℝ) ^ (2 * n) :=
            div_le_div_of_nonneg_right hcard_bad hNpos.le
        _ = (E_small.card : ℝ) / (n : ℝ) ^ (2 * n) +
            (∑ r : Fin K, ((E_grid_r r).card : ℝ)) / (n : ℝ) ^ (2 * n) := add_div ..
        _ = _ := by rw [Finset.sum_div]
    have hgrid_sum : (∑ r : Fin K, ((E_grid_r r).card : ℝ) / (n : ℝ) ^ (2 * n)) ≤
        (K : ℝ) * (16 / (η ^ 2 * (n : ℝ))) := by
      have hterm : ∀ r : Fin K,
          ((E_grid_r r).card : ℝ) / (n : ℝ) ^ (2 * n) ≤ 16 / (η ^ 2 * (n : ℝ)) := by
        intro r
        have htr_le : ⌊xgrid r.val * (n : ℝ)⌋₊ ≤ 2 * n := by
          have h1 : (⌊xgrid r.val * (n : ℝ)⌋₊ : ℝ) ≤ xgrid r.val * (n : ℝ) :=
            Nat.floor_le (by have := (hxgrid_mem r).1; positivity)
          have h2 : xgrid r.val * (n : ℝ) ≤ (2 * n : ℝ) := by
            have := (hxgrid_mem r).2; nlinarith
          exact_mod_cast le_trans h1 h2
        have hch := chebyshev_distinctCount hn2 htr_le (by positivity : 0 < η / 4 * (n : ℝ))
        have hsimp : (n : ℝ) / (η / 4 * (n : ℝ)) ^ 2 = 16 / (η ^ 2 * (n : ℝ)) := by
          field_simp [hη_pos.ne', hn_pos.ne']; ring
        rw [hsimp] at hch
        exact hch
      calc _ ≤ ∑ _r : Fin K, (16 / (η ^ 2 * (n : ℝ))) := Finset.sum_le_sum fun r _ => hterm r
        _ = (K : ℝ) * (16 / (η ^ 2 * (n : ℝ))) := by simp
    linarith
  have hexp_ge := expectedN_div_ge_of_bad hn1 E_bad hgood
  have htlo_div : x_lo / 2 - 1 / (2 * (n : ℝ)) < (t_lo : ℝ) / (2 * (n : ℝ)) := by
    have h1 : x_lo * (n : ℝ) - 1 < (t_lo : ℝ) := by
      have := Nat.lt_floor_add_one (x_lo * (n : ℝ)); linarith
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    have : (x_lo / 2 - 1 / (2 * (n : ℝ))) * (2 * (n : ℝ)) = x_lo * (n : ℝ) - 1 := by
      field_simp [hn_pos.ne']
    linarith
  have hprod_ge : c / 2 - ε <
      (1 - (E_bad.card : ℝ) / (n : ℝ) ^ (2 * n)) * ((t_lo : ℝ) / (2 * (n : ℝ))) := by
    have h2 : (t_lo : ℝ) / (2 * (n : ℝ)) ≤ 1 := by
      have htl : (t_lo : ℝ) ≤ x_lo * (n : ℝ) := Nat.floor_le (by positivity)
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      nlinarith
    have h3 : (1 - (E_bad.card : ℝ) / (n : ℝ) ^ (2 * n)) * ((t_lo : ℝ) / (2 * (n : ℝ))) ≥
        (t_lo : ℝ) / (2 * (n : ℝ)) - (E_bad.card : ℝ) / (n : ℝ) ^ (2 * n) := by
      have : (E_bad.card : ℝ) / (n : ℝ) ^ (2 * n) * ((t_lo : ℝ) / (2 * (n : ℝ))) ≤
          (E_bad.card : ℝ) / (n : ℝ) ^ (2 * n) * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hfl2 : 1 / (2 * (n : ℝ)) < ε / 4 := lt_of_lt_of_le hfloor_n (min_le_right _ _)
    have hxlo2 : c / 2 - ε / 4 ≤ x_lo / 2 := by dsimp only [x_lo]; linarith
    linarith
  linarith

private lemma expectedN_div_tendsto {c : ℝ} (hc1 : 1 < c) (hc2 : c < 2) (hgc : g c = 0) :
    Tendsto (fun n : ℕ => OMA.S_mo_456826.expectedN n / (n : ℝ)) atTop (nhds (c / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    ((expectedN_div_upper hc1 hc2 hgc hε).and (expectedN_div_lower hc1 hc2 hgc hε)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have ⟨hU, hL⟩ := hN n hn
  exact ⟨by linarith, by linarith⟩

end MainLimit

end OMA_mo_456826

theorem OMA.solution : type_of% @OMA.S_mo_456826.main := by
  obtain ⟨c, hc1, hc2, hgc⟩ := OMA_mo_456826.exists_root_c
  refine ⟨c, by linarith, ?_, OMA_mo_456826.expectedN_div_tendsto hc1 hc2 hgc⟩
  unfold OMA_mo_456826.g at hgc
  linarith
