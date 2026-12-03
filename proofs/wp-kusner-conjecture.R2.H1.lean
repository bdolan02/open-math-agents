import OMAReductions.R_wp_kusner_conjecture_R2

/-!
# Proof of `wp-kusner-conjecture.R2.H1`

Proves the all-dimensional coordinate-level bound for Manhattan (`L^1`) equilateral sets:
for every `d : ℕ`, finite `L^1`-equilateral set `S : Finset (Fin d → ℝ)`, and omitted coordinate
`i : Fin d`,
`S.card ≤ 2 + ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1)`.

## Proof Method
- If `S.card ≤ 1`, the bound holds immediately (`S.card ≤ 2`).
- Otherwise `1 < S.card`, so `S` is nonempty and the common pairwise `L^1` distance `r` is strictly
  positive (picking distinct `a, b ∈ S` and a coordinate `k` where `a k ≠ b k`).
- For each `j ∈ Finset.univ.erase i`, choose a reference level `ref j ∈ S.image (fun x => x j)`.
- Define an explicit `ℝ`-linear map `T : (S → ℝ) →ₗ[ℝ] (Idx → ℝ)` where `Idx` indexes:
  1. total mass `∑ y : S, c y`,
  2. first `i`-moment `∑ y : S, c y * y.1 i`,
  3. for each `j ≠ i` and each non-reference level `v ∈ (S.image (· j)).erase (ref j)`,
     the fiber mass `∑ y : S, if y.1 j = v then c y else 0`.
- For any `c` in `ker T`:
  - Partitioning `0 = ∑ y : S, c y` by `y.1 j` shows the omitted reference fiber mass also vanishes,
    hence `∑ y : S, c y * |x.1 j - y.1 j| = 0` for every `j ≠ i` and every `x : S`.
  - If `c ≠ 0`, choose `x` in the finite support `{y : S | c y ≠ 0}` minimizing `x.1 i`. Every
    `y` with `c y ≠ 0` has `x.1 i ≤ y.1 i` (including tied levels `y.1 i = x.1 i`), so
    `∑ y : S, c y * |x.1 i - y.1 i| = ∑ y : S, c y * (y.1 i - x.1 i) = 0`.
  - Summing over all `j : Fin d` and interchanging sums gives `0 = ∑ y : S, c y * l1dist x.1 y.1`,
    which by equidistance and `l1dist x.1 x.1 = 0` equals `(-c x) * r`, contradicting `c x ≠ 0`
    and `0 < r`.
- Thus `T` is injective, so `LinearMap.finrank_le_finrank_of_injective` and
  `Module.finrank_fintype_fun_eq_card` yield `S.card ≤ Fintype.card Idx = 2 + ∑_{j ≠ i} (#levels_j - 1)`.

## Scope & Attribution
- Proves only the coordinate-level upper bound `H1`; the remaining branch `R2.H2` and Kusner's
  conjecture (`S.card ≤ 2 * d`) in general dimension remain open.
- Statement `wp-kusner-conjecture`: `@Dugongue`.
- Registered reduction `wp-kusner-conjecture.R2` (PR `#142331`): `@perturbedmuffin`.
- Formal proof of `wp-kusner-conjecture.R2.H1`: `@bdolan02`.
-/

namespace WP_Kusner_R2_H1

open OMA.S_wp_kusner_conjecture
open scoped Classical

private lemma l1dist_self {d : ℕ} (x : Fin d → ℝ) : l1dist x x = 0 := by
  simp [l1dist]

private lemma r_pos_of_one_lt_card {d : ℕ} {S : Finset (Fin d → ℝ)} {r : ℝ}
    (hcard : 1 < S.card)
    (hr : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) : 0 < r := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨k, hk⟩ : ∃ k : Fin d, a k ≠ b k := Function.ne_iff.mp hab
  have hpos : 0 < |a k - b k| := abs_pos.mpr (sub_ne_zero.mpr hk)
  have hle : |a k - b k| ≤ ∑ j : Fin d, |a j - b j| :=
    Finset.single_le_sum (f := fun j : Fin d => |a j - b j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ k)
  have hreq : ∑ j : Fin d, |a j - b j| = r := hr a ha b hb hab
  linarith

private lemma sum_abs_eq_zero_of_fibers {d : ℕ} {S : Finset (Fin d → ℝ)} (j : Fin d)
    (c : S → ℝ) (hfib : ∀ v ∈ S.image (fun x => x j), (∑ y : S, if y.1 j = v then c y else 0) = 0)
    (x : Fin d → ℝ) :
    (∑ y : S, c y * |x j - y.1 j|) = 0 := by
  have hmaps : ∀ y ∈ (Finset.univ : Finset S), y.1 j ∈ S.image (fun z => z j) :=
    fun y _ => Finset.mem_image_of_mem (fun z => z j) y.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun y : S => c y * |x j - y.1 j|)]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hrew : (∑ y ∈ Finset.univ.filter (fun y : S => y.1 j = v), c y * |x j - y.1 j|) =
      (∑ y ∈ Finset.univ.filter (fun y : S => y.1 j = v), c y) * |x j - v| := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyj : y.1 j = v := (Finset.mem_filter.mp hy).2
    rw [hyj]
  rw [hrew, Finset.sum_filter, hfib v hv, zero_mul]

private lemma sum_abs_omitted_eq_zero {d : ℕ} {S : Finset (Fin d → ℝ)} (i : Fin d)
    (c : S → ℝ) (htot : (∑ y : S, c y) = 0) (hmom : (∑ y : S, c y * y.1 i) = 0)
    (x : S) (hmin : ∀ y : S, c y ≠ 0 → x.1 i ≤ y.1 i) :
    (∑ y : S, c y * |x.1 i - y.1 i|) = 0 := by
  have hterm : ∀ y : S, c y * |x.1 i - y.1 i| = c y * y.1 i - x.1 i * c y := by
    intro y
    by_cases hcy : c y = 0
    · simp [hcy]
    · have hle : x.1 i ≤ y.1 i := hmin y hcy
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
  calc
    (∑ y : S, c y * |x.1 i - y.1 i|)
        = ∑ y : S, (c y * y.1 i - x.1 i * c y) := Finset.sum_congr rfl (fun y _ => hterm y)
    _ = (∑ y : S, c y * y.1 i) - ∑ y : S, x.1 i * c y := by rw [Finset.sum_sub_distrib]
    _ = (∑ y : S, c y * y.1 i) - x.1 i * ∑ y : S, c y := by rw [← Finset.mul_sum]
    _ = 0 := by rw [hmom, htot]; ring

private theorem bound_of_equilateral (d : ℕ) (S : Finset (Fin d → ℝ))
    (hS : ∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) (i : Fin d) :
    S.card ≤ 2 + ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1) := by
  by_cases hcard : S.card ≤ 1
  · omega
  have h1lt : 1 < S.card := by omega
  obtain ⟨r, hr⟩ := hS
  have hr_pos : 0 < r := r_pos_of_one_lt_card h1lt hr
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let ref : Fin d → ℝ :=
    fun j => (hSne.image (fun x => x j)).choose
  have href_mem : ∀ j : Fin d, ref j ∈ S.image (fun x => x j) :=
    fun j => (hSne.image (fun x => x j)).choose_spec
  let Idx :=
    Bool ⊕ Σ j : {j : Fin d // j ∈ Finset.univ.erase i},
      {v : ℝ // v ∈ (S.image (fun x => x j.1)).erase (ref j.1)}
  let T : (S → ℝ) →ₗ[ℝ] (Idx → ℝ) :=
    { toFun := fun c idx =>
        match idx with
        | Sum.inl false => ∑ y : S, c y
        | Sum.inl true => ∑ y : S, c y * y.1 i
        | Sum.inr ⟨j, v⟩ => ∑ y : S, if y.1 j.1 = v.1 then c y else 0
      map_add' := fun c₁ c₂ => by
        ext idx
        rcases idx with b | ⟨j, v⟩
        · cases b
          · simp [Finset.sum_add_distrib]
          · simp [add_mul, Finset.sum_add_distrib]
        · simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
      map_smul' := fun a c => by
        ext idx
        rcases idx with b | ⟨j, v⟩
        · cases b
          · simp [Finset.mul_sum]
          · simp [Finset.mul_sum, mul_assoc]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have htot : (∑ y : S, c y) = 0 := by
      have h := congrFun hc (Sum.inl false)
      simpa [T] using h
    have hmom : (∑ y : S, c y * y.1 i) = 0 := by
      have h := congrFun hc (Sum.inl true)
      simpa [T] using h
    have hfib_all : ∀ j ∈ Finset.univ.erase i,
        ∀ v ∈ S.image (fun x => x j), (∑ y : S, if y.1 j = v then c y else 0) = 0 := by
      intro j hj
      let j' : {j : Fin d // j ∈ Finset.univ.erase i} := ⟨j, hj⟩
      have hnonref : ∀ v ∈ (S.image (fun x => x j)).erase (ref j),
          (∑ y : S, if y.1 j = v then c y else 0) = 0 := by
        intro v hv
        have h := congrFun hc (Sum.inr ⟨j', ⟨v, hv⟩⟩)
        simpa [T] using h
      have hmaps : ∀ y ∈ (Finset.univ : Finset S), y.1 j ∈ S.image (fun z => z j) :=
        fun y _ => Finset.mem_image_of_mem (fun z => z j) y.2
      have hpart : (∑ v ∈ S.image (fun x => x j),
          ∑ y : S, if y.1 j = v then c y else 0) = 0 := by
        calc
          (∑ v ∈ S.image (fun x => x j), ∑ y : S, if y.1 j = v then c y else 0)
              = ∑ v ∈ S.image (fun x => x j),
                  ∑ y ∈ Finset.univ.filter (fun y : S => y.1 j = v), c y := by
                    refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
          _ = ∑ y : S, c y := Finset.sum_fiberwise_of_maps_to hmaps c
          _ = 0 := htot
      have href_zero : (∑ y : S, if y.1 j = ref j then c y else 0) = 0 := by
        have hsplit := Finset.add_sum_erase (S.image (fun x => x j))
          (fun v => ∑ y : S, if y.1 j = v then c y else 0) (href_mem j)
        have herase_zero : (∑ v ∈ (S.image (fun x => x j)).erase (ref j),
            ∑ y : S, if y.1 j = v then c y else 0) = 0 :=
          Finset.sum_eq_zero hnonref
        linarith
      intro v hv
      by_cases hveq : v = ref j
      · rw [hveq]; exact href_zero
      · exact hnonref v (Finset.mem_erase.mpr ⟨hveq, hv⟩)
    by_contra hc_ne
    have hsupp_ne : (Finset.univ.filter (fun y : S => c y ≠ 0)).Nonempty := by
      obtain ⟨y, hy⟩ : ∃ y : S, c y ≠ 0 := Function.ne_iff.mp hc_ne
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    obtain ⟨x, hx_supp, hx_min⟩ :=
      Finset.exists_min_image (Finset.univ.filter (fun y : S => c y ≠ 0)) (fun y : S => y.1 i) hsupp_ne
    have hcx_ne : c x ≠ 0 := (Finset.mem_filter.mp hx_supp).2
    have hcoord_zero : ∀ j : Fin d, (∑ y : S, c y * |x.1 j - y.1 j|) = 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        exact sum_abs_omitted_eq_zero j c htot hmom x (fun y hy =>
          hx_min y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩))
      · exact sum_abs_eq_zero_of_fibers j c (hfib_all j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)) x.1
    have hsum_l1 : (∑ y : S, c y * l1dist x.1 y.1) = 0 := by
      calc
        (∑ y : S, c y * l1dist x.1 y.1)
            = ∑ y : S, ∑ j : Fin d, c y * |x.1 j - y.1 j| := by
                refine Finset.sum_congr rfl fun y _ => ?_
                simp [l1dist, Finset.mul_sum]
        _ = ∑ j : Fin d, ∑ y : S, c y * |x.1 j - y.1 j| := Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero (fun j _ => hcoord_zero j)
    have hsum_eq : (∑ y : S, c y * l1dist x.1 y.1) = (-c x) * r := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset S) (fun y : S => c y * l1dist x.1 y.1) (Finset.mem_univ x)
      have hdiag : c x * l1dist x.1 x.1 = 0 := by rw [l1dist_self, mul_zero]
      have hoff : (∑ y ∈ (Finset.univ : Finset S).erase x, c y * l1dist x.1 y.1) =
          (∑ y ∈ (Finset.univ : Finset S).erase x, c y) * r := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hxy : x.1 ≠ y.1 := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h).symm
        rw [hr x.1 x.2 y.1 y.2 hxy]
      have htot_split := Finset.add_sum_erase (Finset.univ : Finset S) c (Finset.mem_univ x)
      have herase_c : (∑ y ∈ (Finset.univ : Finset S).erase x, c y) = -c x := by linarith
      rw [← hsplit, hdiag, zero_add, hoff, herase_c]
    have hprod_zero : (-c x) * r = 0 := by linarith
    rcases mul_eq_zero.mp hprod_zero with hncx | hr0
    · exact hcx_ne (by linarith)
    · linarith
  have hrank : Module.finrank ℝ (S → ℝ) ≤ Module.finrank ℝ (Idx → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hT_inj
  rw [Module.finrank_fintype_fun_eq_card ℝ, Module.finrank_fintype_fun_eq_card ℝ] at hrank
  have hdom : Fintype.card S = S.card := Fintype.card_coe S
  have hcod : Fintype.card Idx =
      2 + ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1) := by
    simp only [Idx, Fintype.card_sum, Fintype.card_bool, Fintype.card_sigma, Fintype.card_coe]
    rw [Finset.sum_coe_sort (Finset.univ.erase i)
      (fun j => ((S.image (fun x => x j)).erase (ref j)).card)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.card_erase_of_mem (href_mem j)
  omega

end WP_Kusner_R2_H1

theorem OMA.solution : OMA.R_wp_kusner_conjecture_R2.H1 :=
  WP_Kusner_R2_H1.bound_of_equilateral
