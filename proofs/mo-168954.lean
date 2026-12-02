import OMAStatements.S_mo_168954
import Mathlib

/-!
# Proof of MO 168954: A regular, connected, locally connected space without cut points
  having no base of connected open sets with connected complements

This file proves `OMA.S_mo_168954.main`: there exists an infinite, regular (`T3Space`),
connected, locally connected topological space `X : Type` without cut points
(`∀ x : X, IsConnected ({x}ᶜ : Set X)`) that admits no topological basis `B` whose
members satisfy `∀ U ∈ B, IsPreconnected U ∧ IsPreconnected Uᶜ`.

## Attribution and Proof Outline

Posed on MathOverflow 168954 and formalized in upstream `statements/mo-168954.lean` (`@futurum-dev`).
We construct an explicit metric counterexample `X` as a subspace of `E := lp (fun _ : ℕ => ℝ) ⊤`:
1. Take a base triangle `BSet ⊆ E` in coordinates `(0, 1)` with vertices `(0, 0)`, `(1, 0)`, `(0, 1)`.
2. For each `n : ℕ`, attach a piecewise-linear height-1 arch `A_n` in the dedicated coordinate `n + 2`
   whose endpoints on the bottom edge of `BSet` are `a n = 1 / (2n + 3)` and `b n = 1 / (2n + 2)`,
   which converge to the origin `p₀ = (0, 0, 0, ...)`.
3. As a subspace of the normed space `E`, `X` is a metric space (hence `T3Space`), infinite,
   and path-connected (`ConnectedSpace`).
4. Parametrizing `BSet` by a 3-periodic continuous curve shows `BSet \ {x}` is connected for
   every `x`, and each arch `A_n \ {x}` meets `BSet \ {x}` at its remaining endpoint(s), so
   `X` has no cut points (`∀ x : X, IsConnected {x}ᶜ`).
5. Using the `ℓ^∞` characterization `dist u v ≤ r ↔ ∀ k, |u k - v k| ≤ r`, every point `x ∈ X`
   has arbitrarily small path-connected closed balls (at `p₀`, taking radii `r = 2 / (4k + 7)`
   in the gaps between `b (k + 1)` and `a k`), proving `LocallyConnectedSpace X`.
6. Any open `U ∋ p₀` contained in `Metric.ball p₀ (1 / 2)` swallows both endpoints `a N, b N`
   of some arch `A_N` while missing its apex `archPt N (1 / 2)` and the vertex `(1, 0)`.
   Thus `O₁ = {y | 0 < y (N + 2)}` and `O₂ = A_Nᶜ` disconnect `Uᶜ`.
-/

namespace OMA.P_mo_168954

open Set Filter Topology Metric
open scoped ENNReal

abbrev E := lp (fun _ : ℕ => ℝ) ⊤

/-! ### Section 1: Coordinates and `ℓ^∞` metric helpers -/

private noncomputable def basisVec (j : ℕ) : E :=
  ⟨Pi.single (M := fun _ : ℕ => ℝ) j (1 : ℝ), by
    change Memℓp (Pi.single (M := fun _ : ℕ => ℝ) j (1 : ℝ)) ⊤
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]⟩

private lemma basisVec_apply (j k : ℕ) : basisVec j k = if k = j then 1 else 0 := by
  change Pi.single (M := fun _ : ℕ => ℝ) j (1 : ℝ) k = if k = j then 1 else 0
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

private lemma dist_le_iff {u v : E} {r : ℝ} (hr : 0 ≤ r) :
    dist u v ≤ r ↔ ∀ k : ℕ, |u k - v k| ≤ r := by
  constructor
  · intro h k
    rw [dist_eq_norm] at h
    have h1 := lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) (u - v) k
    simpa [Real.norm_eq_abs, lp.coeFn_sub] using h1.trans h
  · intro h
    rw [dist_eq_norm]
    exact lp.norm_le_of_forall_le hr fun k => by
      simpa [Real.norm_eq_abs, lp.coeFn_sub] using h k

private lemma continuous_eval_coord (k : ℕ) : Continuous (fun u : E => u k) := by
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  exact (lp.lipschitzWith_one_eval ⊤ k).continuous

/-! ### Section 2: Geometry of the base triangle and arches -/

private noncomputable def pt2 (x y : ℝ) : E := x • basisVec 0 + y • basisVec 1

private lemma pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := by
  change x * basisVec 0 0 + y * basisVec 1 0 = x
  simp [basisVec_apply]

private lemma pt2_apply_one (x y : ℝ) : pt2 x y 1 = y := by
  change x * basisVec 0 1 + y * basisVec 1 1 = y
  simp [basisVec_apply]

private lemma pt2_apply_ge_two (x y : ℝ) (k : ℕ) : pt2 x y (k + 2) = 0 := by
  change x * basisVec 0 (k + 2) + y * basisVec 1 (k + 2) = 0
  simp [basisVec_apply]

private lemma continuous_pt2 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => pt2 (f t) (g t) :=
  (hf.smul continuous_const).add (hg.smul continuous_const)

private noncomputable def a (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 3)
private noncomputable def b (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 2)
private def tent (t : ℝ) : ℝ := 1 - |2 * t - 1|

private lemma a_pos (n : ℕ) : 0 < a n := by unfold a; positivity
private lemma b_pos (n : ℕ) : 0 < b n := by unfold b; positivity

private lemma a_lt_b (n : ℕ) : a n < b n := by
  unfold a b
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

private lemma b_le_half (n : ℕ) : b n ≤ 1 / 2 := by
  unfold b
  rw [one_div_le_one_div (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma b_sub_a_le_one (n : ℕ) : b n - a n ≤ 1 := by
  have ha := a_pos n
  have hb := b_le_half n
  linarith

private lemma b_succ_lt_a (n : ℕ) : b (n + 1) < a n := by
  unfold a b
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast; linarith

private lemma a_antitone {m n : ℕ} (h : m ≤ n) : a n ≤ a m := by
  unfold a
  apply one_div_le_one_div_of_le (by positivity)
  have : (m : ℝ) ≤ n := Nat.cast_le.mpr h
  linarith

private lemma b_antitone {m n : ℕ} (h : m ≤ n) : b n ≤ b m := by
  unfold b
  apply one_div_le_one_div_of_le (by positivity)
  have : (m : ℝ) ≤ n := Nat.cast_le.mpr h
  linarith

private lemma tent_eq_left {t : ℝ} (ht : t ≤ 1 / 2) : tent t = 2 * t := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]
  ring

private lemma tent_eq_right {t : ℝ} (ht : 1 / 2 ≤ t) : tent t = 2 * (1 - t) := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  ring

private lemma tent_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ tent t := by
  rcases le_total t (1 / 2) with h | h
  · rw [tent_eq_left h]; linarith
  · rw [tent_eq_right h]; linarith

private lemma tent_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < tent t := by
  rcases le_total t (1 / 2) with h | h
  · rw [tent_eq_left h]; linarith
  · rw [tent_eq_right h]; linarith

private lemma tent_zero : tent 0 = 0 := by unfold tent; norm_num
private lemma tent_one : tent 1 = 0 := by unfold tent; norm_num
private lemma tent_half : tent (1 / 2) = 1 := by unfold tent; norm_num

private lemma continuous_tent : Continuous tent :=
  continuous_const.sub (((continuous_const.mul continuous_id).sub continuous_const).abs)

private noncomputable def seg0 (t : ℝ) : E := pt2 t 0
private noncomputable def seg1 (t : ℝ) : E := pt2 (1 - t) t
private noncomputable def seg2 (t : ℝ) : E := pt2 0 t

private noncomputable def archPt (n : ℕ) (t : ℝ) : E :=
  ((1 - t) * a n + t * b n) • basisVec 0 + tent t • basisVec (n + 2)

private lemma archPt_apply_zero (n : ℕ) (t : ℝ) :
    archPt n t 0 = (1 - t) * a n + t * b n := by
  change ((1 - t) * a n + t * b n) * basisVec 0 0 + tent t * basisVec (n + 2) 0 =
    (1 - t) * a n + t * b n
  simp [basisVec_apply]

private lemma archPt_apply_one (n : ℕ) (t : ℝ) : archPt n t 1 = 0 := by
  change ((1 - t) * a n + t * b n) * basisVec 0 1 + tent t * basisVec (n + 2) 1 = 0
  simp [basisVec_apply]

private lemma archPt_apply_ge_two (n : ℕ) (t : ℝ) (k : ℕ) :
    archPt n t (k + 2) = if k = n then tent t else 0 := by
  simp only [archPt, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    basisVec_apply]
  have h0 : k + 2 ≠ 0 := by omega
  simp only [h0, ite_false, mul_zero, zero_add]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

private lemma archPt_zero (n : ℕ) : archPt n 0 = seg0 (a n) := by
  ext k
  cases k with
  | zero => simp [archPt_apply_zero, seg0, pt2_apply_zero]
  | succ k =>
    cases k with
    | zero => simp [archPt_apply_one, seg0, pt2_apply_one]
    | succ k => simp [archPt_apply_ge_two, seg0, pt2_apply_ge_two, tent_zero]

private lemma archPt_one (n : ℕ) : archPt n 1 = seg0 (b n) := by
  ext k
  cases k with
  | zero => simp [archPt_apply_zero, seg0, pt2_apply_zero]
  | succ k =>
    cases k with
    | zero => simp [archPt_apply_one, seg0, pt2_apply_one]
    | succ k => simp [archPt_apply_ge_two, seg0, pt2_apply_ge_two, tent_one]

private lemma continuous_seg0 : Continuous seg0 := continuous_pt2 continuous_id continuous_const
private lemma continuous_seg1 : Continuous seg1 :=
  continuous_pt2 (continuous_const.sub continuous_id) continuous_id
private lemma continuous_seg2 : Continuous seg2 := continuous_pt2 continuous_const continuous_id
private lemma continuous_archPt (n : ℕ) : Continuous (archPt n) :=
  ((((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).smul continuous_const).add
    (continuous_tent.smul continuous_const)

private def BSet : Set E :=
  (seg0 '' Icc 0 1) ∪ (seg1 '' Icc 0 1) ∪ (seg2 '' Icc 0 1)

private def XSet : Set E :=
  BSet ∪ ⋃ n : ℕ, archPt n '' Icc 0 1

private lemma mem_XSet_seg0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : seg0 t ∈ XSet :=
  Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))

private lemma mem_XSet_seg1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : seg1 t ∈ XSet :=
  Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))

private lemma mem_XSet_seg2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : seg2 t ∈ XSet :=
  Or.inl (Or.inr ⟨t, ht, rfl⟩)

private lemma mem_XSet_arch (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : archPt n t ∈ XSet :=
  Or.inr (mem_iUnion.mpr ⟨n, t, ht, rfl⟩)

private lemma BSet_apply_ge_two {p : E} (hp : p ∈ BSet) (k : ℕ) : p (k + 2) = 0 := by
  rcases hp with (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩ <;>
    simp [seg0, seg1, seg2, pt2_apply_ge_two]

/-! ### Section 3: Path connectedness helper in `E` -/

private def PathIn (V : Set E) (u v : E) : Prop :=
  ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ γ 0 = u ∧ γ 1 = v ∧ γ '' Icc 0 1 ⊆ V

private lemma PathIn.refl {V : Set E} {u : E} (hu : u ∈ V) : PathIn V u u :=
  ⟨fun _ => u, continuousOn_const, rfl, rfl, fun _ ⟨_, _, h⟩ => h ▸ hu⟩

private lemma PathIn.symm {V : Set E} {u v : E} (h : PathIn V u v) : PathIn V v u := by
  rcases h with ⟨γ, hcont, h0, h1, hsub⟩
  refine ⟨fun t => γ (1 - t), ?_, by simpa using h1, by simpa using h0, ?_⟩
  · refine hcont.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro t ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rintro y ⟨t, ht, rfl⟩
    exact hsub ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩

private lemma PathIn.trans {V : Set E} {u v w : E} (h1 : PathIn V u v) (h2 : PathIn V v w) :
    PathIn V u w := by
  rcases h1 with ⟨γ₁, hc₁, h10, h11, hs₁⟩
  rcases h2 with ⟨γ₂, hc₂, h20, h21, hs₂⟩
  let γ : ℝ → E := fun t => if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hjoin : γ₁ (2 * (1 / 2)) = γ₂ (2 * (1 / 2) - 1) := by
    have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h2 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    rw [h2, h1, h11, h20]
  have hc_left : ContinuousOn γ (Icc 0 (1 / 2)) := by
    have hEq : Set.EqOn γ (fun t => γ₁ (2 * t)) (Icc 0 (1 / 2)) := fun t ht => if_pos ht.2
    have hlin : Continuous fun t : ℝ => 2 * t := continuous_const.mul continuous_id
    refine (hc₁.comp hlin.continuousOn ?_).congr hEq
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc_right : ContinuousOn γ (Icc (1 / 2) 1) := by
    have hEq : Set.EqOn γ (fun t => γ₂ (2 * t - 1)) (Icc (1 / 2) 1) := by
      intro t ht
      by_cases hle : t ≤ 1 / 2
      · have heq : t = 1 / 2 := le_antisymm hle ht.1
        subst heq; simp only [γ, if_pos le_rfl]; exact hjoin
      · simp only [γ, if_neg hle]
    have hlin : Continuous fun t : ℝ => 2 * t - 1 :=
      (continuous_const.mul continuous_id).sub continuous_const
    refine (hc₂.comp hlin.continuousOn ?_).congr hEq
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcov : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
    ext t; simp only [mem_Icc, mem_union]; constructor <;> intro h
    · rcases le_total t (1 / 2) with hl | hr
      · exact Or.inl ⟨h.1, hl⟩
      · exact Or.inr ⟨hr, h.2⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · rw [hcov]
    exact hc_left.union_of_isClosed hc_right isClosed_Icc isClosed_Icc
  · simp [γ, h10]
  · simp only [γ, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ite_false]
    convert h21 using 2; norm_num
  · rintro y ⟨t, ht, rfl⟩
    by_cases hle : t ≤ 1 / 2
    · simp only [γ, if_pos hle]
      exact hs₁ ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · simp only [γ, if_neg hle]
      exact hs₂ ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

private lemma PathIn.mono {V W : Set E} {u v : E} (h : PathIn V u v) (hVW : V ⊆ W) :
    PathIn W u v := by
  rcases h with ⟨γ, hc, h0, h1, hs⟩
  exact ⟨γ, hc, h0, h1, hs.trans hVW⟩

private lemma PathIn.of_curve {V : Set E} {f : ℝ → E} (hf : Continuous f) {s₀ s₁ : ℝ}
    (hsub : ∀ s, (s₀ ≤ s ∧ s ≤ s₁ ∨ s₁ ≤ s ∧ s ≤ s₀) → f s ∈ V) :
    PathIn V (f s₀) (f s₁) := by
  refine ⟨fun t => f ((1 - t) * s₀ + t * s₁), ?_, by simp, by simp, ?_⟩
  · exact (hf.comp (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))).continuousOn
  · rintro y ⟨t, ht, rfl⟩
    apply hsub
    rcases le_total s₀ s₁ with hle | hle
    · left; constructor <;> nlinarith [ht.1, ht.2]
    · right; constructor <;> nlinarith [ht.1, ht.2]

private lemma isPreconnected_of_pathIn {V : Set E} {x₀ : E}
    (h : ∀ y ∈ V, PathIn V x₀ y) : IsPreconnected V := by
  classical
  by_cases hV : V.Nonempty
  · have hEq : V = ⋃ y : V, (Classical.choose (h y.1 y.2)) '' Icc 0 1 := by
      ext z; constructor
      · intro hz
        obtain ⟨_, _, h1, _⟩ := Classical.choose_spec (h z hz)
        exact mem_iUnion.mpr ⟨⟨z, hz⟩, 1, by norm_num, h1⟩
      · intro hz
        rcases mem_iUnion.mp hz with ⟨⟨y, hy⟩, hz'⟩
        exact (Classical.choose_spec (h y hy)).2.2.2 hz'
    rw [hEq]
    refine isPreconnected_iUnion ⟨x₀, mem_iInter.mpr fun y =>
      ⟨0, by norm_num, (Classical.choose_spec (h y.1 y.2)).2.1⟩⟩ fun y =>
      isPreconnected_Icc.image _ (Classical.choose_spec (h y.1 y.2)).1
  · rw [not_nonempty_iff_eq_empty.mp hV]
    exact isPreconnected_empty

/-! ### Section 4: `ConnectedSpace X` and no cut points via 3-periodic `tri` -/

private noncomputable def tri0 (t : ℝ) : E :=
  if t ≤ 1 then seg0 t else if t ≤ 2 then seg1 (t - 1) else seg2 (3 - t)

private lemma continuousOn_tri0 : ContinuousOn tri0 (Icc 0 3) := by
  have hc1 : ContinuousOn tri0 (Icc 0 1) :=
    continuous_seg0.continuousOn.congr fun t ht => if_pos ht.2
  have hc2 : ContinuousOn tri0 (Icc 1 2) := by
    have hf : Continuous fun t : ℝ => seg1 (t - 1) :=
      continuous_seg1.comp (continuous_id.sub continuous_const)
    refine hf.continuousOn.congr ?_
    intro t ht
    by_cases h1 : t ≤ 1
    · have heq : t = 1 := le_antisymm h1 ht.1
      subst heq; simp [tri0, seg0, seg1]
    · simp [tri0, h1, ht.2]
  have hc3 : ContinuousOn tri0 (Icc 2 3) := by
    have hf : Continuous fun t : ℝ => seg2 (3 - t) :=
      continuous_seg2.comp (continuous_const.sub continuous_id)
    refine hf.continuousOn.congr ?_
    intro t ht
    by_cases h2 : t ≤ 2
    · have heq : t = 2 := le_antisymm h2 ht.1
      subst heq; simp [tri0, seg1, seg2]; congr 1 <;> norm_num
    · have h1 : ¬ t ≤ 1 := by linarith
      simp [tri0, h1, h2]
  have h12 : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 := by
    ext t; simp only [mem_Icc, mem_union]; constructor <;> intro h
    · rcases le_total t 1 with hl | hr
      · exact Or.inl ⟨h.1, hl⟩
      · exact Or.inr ⟨hr, h.2⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have h123 : Icc (0 : ℝ) 3 = Icc 0 2 ∪ Icc 2 3 := by
    ext t; simp only [mem_Icc, mem_union]; constructor <;> intro h
    · rcases le_total t 2 with hl | hr
      · exact Or.inl ⟨h.1, hl⟩
      · exact Or.inr ⟨hr, h.2⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have hc12 : ContinuousOn tri0 (Icc 0 2) := by
    rw [h12]
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  rw [h123]
  exact hc12.union_of_isClosed hc3 isClosed_Icc isClosed_Icc

private noncomputable def tri (t : ℝ) : E :=
  if t ≤ 3 then tri0 t else tri0 (t - 3)

private lemma tri_zero_eq_three : tri0 0 = tri0 3 := by
  have h31 : ¬ ((3 : ℝ) ≤ 1) := by norm_num
  have h32 : ¬ ((3 : ℝ) ≤ 2) := by norm_num
  simp [tri0, h31, h32, seg0, seg2]

private lemma continuousOn_tri : ContinuousOn tri (Icc 0 6) := by
  have hc1 : ContinuousOn tri (Icc 0 3) :=
    continuousOn_tri0.congr fun t ht => if_pos ht.2
  have hc2 : ContinuousOn tri (Icc 3 6) := by
    have hcomp : ContinuousOn (fun t => tri0 (t - 3)) (Icc 3 6) := by
      refine continuousOn_tri0.comp (continuous_id.sub continuous_const).continuousOn ?_
      intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hcomp.congr ?_
    intro t ht
    by_cases h3 : t ≤ 3
    · have heq : t = 3 := le_antisymm h3 ht.1
      subst heq; simp [tri, tri_zero_eq_three]
    · simp [tri, h3]
  have hcov : Icc (0 : ℝ) 6 = Icc 0 3 ∪ Icc 3 6 := by
    ext t; simp only [mem_Icc, mem_union]; constructor <;> intro h
    · rcases le_total t 3 with hl | hr
      · exact Or.inl ⟨h.1, hl⟩
      · exact Or.inr ⟨hr, h.2⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hcov]
  exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc

private lemma tri0_mem_BSet {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) : tri0 t ∈ BSet := by
  unfold tri0
  by_cases h1 : t ≤ 1
  · rw [if_pos h1]; exact Or.inl (Or.inl ⟨t, ⟨ht.1, h1⟩, rfl⟩)
  · rw [if_neg h1]
    by_cases h2 : t ≤ 2
    · rw [if_pos h2]; exact Or.inl (Or.inr ⟨t - 1, ⟨by linarith, by linarith⟩, rfl⟩)
    · rw [if_neg h2]; exact Or.inr ⟨3 - t, ⟨by linarith [ht.2], by linarith⟩, rfl⟩

private lemma tri_mem_BSet {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 6) : tri t ∈ BSet := by
  unfold tri
  by_cases h3 : t ≤ 3
  · rw [if_pos h3]; exact tri0_mem_BSet ⟨ht.1, h3⟩
  · rw [if_neg h3]; exact tri0_mem_BSet ⟨by linarith, by linarith [ht.2]⟩

private lemma tri0_injOn : InjOn tri0 (Ico 0 3) := by
  intro s hs t ht heq
  have h0 := congrArg (fun u : E => u 0) heq
  have h1 := congrArg (fun u : E => u 1) heq
  unfold tri0 at h0 h1
  by_cases hs1 : s ≤ 1 <;> by_cases ht1 : t ≤ 1
  · simp [hs1, ht1, seg0, pt2_apply_zero] at h0; exact h0
  · by_cases ht2 : t ≤ 2
    · simp [hs1, ht1, ht2, seg0, seg1, pt2_apply_zero, pt2_apply_one] at h0 h1
      linarith
    · simp [hs1, ht1, ht2, seg0, seg2, pt2_apply_zero, pt2_apply_one] at h0 h1
      linarith [ht.2]
  · by_cases hs2 : s ≤ 2
    · simp [hs1, hs2, ht1, seg0, seg1, pt2_apply_zero, pt2_apply_one] at h0 h1
      linarith
    · simp [hs1, hs2, ht1, seg0, seg2, pt2_apply_zero, pt2_apply_one] at h0 h1
      linarith [hs.2]
  · by_cases hs2 : s ≤ 2 <;> by_cases ht2 : t ≤ 2
    · simp [hs1, hs2, ht1, ht2, seg1, pt2_apply_one] at h1; linarith
    · simp [hs1, hs2, ht1, ht2, seg1, seg2, pt2_apply_zero, pt2_apply_one] at h0 h1
      linarith
    · simp [hs1, hs2, ht1, ht2, seg1, seg2, pt2_apply_zero, pt2_apply_one] at h0 h1
      linarith
    · simp [hs1, hs2, ht1, ht2, seg2, pt2_apply_one] at h1; linarith

private lemma mem_BSet_iff_tri0 {p : E} : p ∈ BSet ↔ ∃ t ∈ Ico (0 : ℝ) 3, tri0 t = p := by
  constructor
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, by simp [tri0, ht.2]⟩
    · by_cases ht0 : t = 0
      · subst ht0; exact ⟨1, by norm_num, by simp [tri0, seg0, seg1]⟩
      · refine ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        have hgt : ¬ t + 1 ≤ 1 := by linarith [ht.1, lt_of_le_of_ne ht.1 (Ne.symm ht0)]
        have hle : t + 1 ≤ 2 := by linarith [ht.2]
        simp [tri0, hgt, hle]
    · by_cases ht0 : t = 0
      · subst ht0; exact ⟨0, by norm_num, by simp [tri0, seg0, seg2]⟩
      · by_cases ht1 : t = 1
        · subst ht1
          refine ⟨2, by norm_num, ?_⟩
          have h21 : ¬ ((2 : ℝ) ≤ 1) := by norm_num
          simp [tri0, h21, seg1, seg2]
          norm_num
        · refine ⟨3 - t, ⟨by linarith [ht.2], by linarith [lt_of_le_of_ne ht.1 (Ne.symm ht0)]⟩, ?_⟩
          have h1 : ¬ 3 - t ≤ 1 := by linarith [lt_of_le_of_ne ht.2 ht1]
          have h2 : ¬ 3 - t ≤ 2 := by linarith [lt_of_le_of_ne ht.2 ht1]
          simp [tri0, h1, h2]
  · rintro ⟨t, ht, rfl⟩
    exact tri0_mem_BSet ⟨ht.1, le_of_lt ht.2⟩

private lemma isConnected_BSet : IsConnected BSet := by
  have hEq : BSet = tri0 '' Icc 0 3 := by
    ext p; constructor
    · intro hp
      obtain ⟨t, ht, rfl⟩ := mem_BSet_iff_tri0.mp hp
      exact ⟨t, ⟨ht.1, le_of_lt ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact tri0_mem_BSet ht
  rw [hEq]
  exact (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 3)).image _ continuousOn_tri0

private lemma isConnected_BSet_diff (x : E) : IsConnected (BSet \ {x}) := by
  by_cases hxB : x ∈ BSet
  · obtain ⟨s₀, hs₀, rfl⟩ := mem_BSet_iff_tri0.mp hxB
    have hEq : BSet \ {tri0 s₀} = tri '' Ioo s₀ (s₀ + 3) := by
      ext p; constructor
      · rintro ⟨hpB, hpne⟩
        obtain ⟨u, hu, rfl⟩ := mem_BSet_iff_tri0.mp hpB
        have hune : u ≠ s₀ := fun h => hpne (by simp [h])
        rcases lt_or_gt_of_ne hune with hlt | hgt
        · refine ⟨u + 3, ⟨by linarith [hs₀.2, hu.1], by linarith⟩, ?_⟩
          by_cases hu0 : u = 0
          · subst hu0; simp [tri, tri_zero_eq_three]
          · have hgt3 : ¬ u + 3 ≤ 3 := by linarith [lt_of_le_of_ne hu.1 (Ne.symm hu0)]
            simp [tri, hgt3]
        · refine ⟨u, ⟨hgt, by linarith [hu.2, hs₀.1]⟩, ?_⟩
          simp [tri, le_of_lt hu.2]
      · rintro ⟨t, ht, rfl⟩
        have ht6 : t ∈ Icc (0 : ℝ) 6 := ⟨by linarith [hs₀.1, ht.1], by linarith [hs₀.2, ht.2]⟩
        refine ⟨tri_mem_BSet ht6, ?_⟩
        intro heq
        unfold tri at heq
        by_cases h3 : t ≤ 3
        · rw [if_pos h3] at heq
          by_cases ht3 : t = 3
          · subst ht3
            rw [← tri_zero_eq_three] at heq
            have : (0 : ℝ) = s₀ := tri0_injOn (by norm_num) hs₀ heq
            linarith [ht.2]
          · have : t = s₀ := tri0_injOn ⟨by linarith [hs₀.1, ht.1], lt_of_le_of_ne h3 ht3⟩ hs₀ heq
            linarith [ht.1]
        · rw [if_neg h3] at heq
          have : t - 3 = s₀ :=
            tri0_injOn ⟨by linarith, by linarith [ht.2, hs₀.2]⟩ hs₀ heq
          linarith [ht.2]
    rw [hEq]
    have hsub : Ioo s₀ (s₀ + 3) ⊆ Icc (0 : ℝ) 6 := fun t ht =>
      ⟨by linarith [hs₀.1, ht.1], by linarith [hs₀.2, ht.2]⟩
    exact (isConnected_Ioo (by linarith)).image _ (continuousOn_tri.mono hsub)
  · have hEq : BSet \ {x} = BSet := sdiff_singleton_eq_self hxB
    rw [hEq]
    exact isConnected_BSet

private lemma isConnected_XSet : IsConnected XSet := by
  have h0 : pt2 0 0 ∈ BSet := Or.inl (Or.inl ⟨0, by norm_num, rfl⟩)
  have h1 : ∀ n : ℕ, IsConnected (BSet ∪ archPt n '' Icc 0 1) := by
    intro n
    have hinter : (BSet ∩ archPt n '' Icc 0 1).Nonempty :=
      ⟨archPt n 0,
        archPt_zero n ▸ Or.inl (Or.inl ⟨a n, ⟨le_of_lt (a_pos n), by linarith [a_lt_b n, b_le_half n]⟩, rfl⟩),
        ⟨0, by norm_num, rfl⟩⟩
    exact isConnected_BSet.union hinter
      ((isConnected_Icc (by norm_num)).image _ (continuous_archPt n).continuousOn)
  have hEq : XSet = ⋃ n : ℕ, (BSet ∪ archPt n '' Icc 0 1) := by
    ext p; simp only [XSet, mem_union, mem_iUnion]
    constructor
    · rintro (hp | ⟨n, hp⟩)
      · exact ⟨0, Or.inl hp⟩
      · exact ⟨n, Or.inr hp⟩
    · rintro ⟨n, hp | hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨n, hp⟩
  rw [hEq]
  refine ⟨⟨pt2 0 0, mem_iUnion.mpr ⟨0, Or.inl h0⟩⟩, ?_⟩
  exact isPreconnected_iUnion ⟨pt2 0 0, mem_iInter.mpr fun _ => Or.inl h0⟩
    (fun n => (h1 n).isPreconnected)

private lemma isConnected_XSet_diff (x : E) : IsConnected (XSet \ {x}) := by
  obtain ⟨basePt, hbase⟩ := (isConnected_BSet_diff x).nonempty
  have ha_mem : ∀ n : ℕ, seg0 (a n) ∈ BSet := fun n =>
    Or.inl (Or.inl ⟨a n, ⟨le_of_lt (a_pos n), by linarith [a_lt_b n, b_le_half n]⟩, rfl⟩)
  have hb_mem : ∀ n : ℕ, seg0 (b n) ∈ BSet := fun n =>
    Or.inl (Or.inl ⟨b n, ⟨le_of_lt (b_pos n), by linarith [b_le_half n]⟩, rfl⟩)
  have hpiece : ∀ n : ℕ, IsConnected ((BSet \ {x}) ∪ ((archPt n '' Icc 0 1) \ {x})) := by
    intro n
    by_cases hxA : x ∈ archPt n '' Icc 0 1
    · rcases hxA with ⟨t₀, ht₀, rfl⟩
      by_cases ht0 : t₀ = 0
      · subst ht0
        have hEq : (archPt n '' Icc 0 1) \ {archPt n 0} = archPt n '' Ioc 0 1 := by
          ext p; constructor
          · rintro ⟨⟨t, ht, rfl⟩, hne⟩
            refine ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h => hne (by simp [h])), ht.2⟩, rfl⟩
          · rintro ⟨t, ht, rfl⟩
            refine ⟨⟨t, ⟨le_of_lt ht.1, ht.2⟩, rfl⟩, ?_⟩
            intro heq
            have h0 := congrArg (fun u : E => u 0) heq
            simp only [archPt_apply_zero] at h0
            have hlt := a_lt_b n
            nlinarith [ht.1]
        rw [hEq]
        have hinter : ((BSet \ {archPt n 0}) ∩ archPt n '' Ioc 0 1).Nonempty := by
          refine ⟨archPt n 1, ⟨archPt_one n ▸ hb_mem n, ?_⟩, ⟨1, by norm_num, rfl⟩⟩
          intro heq
          have h0 := congrArg (fun u : E => u 0) heq
          simp only [archPt_apply_zero] at h0
          linarith [a_lt_b n]
        exact (isConnected_BSet_diff _).union hinter
          ((isConnected_Ioc (by norm_num)).image _ (continuous_archPt n).continuousOn)
      · by_cases ht1 : t₀ = 1
        · subst ht1
          have hEq : (archPt n '' Icc 0 1) \ {archPt n 1} = archPt n '' Ico 0 1 := by
            ext p; constructor
            · rintro ⟨⟨t, ht, rfl⟩, hne⟩
              refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 (fun h => hne (by simp [h]))⟩, rfl⟩
            · rintro ⟨t, ht, rfl⟩
              refine ⟨⟨t, ⟨ht.1, le_of_lt ht.2⟩, rfl⟩, ?_⟩
              intro heq
              have h0 := congrArg (fun u : E => u 0) heq
              simp only [archPt_apply_zero] at h0
              have hlt := a_lt_b n
              nlinarith [ht.2]
          rw [hEq]
          have hinter : ((BSet \ {archPt n 1}) ∩ archPt n '' Ico 0 1).Nonempty := by
            refine ⟨archPt n 0, ⟨archPt_zero n ▸ ha_mem n, ?_⟩, ⟨0, by norm_num, rfl⟩⟩
            intro heq
            have h0 := congrArg (fun u : E => u 0) heq
            simp only [archPt_apply_zero] at h0
            linarith [a_lt_b n]
          exact (isConnected_BSet_diff _).union hinter
            ((isConnected_Ico (by norm_num)).image _ (continuous_archPt n).continuousOn)
        · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht0)
          have ht0_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 ht1
          have hEq : (archPt n '' Icc 0 1) \ {archPt n t₀} =
              (archPt n '' Ico 0 t₀) ∪ (archPt n '' Ioc t₀ 1) := by
            ext p; constructor
            · rintro ⟨⟨t, ht, rfl⟩, hne⟩
              have htne : t ≠ t₀ := fun h => hne (by simp [h])
              rcases lt_or_gt_of_ne htne with hlt | hgt
              · exact Or.inl ⟨t, ⟨ht.1, hlt⟩, rfl⟩
              · exact Or.inr ⟨t, ⟨hgt, ht.2⟩, rfl⟩
            · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
              · refine ⟨⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩, ?_⟩
                intro heq
                have h0 := congrArg (fun u : E => u 0) heq
                simp only [archPt_apply_zero] at h0
                nlinarith [a_lt_b n, ht.2]
              · refine ⟨⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩, ?_⟩
                intro heq
                have h0 := congrArg (fun u : E => u 0) heq
                simp only [archPt_apply_zero] at h0
                nlinarith [a_lt_b n, ht.1]
          rw [hEq, ← union_assoc]
          have hinterL : ((BSet \ {archPt n t₀}) ∩ archPt n '' Ico 0 t₀).Nonempty := by
            refine ⟨archPt n 0, ⟨archPt_zero n ▸ ha_mem n, ?_⟩, ⟨0, ⟨le_rfl, ht0_pos⟩, rfl⟩⟩
            intro heq
            have h0 := congrArg (fun u : E => u 0) heq
            simp only [archPt_apply_zero] at h0
            nlinarith [a_lt_b n, ht0_pos]
          have hL : IsConnected ((BSet \ {archPt n t₀}) ∪ archPt n '' Ico 0 t₀) :=
            (isConnected_BSet_diff _).union hinterL
              ((isConnected_Ico ht0_pos).image _ (continuous_archPt n).continuousOn)
          have hinterR : (((BSet \ {archPt n t₀}) ∪ archPt n '' Ico 0 t₀) ∩
              archPt n '' Ioc t₀ 1).Nonempty := by
            refine ⟨archPt n 1, Or.inl ⟨archPt_one n ▸ hb_mem n, ?_⟩, ⟨1, ⟨ht0_lt1, le_rfl⟩, rfl⟩⟩
            intro heq
            have h0 := congrArg (fun u : E => u 0) heq
            simp only [archPt_apply_zero] at h0
            nlinarith [a_lt_b n, ht0_lt1]
          exact hL.union hinterR
            ((isConnected_Ioc ht0_lt1).image _ (continuous_archPt n).continuousOn)
    · rw [sdiff_singleton_eq_self hxA]
      have hinter : ((BSet \ {x}) ∩ archPt n '' Icc 0 1).Nonempty :=
        ⟨archPt n 0, ⟨archPt_zero n ▸ ha_mem n, fun h => hxA ⟨0, by norm_num, h⟩⟩,
          ⟨0, by norm_num, rfl⟩⟩
      exact (isConnected_BSet_diff x).union hinter
        ((isConnected_Icc (by norm_num)).image _ (continuous_archPt n).continuousOn)
  have hEq : XSet \ {x} = ⋃ n : ℕ, ((BSet \ {x}) ∪ ((archPt n '' Icc 0 1) \ {x})) := by
    ext p; simp only [XSet, Set.mem_sdiff, mem_union, mem_iUnion]
    constructor
    · rintro ⟨hp | ⟨n, hp⟩, hne⟩
      · exact ⟨0, Or.inl ⟨hp, hne⟩⟩
      · exact ⟨n, Or.inr ⟨hp, hne⟩⟩
    · rintro ⟨n, ⟨hp, hne⟩ | ⟨hp, hne⟩⟩
      · exact ⟨Or.inl hp, hne⟩
      · exact ⟨Or.inr ⟨n, hp⟩, hne⟩
  rw [hEq]
  refine ⟨⟨basePt, mem_iUnion.mpr ⟨0, Or.inl hbase⟩⟩, ?_⟩
  exact isPreconnected_iUnion ⟨basePt, mem_iInter.mpr fun _ => Or.inl hbase⟩
    (fun n => (hpiece n).isPreconnected)

/-! ### Section 5: Local connectedness of `XSet` -/

private lemma finset_pos_min {N : ℕ} (f : ℕ → ℝ) (hf : ∀ n < N, 0 < f n) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ n < N, r ≤ f n := by
  induction N with
  | zero => exact ⟨r₀, hr₀, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨r, hr, hrr₀, hle⟩ := ih (fun n hn => hf n (Nat.lt_succ_of_lt hn))
    refine ⟨min r (f N), lt_min hr (hf N (Nat.lt_succ_self N)), (min_le_left _ _).trans hrr₀, ?_⟩
    intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact (min_le_left _ _).trans (hle n hlt)
    · exact min_le_right _ _

private lemma local_conn_at_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ IsPreconnected (XSet ∩ closedBall (pt2 0 0) r) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (min ε (1 / 2)))
  let r : ℝ := 2 / (4 * (k : ℝ) + 7)
  have hr_pos : 0 < r := by unfold r; positivity
  have hr_lt_min : r < min ε (1 / 2) := by
    have hmin_pos : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    have h1 : 1 < (k : ℝ) * min ε (1 / 2) := (div_lt_iff₀ hmin_pos).mp hk
    unfold r
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hr_lt_ε : r < ε := lt_of_lt_of_le hr_lt_min (min_le_left _ _)
  have hr_lt_half : r < 1 / 2 := lt_of_lt_of_le hr_lt_min (min_le_right _ _)
  refine ⟨r, hr_pos, hr_lt_ε, isPreconnected_of_pathIn (x₀ := pt2 0 0) ?_⟩
  intro y hy
  rcases hy with ⟨hyX, hyB⟩
  rw [mem_closedBall, dist_le_iff hr_pos.le] at hyB
  have hy0 : |y 0| ≤ r := by simpa [pt2_apply_zero] using hyB 0
  have hy1 : |y 1| ≤ r := by simpa [pt2_apply_one] using hyB 1
  have hy_ge2 : ∀ m : ℕ, |y (m + 2)| ≤ r := fun m => by
    simpa [pt2_apply_ge_two] using hyB (m + 2)
  rcases hyX with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | hyA
  · -- y = seg0 t
    have ht_le : t ≤ r := by
      simp only [seg0, pt2_apply_zero] at hy0
      exact (le_abs_self t).trans hy0
    exact PathIn.of_curve continuous_seg0 (s₀ := 0) (s₁ := t) fun s hs => by
      have hs0 : 0 ≤ s := by rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [ht.1]
      have hst : s ≤ t := by rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [ht.1]
      refine ⟨mem_XSet_seg0 ⟨hs0, by linarith [ht.2]⟩, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero => simp [seg0, pt2_apply_zero, abs_of_nonneg hs0]; linarith
      | succ j =>
        cases j with
        | zero => simp [seg0, pt2_apply_one, hr_pos.le]
        | succ j => simp [seg0, pt2_apply_ge_two, hr_pos.le]
  · -- y = seg1 t: impossible since r < 1/2
    simp only [seg1, pt2_apply_zero, pt2_apply_one] at hy0 hy1
    have h1t : 1 - t ≤ r := (le_abs_self (1 - t)).trans hy0
    have ht' : t ≤ r := (le_abs_self t).trans hy1
    linarith
  · -- y = seg2 t
    have ht_le : t ≤ r := by
      simp only [seg2, pt2_apply_one] at hy1
      exact (le_abs_self t).trans hy1
    exact PathIn.of_curve continuous_seg2 (s₀ := 0) (s₁ := t) fun s hs => by
      have hs0 : 0 ≤ s := by rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [ht.1]
      have hst : s ≤ t := by rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [ht.1]
      refine ⟨mem_XSet_seg2 ⟨hs0, by linarith [ht.2]⟩, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero => simp [seg2, pt2_apply_zero, hr_pos.le]
      | succ j =>
        cases j with
        | zero => simp [seg2, pt2_apply_one, abs_of_nonneg hs0]; linarith
        | succ j => simp [seg2, pt2_apply_ge_two, hr_pos.le]
  · -- y = archPt n t
    rcases mem_iUnion.mp hyA with ⟨n, t, ht, rfl⟩
    have hy0' : (1 - t) * a n + t * b n ≤ r := by
      simp only [archPt_apply_zero] at hy0
      exact (le_abs_self _).trans hy0
    have ha_le_r : a n ≤ r := by
      have h1 : a n ≤ (1 - t) * a n + t * b n := by nlinarith [a_lt_b n, ht.1]
      exact h1.trans hy0'
    have hnk : k < n := by
      by_contra hle
      push Not at hle
      have h1 : a k ≤ a n := a_antitone hle
      have h2 : r < a k := by
        unfold r a
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    have hb_lt_r : b n < r := by
      have h1 : b n ≤ b (k + 1) := b_antitone hnk
      have h2 : b (k + 1) < r := by
        unfold b r
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        push_cast; linarith
      exact lt_of_le_of_lt h1 h2
    have htent_le : tent t ≤ r := by
      have h := hy_ge2 n
      simp only [archPt_apply_ge_two, ite_true] at h
      exact (le_abs_self _).trans h
    have hseg_to : ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ r →
        PathIn (XSet ∩ closedBall (pt2 0 0) r) (pt2 0 0) (seg0 x₀) := by
      intro x₀ hx0 hxr
      exact PathIn.of_curve continuous_seg0 (s₀ := 0) (s₁ := x₀) fun s hs => by
        have hs0 : 0 ≤ s := by rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        have hsx : s ≤ x₀ := by rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
        refine ⟨mem_XSet_seg0 ⟨hs0, by linarith⟩, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
        cases j with
        | zero => simp [seg0, pt2_apply_zero, abs_of_nonneg hs0]; linarith
        | succ j =>
          cases j with
          | zero => simp [seg0, pt2_apply_one, hr_pos.le]
          | succ j => simp [seg0, pt2_apply_ge_two, hr_pos.le]
    rcases le_total t (1 / 2) with ht_half | ht_half
    · have hp1 := hseg_to (a n) (le_of_lt (a_pos n)) ha_le_r
      rw [← archPt_zero n] at hp1
      refine hp1.trans (PathIn.of_curve (continuous_archPt n) (s₀ := 0) (s₁ := t) fun s hs => ?_)
      have hs0 : 0 ≤ s := by rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [ht.1]
      have hst : s ≤ t := by rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [ht.1]
      have hs_half : s ≤ 1 / 2 := hst.trans ht_half
      refine ⟨mem_XSet_arch n ⟨hs0, by linarith [ht.2]⟩, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero =>
        simp only [archPt_apply_zero, pt2_apply_zero, sub_zero]
        have hpos : 0 ≤ (1 - s) * a n + s * b n := by nlinarith [a_pos n, b_pos n, ht.2]
        rw [abs_of_nonneg hpos]
        have : (1 - s) * a n + s * b n ≤ b n := by nlinarith [a_lt_b n, hs0, ht.2]
        linarith
      | succ j =>
        cases j with
        | zero => simp [archPt_apply_one, pt2_apply_one, hr_pos.le]
        | succ j =>
          simp only [archPt_apply_ge_two, pt2_apply_ge_two, sub_zero]
          split_ifs
          · rw [tent_eq_left hs_half, abs_of_nonneg (by linarith)]
            rw [tent_eq_left ht_half] at htent_le; linarith
          · simp [hr_pos.le]
    · have hp1 := hseg_to (b n) (le_of_lt (b_pos n)) (le_of_lt hb_lt_r)
      rw [← archPt_one n] at hp1
      refine hp1.trans (PathIn.of_curve (continuous_archPt n) (s₀ := 1) (s₁ := t) fun s hs => ?_)
      have hts : t ≤ s := by rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [ht.2]
      have hs1 : s ≤ 1 := by rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [ht.2]
      have hs_half : 1 / 2 ≤ s := ht_half.trans hts
      refine ⟨mem_XSet_arch n ⟨by linarith [ht.1], hs1⟩, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero =>
        simp only [archPt_apply_zero, pt2_apply_zero, sub_zero]
        have hpos : 0 ≤ (1 - s) * a n + s * b n := by nlinarith [a_pos n, b_pos n, ht.1]
        rw [abs_of_nonneg hpos]
        have : (1 - s) * a n + s * b n ≤ b n := by nlinarith [a_lt_b n, hs1, ht.1]
        linarith
      | succ j =>
        cases j with
        | zero => simp [archPt_apply_one, pt2_apply_one, hr_pos.le]
        | succ j =>
          simp only [archPt_apply_ge_two, pt2_apply_ge_two, sub_zero]
          split_ifs
          · rw [tent_eq_right hs_half, abs_of_nonneg (by linarith)]
            rw [tent_eq_right ht_half] at htent_le; linarith
          · simp [hr_pos.le]

private lemma local_conn_at_arch_interior (m : ℕ) {t₀ : ℝ} (ht0 : 0 < t₀) (ht1 : t₀ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ IsPreconnected (XSet ∩ closedBall (archPt m t₀) r) := by
  have htent_pos : 0 < tent t₀ := tent_pos ht0 ht1
  have hgap_pos : 0 < b m - a m := sub_pos.mpr (a_lt_b m)
  have hr_exists : ∃ r : ℝ, 0 < r ∧ r < ε ∧ r ≤ tent t₀ / 2 ∧
      (t₀ ≠ 1 / 2 → r < |t₀ - 1 / 2| * (b m - a m)) := by
    by_cases hhalf : t₀ = 1 / 2
    · exact ⟨min (ε / 2) (tent t₀ / 2), lt_min (by linarith) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _,
        fun h => absurd hhalf h⟩
    · have habs_pos : 0 < |t₀ - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hhalf)
      let r := min (min (ε / 2) (tent t₀ / 2)) (|t₀ - 1 / 2| * (b m - a m) / 2)
      refine ⟨r, lt_min (lt_min (by linarith) (by linarith)) (by positivity),
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith),
        (min_le_left _ _).trans (min_le_right _ _), fun _ => ?_⟩
      exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
  obtain ⟨r, hr_pos, hr_lt_ε, hr_le_tent, hr_lt_gap⟩ := hr_exists
  refine ⟨r, hr_pos, hr_lt_ε, isPreconnected_of_pathIn (x₀ := archPt m t₀) ?_⟩
  intro y hy
  rcases hy with ⟨hyX, hyB⟩
  rw [mem_closedBall, dist_le_iff hr_pos.le] at hyB
  have hym : |y (m + 2) - tent t₀| ≤ r := by
    simpa [archPt_apply_ge_two] using hyB (m + 2)
  have hym_pos : 0 < y (m + 2) := by
    have := (abs_le.mp hym).1
    linarith
  have hy_arch : ∃ t ∈ Icc (0 : ℝ) 1, y = archPt m t := by
    rcases hyX with hyBSet | hyA
    · have h0 := BSet_apply_ge_two hyBSet m; linarith
    · rcases mem_iUnion.mp hyA with ⟨n, t, ht, rfl⟩
      by_cases hnm : n = m
      · subst hnm; exact ⟨t, ht, rfl⟩
      · simp only [archPt_apply_ge_two, Ne.symm hnm, ite_false] at hym_pos
        linarith
  obtain ⟨t, ht, rfl⟩ := hy_arch
  have h0_le : |((1 - t) * a m + t * b m) - ((1 - t₀) * a m + t₀ * b m)| ≤ r := by
    simpa [archPt_apply_zero] using hyB 0
  have h0_eq : ∀ u : ℝ, ((1 - u) * a m + u * b m) - ((1 - t₀) * a m + t₀ * b m) =
      (u - t₀) * (b m - a m) := fun u => by ring
  rw [h0_eq t, abs_mul, abs_of_pos hgap_pos] at h0_le
  have ht_le : |tent t - tent t₀| ≤ r := by
    simpa [archPt_apply_ge_two] using hyB (m + 2)
  refine PathIn.of_curve (continuous_archPt m) (s₀ := t₀) (s₁ := t) fun s hs => ?_
  have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
  have hs_dist : |s - t₀| ≤ |t - t₀| := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  refine ⟨mem_XSet_arch m hs_Icc, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
  cases j with
  | zero =>
    simp only [archPt_apply_zero, h0_eq s, abs_mul, abs_of_pos hgap_pos]
    exact (mul_le_mul_of_nonneg_right hs_dist hgap_pos.le).trans h0_le
  | succ j =>
    cases j with
    | zero => simp [archPt_apply_one, hr_pos.le]
    | succ j =>
      simp only [archPt_apply_ge_two]
      by_cases hjm : j = m
      · subst hjm; simp only [ite_true]
        rcases lt_trichotomy t₀ (1 / 2) with hlt | heq | hgt
        · have hr_g := hr_lt_gap (ne_of_lt hlt)
          rw [abs_of_neg (by linarith)] at hr_g
          have ht_half : t < 1 / 2 := by
            have h1 : |t - t₀| < 1 / 2 - t₀ := by nlinarith
            linarith [(abs_lt.mp h1).2]
          have hs_half : s ≤ 1 / 2 := by
            rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
          rw [tent_eq_left hs_half, tent_eq_left (le_of_lt hlt)]
          rw [tent_eq_left (le_of_lt ht_half), tent_eq_left (le_of_lt hlt)] at ht_le
          have h1 : |2 * s - 2 * t₀| = 2 * |s - t₀| := by
            rw [show 2 * s - 2 * t₀ = 2 * (s - t₀) by ring, abs_mul, abs_of_pos (by norm_num)]
          have h2 : |2 * t - 2 * t₀| = 2 * |t - t₀| := by
            rw [show 2 * t - 2 * t₀ = 2 * (t - t₀) by ring, abs_mul, abs_of_pos (by norm_num)]
          rw [h1]; rw [h2] at ht_le; linarith
        · subst heq
          rw [tent_half] at ht_le ⊢
          have hst : tent t ≤ tent s := by
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [tent_eq_right h1, tent_eq_right (by linarith)]; linarith
            · rw [tent_eq_left h2, tent_eq_left (by linarith)]; linarith
          have hs1 : tent s ≤ 1 := by unfold tent; linarith [abs_nonneg (2 * s - 1)]
          have ht1' : tent t ≤ 1 := by unfold tent; linarith [abs_nonneg (2 * t - 1)]
          rw [abs_of_nonpos (by linarith)] at ht_le ⊢
          linarith
        · have hr_g := hr_lt_gap (ne_of_gt hgt)
          rw [abs_of_pos (by linarith)] at hr_g
          have ht_half : 1 / 2 < t := by
            have h1 : |t - t₀| < t₀ - 1 / 2 := by nlinarith
            linarith [(abs_lt.mp h1).1]
          have hs_half : 1 / 2 ≤ s := by
            rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          rw [tent_eq_right hs_half, tent_eq_right (le_of_lt hgt)]
          rw [tent_eq_right (le_of_lt ht_half), tent_eq_right (le_of_lt hgt)] at ht_le
          have h1 : |2 * (1 - s) - 2 * (1 - t₀)| = 2 * |s - t₀| := by
            rw [show 2 * (1 - s) - 2 * (1 - t₀) = (-2) * (s - t₀) by ring, abs_mul]
            norm_num
          have h2 : |2 * (1 - t) - 2 * (1 - t₀)| = 2 * |t - t₀| := by
            rw [show 2 * (1 - t) - 2 * (1 - t₀) = (-2) * (t - t₀) by ring, abs_mul]
            norm_num
          rw [h1]; rw [h2] at ht_le; linarith
      · simp [hjm, hr_pos.le]

private lemma local_conn_at_seg0_interior {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ IsPreconnected (XSet ∩ closedBall (seg0 x₀) r) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / x₀)
  let r₀ : ℝ := min (min (ε / 2) (x₀ / 4)) ((1 - x₀) / 4)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  let gap (n : ℕ) : ℝ :=
    min (if x₀ = a n then 1 else |x₀ - a n| / 2) (if x₀ = b n then 1 else |x₀ - b n| / 2)
  have hgap_pos : ∀ n < N, 0 < gap n := by
    intro n _
    refine lt_min ?_ ?_
    · split_ifs with h
      · norm_num
      · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
    · split_ifs with h
      · norm_num
      · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  obtain ⟨r, hr_pos, hrr₀, hr_gap⟩ := finset_pos_min gap hgap_pos hr₀_pos
  have hr_lt_ε : r < ε := lt_of_le_of_lt (hrr₀.trans ((min_le_left _ _).trans (min_le_left _ _))) (by linarith)
  have hr_x0 : r ≤ x₀ / 4 := hrr₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_1x0 : r ≤ (1 - x₀) / 4 := hrr₀.trans (min_le_right _ _)
  refine ⟨r, hr_pos, hr_lt_ε, isPreconnected_of_pathIn (x₀ := seg0 x₀) ?_⟩
  intro y hy
  rcases hy with ⟨hyX, hyB⟩
  rw [mem_closedBall, dist_le_iff hr_pos.le] at hyB
  have hy0 : |y 0 - x₀| ≤ r := by simpa [seg0, pt2_apply_zero] using hyB 0
  have hy1 : |y 1| ≤ r := by simpa [seg0, pt2_apply_one] using hyB 1
  rcases hyX with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | hyA
  · -- y = seg0 t
    simp only [seg0, pt2_apply_zero] at hy0
    exact PathIn.of_curve continuous_seg0 (s₀ := x₀) (s₁ := t) fun s hs => by
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
      have hs_le : |s - x₀| ≤ r := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith)]; linarith [(abs_le.mp hy0).2]
        · rw [abs_of_nonpos (by linarith)]; linarith [(abs_le.mp hy0).1]
      refine ⟨mem_XSet_seg0 hs_Icc, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero => simpa [seg0, pt2_apply_zero] using hs_le
      | succ j =>
        cases j with
        | zero => simp [seg0, pt2_apply_one, hr_pos.le]
        | succ j => simp [seg0, pt2_apply_ge_two, hr_pos.le]
  · -- y = seg1 t: impossible
    simp only [seg1, pt2_apply_zero, pt2_apply_one] at hy0 hy1
    linarith [(abs_le.mp hy0).2, (abs_le.mp hy1).2]
  · -- y = seg2 t: impossible
    simp only [seg2, pt2_apply_zero] at hy0
    rw [zero_sub, abs_neg, abs_of_pos hx0] at hy0
    linarith
  · -- y = archPt n t
    rcases mem_iUnion.mp hyA with ⟨n, t, ht, rfl⟩
    have hnN : n < N := by
      by_contra hge
      push Not at hge
      have hbn : b n < x₀ / 2 := by
        have h1 : 1 < (N : ℝ) * x₀ := (div_lt_iff₀ hx0).mp hN
        have h2 : (N : ℝ) ≤ n := Nat.cast_le.mpr hge
        unfold b
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      simp only [archPt_apply_zero] at hy0
      have hle_b : (1 - t) * a n + t * b n ≤ b n := by nlinarith [a_lt_b n, ht.1, ht.2]
      linarith [(abs_le.mp hy0).1]
    have htent_le : tent t ≤ r := by
      have h := hyB (n + 2)
      simp only [archPt_apply_ge_two, ite_true, seg0, pt2_apply_ge_two, sub_zero] at h
      exact (le_abs_self _).trans h
    simp only [archPt_apply_zero] at hy0
    have hgap_n := hr_gap n hnN
    rcases le_total t (1 / 2) with ht_half | ht_half
    · have h2t : 2 * t ≤ r := by rwa [tent_eq_left ht_half] at htent_le
      have hdist_a : |x₀ - a n| ≤ 3 / 2 * r := by
        have h1 : ((1 - t) * a n + t * b n) - a n = t * (b n - a n) := by ring
        have h2 : |((1 - t) * a n + t * b n) - a n| ≤ t := by
          rw [h1, abs_mul, abs_of_nonneg ht.1, abs_of_pos (sub_pos.mpr (a_lt_b n))]
          nlinarith [b_sub_a_le_one n, ht.1]
        have h3 := abs_sub_le x₀ ((1 - t) * a n + t * b n) (a n)
        rw [abs_sub_comm x₀ ((1 - t) * a n + t * b n)] at h3
        linarith
      have hxa : x₀ = a n := by
        by_contra hne
        have hle := hgap_n.trans (min_le_left _ _)
        simp only [if_neg hne] at hle
        linarith
      subst hxa
      have hpath : PathIn (XSet ∩ closedBall (seg0 (a n)) r) (archPt n 0) (archPt n t) := by
        refine PathIn.of_curve (continuous_archPt n) (s₀ := 0) (s₁ := t) fun s hs => ?_
        have hs0 : 0 ≤ s := by rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [ht.1]
        have hst : s ≤ t := by rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [ht.1]
        have hs_half : s ≤ 1 / 2 := hst.trans ht_half
        refine ⟨mem_XSet_arch n ⟨hs0, by linarith [ht.2]⟩, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
        cases j with
        | zero =>
          simp only [archPt_apply_zero, seg0, pt2_apply_zero]
          have h1 : ((1 - s) * a n + s * b n) - a n = s * (b n - a n) := by ring
          rw [h1, abs_mul, abs_of_nonneg hs0, abs_of_pos (sub_pos.mpr (a_lt_b n))]
          nlinarith [b_sub_a_le_one n]
        | succ j =>
          cases j with
          | zero => simp [archPt_apply_one, seg0, pt2_apply_one, hr_pos.le]
          | succ j =>
            simp only [archPt_apply_ge_two, seg0, pt2_apply_ge_two, sub_zero]
            split_ifs
            · rw [tent_eq_left hs_half, abs_of_nonneg (by linarith)]; linarith
            · simp [hr_pos.le]
      rwa [archPt_zero] at hpath
    · have h2t : 2 * (1 - t) ≤ r := by rwa [tent_eq_right ht_half] at htent_le
      have hdist_b : |x₀ - b n| ≤ 3 / 2 * r := by
        have h1 : ((1 - t) * a n + t * b n) - b n = -(1 - t) * (b n - a n) := by ring
        have h2 : |((1 - t) * a n + t * b n) - b n| ≤ 1 - t := by
          rw [h1, abs_mul, abs_neg, abs_of_nonneg (by linarith [ht.2]),
            abs_of_pos (sub_pos.mpr (a_lt_b n))]
          nlinarith [b_sub_a_le_one n, ht.2]
        have h3 := abs_sub_le x₀ ((1 - t) * a n + t * b n) (b n)
        rw [abs_sub_comm x₀ ((1 - t) * a n + t * b n)] at h3
        linarith
      have hxb : x₀ = b n := by
        by_contra hne
        have hle := hgap_n.trans (min_le_right _ _)
        simp only [if_neg hne] at hle
        linarith
      subst hxb
      have hpath : PathIn (XSet ∩ closedBall (seg0 (b n)) r) (archPt n 1) (archPt n t) := by
        refine PathIn.of_curve (continuous_archPt n) (s₀ := 1) (s₁ := t) fun s hs => ?_
        have hts : t ≤ s := by rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [ht.2]
        have hs1 : s ≤ 1 := by rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [ht.2]
        have hs_half : 1 / 2 ≤ s := ht_half.trans hts
        refine ⟨mem_XSet_arch n ⟨by linarith [ht.1], hs1⟩, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
        cases j with
        | zero =>
          simp only [archPt_apply_zero, seg0, pt2_apply_zero]
          have h1 : ((1 - s) * a n + s * b n) - b n = -(1 - s) * (b n - a n) := by ring
          rw [h1, abs_mul, abs_neg, abs_of_nonneg (by linarith),
            abs_of_pos (sub_pos.mpr (a_lt_b n))]
          nlinarith [b_sub_a_le_one n]
        | succ j =>
          cases j with
          | zero => simp [archPt_apply_one, seg0, pt2_apply_one, hr_pos.le]
          | succ j =>
            simp only [archPt_apply_ge_two, seg0, pt2_apply_ge_two, sub_zero]
            split_ifs
            · rw [tent_eq_right hs_half, abs_of_nonneg (by linarith)]; linarith
            · simp [hr_pos.le]
      rwa [archPt_one] at hpath

private lemma local_conn_at_seg1_interior {t₀ : ℝ} (ht0 : 0 < t₀) (ht1 : t₀ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ IsPreconnected (XSet ∩ closedBall (seg1 t₀) r) := by
  let r : ℝ := min (min (ε / 2) (t₀ / 2)) ((1 - t₀) / 2)
  have hr_pos : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hr_lt_ε : r < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hr_t0 : r ≤ t₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_1t0 : r ≤ (1 - t₀) / 2 := min_le_right _ _
  refine ⟨r, hr_pos, hr_lt_ε, isPreconnected_of_pathIn (x₀ := seg1 t₀) ?_⟩
  intro y hy
  rcases hy with ⟨hyX, hyB⟩
  rw [mem_closedBall, dist_le_iff hr_pos.le] at hyB
  have hy0 : |y 0 - (1 - t₀)| ≤ r := by simpa [seg1, pt2_apply_zero] using hyB 0
  have hy1 : |y 1 - t₀| ≤ r := by simpa [seg1, pt2_apply_one] using hyB 1
  rcases hyX with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | hyA
  · simp only [seg0, pt2_apply_one, zero_sub, abs_neg, abs_of_pos ht0] at hy1; linarith
  · simp only [seg1, pt2_apply_one] at hy1
    exact PathIn.of_curve continuous_seg1 (s₀ := t₀) (s₁ := t) fun s hs => by
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
      have hs_le : |s - t₀| ≤ r := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith)]; linarith [(abs_le.mp hy1).2]
        · rw [abs_of_nonpos (by linarith)]; linarith [(abs_le.mp hy1).1]
      refine ⟨mem_XSet_seg1 hs_Icc, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero =>
        simp only [seg1, pt2_apply_zero, show (1 - s) - (1 - t₀) = -(s - t₀) by ring, abs_neg]
        exact hs_le
      | succ j =>
        cases j with
        | zero => simpa [seg1, pt2_apply_one] using hs_le
        | succ j => simp [seg1, pt2_apply_ge_two, hr_pos.le]
  · simp only [seg2, pt2_apply_zero, zero_sub, abs_neg, abs_of_pos (sub_pos.mpr ht1)] at hy0
    linarith
  · rcases mem_iUnion.mp hyA with ⟨n, t, _, rfl⟩
    simp only [archPt_apply_one, zero_sub, abs_neg, abs_of_pos ht0] at hy1
    linarith

private lemma local_conn_at_seg2_interior {t₀ : ℝ} (ht0 : 0 < t₀) (ht1 : t₀ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ IsPreconnected (XSet ∩ closedBall (seg2 t₀) r) := by
  let r : ℝ := min (min (ε / 2) (t₀ / 2)) ((1 - t₀) / 3)
  have hr_pos : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hr_lt_ε : r < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hr_t0 : r ≤ t₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_1t0 : r ≤ (1 - t₀) / 3 := min_le_right _ _
  refine ⟨r, hr_pos, hr_lt_ε, isPreconnected_of_pathIn (x₀ := seg2 t₀) ?_⟩
  intro y hy
  rcases hy with ⟨hyX, hyB⟩
  rw [mem_closedBall, dist_le_iff hr_pos.le] at hyB
  have hy0 : |y 0| ≤ r := by simpa [seg2, pt2_apply_zero] using hyB 0
  have hy1 : |y 1 - t₀| ≤ r := by simpa [seg2, pt2_apply_one] using hyB 1
  rcases hyX with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | hyA
  · simp only [seg0, pt2_apply_one, zero_sub, abs_neg, abs_of_pos ht0] at hy1; linarith
  · simp only [seg1, pt2_apply_zero, pt2_apply_one] at hy0 hy1
    linarith [(abs_le.mp hy0).2, (abs_le.mp hy1).2]
  · simp only [seg2, pt2_apply_one] at hy1
    exact PathIn.of_curve continuous_seg2 (s₀ := t₀) (s₁ := t) fun s hs => by
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
      have hs_le : |s - t₀| ≤ r := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith)]; linarith [(abs_le.mp hy1).2]
        · rw [abs_of_nonpos (by linarith)]; linarith [(abs_le.mp hy1).1]
      refine ⟨mem_XSet_seg2 hs_Icc, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero => simp [seg2, pt2_apply_zero, hr_pos.le]
      | succ j =>
        cases j with
        | zero => simpa [seg2, pt2_apply_one] using hs_le
        | succ j => simp [seg2, pt2_apply_ge_two, hr_pos.le]
  · rcases mem_iUnion.mp hyA with ⟨n, t, _, rfl⟩
    simp only [archPt_apply_one, zero_sub, abs_neg, abs_of_pos ht0] at hy1
    linarith

private lemma local_conn_at_v1 {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ IsPreconnected (XSet ∩ closedBall (pt2 1 0) r) := by
  let r : ℝ := min (ε / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_quarter : r ≤ 1 / 4 := min_le_right _ _
  refine ⟨r, hr_pos, hr_lt_ε, isPreconnected_of_pathIn (x₀ := pt2 1 0) ?_⟩
  intro y hy
  rcases hy with ⟨hyX, hyB⟩
  rw [mem_closedBall, dist_le_iff hr_pos.le] at hyB
  have hy0 : |y 0 - 1| ≤ r := by simpa [pt2_apply_zero] using hyB 0
  have hy1 : |y 1| ≤ r := by simpa [pt2_apply_one] using hyB 1
  rcases hyX with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | hyA
  · simp only [seg0, pt2_apply_zero] at hy0
    have h1t : 1 - t ≤ r := by linarith [(abs_le.mp hy0).1]
    change PathIn _ (seg0 1) (seg0 t)
    exact PathIn.of_curve continuous_seg0 (s₀ := 1) (s₁ := t) fun s hs => by
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
      have hs_le : 1 - s ≤ r := by rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      refine ⟨mem_XSet_seg0 hs_Icc, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero => simp [seg0, pt2_apply_zero, abs_of_nonpos (show s - 1 ≤ 0 by linarith [hs_Icc.2])]; linarith
      | succ j =>
        cases j with
        | zero => simp [seg0, pt2_apply_one, hr_pos.le]
        | succ j => simp [seg0, pt2_apply_ge_two, hr_pos.le]
  · simp only [seg1, pt2_apply_one] at hy1
    have ht_le : t ≤ r := (le_abs_self t).trans hy1
    have hv1 : pt2 1 0 = seg1 0 := by simp [seg1]
    rw [hv1]
    exact PathIn.of_curve continuous_seg1 (s₀ := 0) (s₁ := t) fun s hs => by
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
      have hs_le : s ≤ r := by rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      refine ⟨mem_XSet_seg1 hs_Icc, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero => simp [seg1, pt2_apply_zero, abs_of_nonneg hs_Icc.1]; linarith
      | succ j =>
        cases j with
        | zero => simp [seg1, pt2_apply_one, abs_of_nonneg hs_Icc.1]; linarith
        | succ j => simp [seg1, pt2_apply_ge_two, hr_pos.le]
  · simp only [seg2, pt2_apply_zero] at hy0; norm_num at hy0; linarith
  · rcases mem_iUnion.mp hyA with ⟨n, t, ht, rfl⟩
    simp only [archPt_apply_zero] at hy0
    have hle : (1 - t) * a n + t * b n ≤ 1 / 2 := by nlinarith [a_lt_b n, b_le_half n, ht.1, ht.2]
    linarith [(abs_le.mp hy0).1]

private lemma local_conn_at_v2 {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ IsPreconnected (XSet ∩ closedBall (pt2 0 1) r) := by
  let r : ℝ := min (ε / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_quarter : r ≤ 1 / 4 := min_le_right _ _
  refine ⟨r, hr_pos, hr_lt_ε, isPreconnected_of_pathIn (x₀ := pt2 0 1) ?_⟩
  intro y hy
  rcases hy with ⟨hyX, hyB⟩
  rw [mem_closedBall, dist_le_iff hr_pos.le] at hyB
  have hy0 : |y 0| ≤ r := by simpa [pt2_apply_zero] using hyB 0
  have hy1 : |y 1 - 1| ≤ r := by simpa [pt2_apply_one] using hyB 1
  rcases hyX with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | hyA
  · simp only [seg0, pt2_apply_one] at hy1; norm_num at hy1; linarith
  · simp only [seg1, pt2_apply_one] at hy1
    have h1t : 1 - t ≤ r := by linarith [(abs_le.mp hy1).1]
    have hv2 : pt2 0 1 = seg1 1 := by simp [seg1]
    rw [hv2]
    exact PathIn.of_curve continuous_seg1 (s₀ := 1) (s₁ := t) fun s hs => by
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
      have hs_le : 1 - s ≤ r := by rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      refine ⟨mem_XSet_seg1 hs_Icc, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero => simp [seg1, pt2_apply_zero, abs_of_nonneg (show 0 ≤ 1 - s by linarith [hs_Icc.2])]; linarith
      | succ j =>
        cases j with
        | zero => simp [seg1, pt2_apply_one, abs_of_nonpos (show s - 1 ≤ 0 by linarith [hs_Icc.2])]; linarith
        | succ j => simp [seg1, pt2_apply_ge_two, hr_pos.le]
  · simp only [seg2, pt2_apply_one] at hy1
    have h1t : 1 - t ≤ r := by linarith [(abs_le.mp hy1).1]
    change PathIn _ (seg2 1) (seg2 t)
    exact PathIn.of_curve continuous_seg2 (s₀ := 1) (s₁ := t) fun s hs => by
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
      have hs_le : 1 - s ≤ r := by rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      refine ⟨mem_XSet_seg2 hs_Icc, (dist_le_iff hr_pos.le).mpr fun j => ?_⟩
      cases j with
      | zero => simp [seg2, pt2_apply_zero, hr_pos.le]
      | succ j =>
        cases j with
        | zero => simp [seg2, pt2_apply_one, abs_of_nonpos (show s - 1 ≤ 0 by linarith [hs_Icc.2])]; linarith
        | succ j => simp [seg2, pt2_apply_ge_two, hr_pos.le]
  · rcases mem_iUnion.mp hyA with ⟨n, t, _, rfl⟩
    simp only [archPt_apply_one] at hy1; norm_num at hy1; linarith

private lemma local_conn_all {x : E} (hx : x ∈ XSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ IsPreconnected (XSet ∩ closedBall x r) := by
  rcases hx with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | hxA
  · by_cases ht0 : t = 0
    · subst ht0; exact local_conn_at_zero hε
    · by_cases ht1 : t = 1
      · subst ht1; exact local_conn_at_v1 hε
      · exact local_conn_at_seg0_interior (lt_of_le_of_ne ht.1 (Ne.symm ht0))
          (lt_of_le_of_ne ht.2 ht1) hε
  · by_cases ht0 : t = 0
    · subst ht0; simpa [seg1] using local_conn_at_v1 hε
    · by_cases ht1 : t = 1
      · subst ht1; simpa [seg1] using local_conn_at_v2 hε
      · exact local_conn_at_seg1_interior (lt_of_le_of_ne ht.1 (Ne.symm ht0))
          (lt_of_le_of_ne ht.2 ht1) hε
  · by_cases ht0 : t = 0
    · subst ht0; simpa [seg2] using local_conn_at_zero hε
    · by_cases ht1 : t = 1
      · subst ht1; simpa [seg2] using local_conn_at_v2 hε
      · exact local_conn_at_seg2_interior (lt_of_le_of_ne ht.1 (Ne.symm ht0))
          (lt_of_le_of_ne ht.2 ht1) hε
  · rcases mem_iUnion.mp hxA with ⟨m, t, ht, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0; rw [archPt_zero]
      exact local_conn_at_seg0_interior (a_pos m) (by linarith [a_lt_b m, b_le_half m]) hε
    · by_cases ht1 : t = 1
      · subst ht1; rw [archPt_one]
        exact local_conn_at_seg0_interior (b_pos m) (by linarith [b_le_half m]) hε
      · exact local_conn_at_arch_interior m (lt_of_le_of_ne ht.1 (Ne.symm ht0))
          (lt_of_le_of_ne ht.2 ht1) hε

/-! ### Section 6: The counterexample subspace `X` and main contradiction -/

private abbrev X := {p : E // p ∈ XSet}

private instance : Infinite X := by
  refine Infinite.of_injective (fun n : ℕ =>
    (⟨seg0 (a n), mem_XSet_seg0 ⟨le_of_lt (a_pos n), by linarith [a_lt_b n, b_le_half n]⟩⟩ : X)) ?_
  intro m n heq
  have h0 := congrArg (fun p : X => p.1 0) heq
  simp only [seg0, pt2_apply_zero, a] at h0
  have h1 : 2 * (m : ℝ) + 3 = 2 * (n : ℝ) + 3 :=
    inv_inj.mp (by simpa [one_div] using h0)
  exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))

private instance : ConnectedSpace X := by
  rw [connectedSpace_iff_univ]
  refine ⟨⟨⟨pt2 0 0, mem_XSet_seg0 (by norm_num)⟩, mem_univ _⟩, ?_⟩
  rw [Topology.IsInducing.subtypeVal.isPreconnected_image.symm]
  simpa using isConnected_XSet.isPreconnected

private instance : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  obtain ⟨r, hr_pos, hr_lt, hpre⟩ := local_conn_all x.2 hε
  refine ⟨Metric.closedBall x r, Metric.closedBall_mem_nhds x hr_pos, ?_,
    (Metric.closedBall_subset_ball hr_lt).trans hball⟩
  rw [Topology.IsInducing.subtypeVal.isPreconnected_image.symm]
  have hEq : (Subtype.val '' Metric.closedBall x r : Set E) = XSet ∩ Metric.closedBall x.1 r := by
    ext p; constructor
    · rintro ⟨⟨q, hq⟩, hdist, rfl⟩
      exact ⟨hq, hdist⟩
    · rintro ⟨hp, hdist⟩
      exact ⟨⟨p, hp⟩, hdist, rfl⟩
  rwa [hEq]

private lemma X_no_cut_point (x : X) : IsConnected ({x}ᶜ : Set X) := by
  have hconn := isConnected_XSet_diff x.1
  obtain ⟨q, hqX, hqne⟩ := hconn.nonempty
  refine ⟨⟨⟨q, hqX⟩, fun h => hqne (mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp h)))⟩, ?_⟩
  rw [Topology.IsInducing.subtypeVal.isPreconnected_image.symm]
  have hEq : (Subtype.val '' ({x}ᶜ : Set X) : Set E) = XSet \ {x.1} := by
    ext p; constructor
    · rintro ⟨⟨q, hq⟩, hne, rfl⟩
      exact ⟨hq, fun h => hne (Subtype.ext h)⟩
    · rintro ⟨hp, hne⟩
      exact ⟨⟨p, hp⟩, fun h => hne (congrArg Subtype.val h), rfl⟩
  rw [hEq]
  exact hconn.isPreconnected

private lemma X_no_good_basis :
    ¬ ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
        ∀ U ∈ B, IsPreconnected U ∧ IsPreconnected Uᶜ := by
  rintro ⟨B, hB, hconn⟩
  let p₀ : X := ⟨pt2 0 0, mem_XSet_seg0 (by norm_num)⟩
  obtain ⟨U, hUB, hp₀U, hUsub⟩ :=
    hB.exists_subset_of_mem_open (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) isOpen_ball
  have hUopen : IsOpen U := hB.isOpen hUB
  rcases Metric.isOpen_iff.mp hUopen p₀ hp₀U with ⟨δ, hδ, hδsub⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hbN_lt : b N < δ := by
    have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    unfold b
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have haN_lt : a N < δ := (a_lt_b N).trans hbN_lt
  let xA : X := ⟨archPt N 0, mem_XSet_arch N (by norm_num)⟩
  let xB : X := ⟨archPt N 1, mem_XSet_arch N (by norm_num)⟩
  have hxA_U : xA ∈ U := by
    apply hδsub
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt ((dist_le_iff (le_of_lt (a_pos N))).mpr ?_) haN_lt
    intro k
    cases k with
    | zero => simp [xA, p₀, archPt_zero, seg0, pt2_apply_zero, abs_of_pos (a_pos N)]
    | succ k =>
      cases k with
      | zero => simp [xA, p₀, archPt_apply_one, pt2_apply_one, le_of_lt (a_pos N)]
      | succ k => simp [xA, p₀, archPt_zero, seg0, pt2_apply_ge_two, le_of_lt (a_pos N)]
  have hxB_U : xB ∈ U := by
    apply hδsub
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt ((dist_le_iff (le_of_lt (b_pos N))).mpr ?_) hbN_lt
    intro k
    cases k with
    | zero => simp [xB, p₀, archPt_one, seg0, pt2_apply_zero, abs_of_pos (b_pos N)]
    | succ k =>
      cases k with
      | zero => simp [xB, p₀, archPt_apply_one, pt2_apply_one, le_of_lt (b_pos N)]
      | succ k => simp [xB, p₀, archPt_one, seg0, pt2_apply_ge_two, le_of_lt (b_pos N)]
  let archSub : Set X := {y : X | y.1 ∈ archPt N '' Icc 0 1}
  have harch_compact : IsCompact archSub := by
    have h1 : IsCompact (archPt N '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.image (continuous_archPt N)
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hEq : (Subtype.val '' archSub : Set E) = archPt N '' Icc 0 1 := by
      ext p; constructor
      · rintro ⟨⟨q, _⟩, hq, rfl⟩; exact hq
      · rintro hp; exact ⟨⟨p, Or.inr (mem_iUnion.mpr ⟨N, hp⟩)⟩, hp, rfl⟩
    rwa [hEq]
  let O₁ : Set X := {y : X | 0 < y.1 (N + 2)}
  let O₂ : Set X := archSubᶜ
  have hO₁_open : IsOpen O₁ :=
    isOpen_Ioi.preimage ((continuous_eval_coord (N + 2)).comp continuous_subtype_val)
  have hO₂_open : IsOpen O₂ := harch_compact.isClosed.isOpen_compl
  have hcov : Uᶜ ⊆ O₁ ∪ O₂ := by
    intro y hyU
    by_cases hyA : y ∈ archSub
    · left
      rcases hyA with ⟨t, ht, hty⟩
      have ht0 : t ≠ 0 := by
        intro h0; subst h0
        have : y = xA := Subtype.ext hty.symm
        exact hyU (this ▸ hxA_U)
      have ht1 : t ≠ 1 := by
        intro h1; subst h1
        have : y = xB := Subtype.ext hty.symm
        exact hyU (this ▸ hxB_U)
      change 0 < y.1 (N + 2)
      rw [← hty, archPt_apply_ge_two, if_pos rfl]
      exact tent_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 ht1)
    · exact Or.inr hyA
  let mN : X := ⟨archPt N (1 / 2), mem_XSet_arch N (by norm_num)⟩
  let v1 : X := ⟨pt2 1 0, mem_XSet_seg0 (by norm_num)⟩
  have hmN_Uc : mN ∈ Uᶜ := by
    intro hmU
    have hball := hUsub hmU
    rw [Metric.mem_ball] at hball
    have h1 := lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) (mN.1 - p₀.1) (N + 2)
    have h2 : dist mN p₀ < 1 / 2 := hball
    rw [Subtype.dist_eq, dist_eq_norm] at h2
    simp only [mN, p₀, lp.coeFn_sub, Pi.sub_apply, archPt_apply_ge_two, ite_true,
      pt2_apply_ge_two, sub_zero, tent_half, Real.norm_eq_abs, abs_one] at h1
    linarith
  have hv1_Uc : v1 ∈ Uᶜ := by
    intro hvU
    have hball := hUsub hvU
    rw [Metric.mem_ball] at hball
    have h1 := lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) (v1.1 - p₀.1) 0
    have h2 : dist v1 p₀ < 1 / 2 := hball
    rw [Subtype.dist_eq, dist_eq_norm] at h2
    simp only [v1, p₀, lp.coeFn_sub, Pi.sub_apply, pt2_apply_zero, sub_zero,
      Real.norm_eq_abs, abs_one] at h1
    linarith
  have hmN_O₁ : mN ∈ O₁ := by
    change 0 < archPt N (1 / 2) (N + 2)
    rw [archPt_apply_ge_two, if_pos rfl, tent_half]
    norm_num
  have hv1_O₂ : v1 ∈ O₂ := by
    rintro ⟨t, ht, hteq⟩
    have h0 := congrArg (fun u : E => u 0) hteq
    simp only [v1, archPt_apply_zero, pt2_apply_zero] at h0
    have hle : (1 - t) * a N + t * b N ≤ 1 / 2 := by nlinarith [a_lt_b N, b_le_half N, ht.1, ht.2]
    linarith
  have hpre := (hconn U hUB).2
  obtain ⟨z, _, hz1, hz2⟩ := hpre O₁ O₂ hO₁_open hO₂_open hcov ⟨mN, hmN_Uc, hmN_O₁⟩ ⟨v1, hv1_Uc, hv1_O₂⟩
  rcases z.2 with hzB | hzA
  · have h0 := BSet_apply_ge_two hzB N
    change 0 < z.1 (N + 2) at hz1
    linarith
  · rcases mem_iUnion.mp hzA with ⟨k, t, ht, htk⟩
    by_cases hkN : k = N
    · subst hkN
      exact hz2 ⟨t, ht, htk⟩
    · change 0 < z.1 (N + 2) at hz1
      rw [← htk, archPt_apply_ge_two, if_neg (Ne.symm hkN)] at hz1
      linarith

end OMA.P_mo_168954

theorem OMA.solution : type_of% @OMA.S_mo_168954.main := by
  intro hall
  exact OMA.P_mo_168954.X_no_good_basis (hall OMA.P_mo_168954.X OMA.P_mo_168954.X_no_cut_point)
