import OMAStatements.S_mo_238755
import Mathlib

/-!
# Disproof of MO-238755: Smooth 3D harmonic map with positive-measure singular set

Disproves `OMA.S_mo_238755.main` by constructing an explicit smooth 3D Riemannian metric `g`,
a smooth orientation-preserving immersion `f : ℝ³ → ℝ³` with `det(Df) > 0` on `closedBall 0 1`,
and a smooth `g`-harmonic map `w : ℝ³ → ℝ³` agreeing with `f` on `sphere 0 1` whose Jacobian
determinant vanishes identically on the open ball `ball (0, 0, -3/4) (1/8) ⊂ ball 0 1`.

## Attribution and Construction
Adapts the 3D smooth elliptic example of Z. R. Jin and J. L. Kazdan (On the rank of harmonic
maps, Math. Z. 207, 1991, 535-538; discussed by G. Alessandrini and V. Nesi, arXiv:1501.03005),
shifted to the plane `z = -1/2` so that the boundary trace `w|_{S²}` admits an explicit global
smooth orientation-preserving extension `f` on `closedBall 0 1`:
- `φ(z) = expNegInvGlue (z + 1/2)` (flat `0` on `z ≤ -1/2`, strictly increasing on `z > -1/2`)
- `δ = 1 / 1000`, `c = 1 / 100000`, `a(z) = 1 - (δ / 2) * φ''(z) ≥ 1 / 2 > 0`
- Diagonal metric `g(x) = diag(1, a(x₂), a(x₂))`, giving `√(det g) g⁻¹ = diag(a(x₂), 1, 1)`
- Harmonic map `w(x₀, x₁, x₂) = (x₀, x₁, x₀² - x₁² + δ φ(x₂))` with `det(Dw) = δ φ'(x₂)`
- Boundary immersion `f(x₀, x₁, x₂) = (x₀, x₁, x₀² - x₁² + δ φ(x₂) + c (1 - x₀² - x₁² - x₂²))`,
  matching `w` on `sphere 0 1` and having `det(Df) = δ φ'(x₂) - 2 c x₂ > 0` on `closedBall 0 1`.
-/

namespace MO238755Disproof

open MeasureTheory Metric Polynomial OMA.S_mo_238755
open scoped ContDiff BigOperators

section TransitionFunction

private noncomputable def ψ₁ (t : ℝ) : ℝ :=
  t⁻¹ ^ 2 * expNegInvGlue t

private noncomputable def ψ₂ (t : ℝ) : ℝ :=
  (t⁻¹ ^ 4 - 2 * t⁻¹ ^ 3) * expNegInvGlue t

private lemma hasDerivAt_expNegInvGlue (t : ℝ) : HasDerivAt expNegInvGlue (ψ₁ t) t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  simpa [ψ₁] using h

private lemma hasDerivAt_ψ₁ (t : ℝ) : HasDerivAt ψ₁ (ψ₂ t) t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ 2) t
  have hfn : (fun x : ℝ => (X ^ 2 : ℝ[X]).eval x⁻¹ * expNegInvGlue x) = ψ₁ := by
    ext x; simp [ψ₁]
  have hval : ((X ^ 2 * (X ^ 2 - derivative (R := ℝ) (X ^ 2))).eval t⁻¹ * expNegInvGlue t) =
      ψ₂ t := by
    unfold ψ₂
    congr 1
    simp [derivative_pow]
    ring
  rw [hfn, hval] at h
  exact h

private lemma contDiff_ψ₂ : ContDiff ℝ ∞ ψ₂ := by
  have h := expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) (X ^ 4 - C 2 * X ^ 3)
  have hfn : (fun x : ℝ => (X ^ 4 - C 2 * X ^ 3 : ℝ[X]).eval x⁻¹ * expNegInvGlue x) = ψ₂ := by
    ext x; simp [ψ₂]
  rwa [hfn] at h

/-- Global elementary bound `|ψ₂ t| ≤ 310` for all `t : ℝ`. -/
private lemma abs_ψ₂_le (t : ℝ) : |ψ₂ t| ≤ 310 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ψ₂, expNegInvGlue.zero_of_nonpos ht]
  · set u : ℝ := t⁻¹
    have hu : 0 < u := inv_pos.mpr ht
    have hglu : expNegInvGlue t = Real.exp (-u) := by
      simp [expNegInvGlue, not_le.mpr ht, u]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have h4 : u ^ 4 * Real.exp (-u) ≤ 256 := by
      have h1 : u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
      have hpow : (u / 4) ^ 4 ≤ (Real.exp (u / 4)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have he : (Real.exp (u / 4)) ^ 4 = Real.exp u := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [he] at hpow
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
      have : u ^ 4 = 256 * (u / 4) ^ 4 := by ring
      linarith
    have h3 : 2 * u ^ 3 * Real.exp (-u) ≤ 54 := by
      have h1 : u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
      have hpow : (u / 3) ^ 3 ≤ (Real.exp (u / 3)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have he : (Real.exp (u / 3)) ^ 3 = Real.exp u := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [he] at hpow
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
      have : 2 * u ^ 3 = 54 * (u / 3) ^ 3 := by ring
      linarith
    have hrew : ψ₂ t = u ^ 4 * Real.exp (-u) - 2 * u ^ 3 * Real.exp (-u) := by
      unfold ψ₂; rw [hglu]; ring
    rw [hrew]
    have hnn1 : 0 ≤ u ^ 4 * Real.exp (-u) := by positivity
    have hnn2 : 0 ≤ 2 * u ^ 3 * Real.exp (-u) := by positivity
    rw [abs_le]
    constructor <;> linarith

private noncomputable def δ : ℝ := 1 / 1000
private noncomputable def c : ℝ := 1 / 100000

private noncomputable def φ (z : ℝ) : ℝ := expNegInvGlue (z + 1 / 2)
private noncomputable def φ₁ (z : ℝ) : ℝ := ψ₁ (z + 1 / 2)
private noncomputable def φ₂ (z : ℝ) : ℝ := ψ₂ (z + 1 / 2)
private noncomputable def a (z : ℝ) : ℝ := 1 - (δ / 2) * φ₂ z

private lemma hasDerivAt_φ (z : ℝ) : HasDerivAt φ (φ₁ z) z := by
  have h1 : HasDerivAt (fun t : ℝ => t + 1 / 2) 1 z := by
    simpa using (hasDerivAt_id z).add_const (1 / 2 : ℝ)
  have h2 := (hasDerivAt_expNegInvGlue (z + 1 / 2)).comp z h1
  rw [mul_one] at h2
  exact h2

private lemma hasDerivAt_φ₁ (z : ℝ) : HasDerivAt φ₁ (φ₂ z) z := by
  have h1 : HasDerivAt (fun t : ℝ => t + 1 / 2) 1 z := by
    simpa using (hasDerivAt_id z).add_const (1 / 2 : ℝ)
  have h2 := (hasDerivAt_ψ₁ (z + 1 / 2)).comp z h1
  rw [mul_one] at h2
  exact h2

private lemma contDiff_φ : ContDiff ℝ ∞ φ :=
  expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)

private lemma contDiff_φ₂ : ContDiff ℝ ∞ φ₂ :=
  contDiff_ψ₂.comp (contDiff_id.add contDiff_const)

private lemma contDiff_a : ContDiff ℝ ∞ a :=
  contDiff_const.sub (contDiff_const.mul contDiff_φ₂)

private lemma a_ge_half (z : ℝ) : (1 / 2 : ℝ) ≤ a z := by
  have h := (abs_le.mp (abs_ψ₂_le (z + 1 / 2))).2
  unfold a φ₂ δ
  linarith

private lemma a_pos (z : ℝ) : 0 < a z := by
  linarith [a_ge_half z]

/-- Strict positivity of the boundary immersion Jacobian determinant `δ φ₁ z - 2 c z` on `[-1, 1]`. -/
private lemma det_f_pos {z : ℝ} (hz : |z| ≤ 1) : 0 < δ * φ₁ z - 2 * c * z := by
  have hz_le : -1 ≤ z ∧ z ≤ 1 := abs_le.mp hz
  by_cases h1 : z ≤ -(1 / 2 : ℝ)
  · have hφ0 : φ₁ z = 0 := by
      unfold φ₁ ψ₁
      rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]
    rw [hφ0]
    unfold c
    linarith
  · push Not at h1
    by_cases h2 : z ≤ 0
    · have hpos : 0 < φ₁ z := by
        unfold φ₁ ψ₁
        have ht : 0 < z + 1 / 2 := by linarith
        have hglu : 0 < expNegInvGlue (z + 1 / 2) := expNegInvGlue.pos_of_pos ht
        positivity
      unfold δ c
      linarith
    · push Not at h2
      have ht_lo : (1 / 2 : ℝ) < z + 1 / 2 := by linarith
      have ht_hi : z + 1 / 2 ≤ 3 / 2 := by linarith
      have ht_pos : 0 < z + 1 / 2 := by linarith
      have hinv_lo : (2 / 3 : ℝ) ≤ (z + 1 / 2)⁻¹ := by
        have := inv_anti₀ ht_pos ht_hi
        linarith
      have hinv_hi : (z + 1 / 2)⁻¹ ≤ 2 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (le_of_lt ht_lo)
        linarith
      have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hexp2 : Real.exp 2 < 9 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [this]
        nlinarith [Real.exp_pos 1]
      have hexp_lo : (1 / 9 : ℝ) ≤ Real.exp (-(z + 1 / 2)⁻¹) := by
        have hle1 : Real.exp (-2) ≤ Real.exp (-(z + 1 / 2)⁻¹) :=
          Real.exp_le_exp.mpr (by linarith)
        have hle2 : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 2) (le_of_lt hexp2)
        exact le_trans hle2 hle1
      have hφ_lo : (4 / 81 : ℝ) ≤ φ₁ z := by
        unfold φ₁ ψ₁
        rw [expNegInvGlue, if_neg (not_le.mpr ht_pos)]
        have hsq : (4 / 9 : ℝ) ≤ (z + 1 / 2)⁻¹ ^ 2 := by nlinarith
        nlinarith
      unfold δ c
      linarith

end TransitionFunction

section MetricAndMaps

private noncomputable def g (i j : Fin 3) (x : E 3) : ℝ :=
  if i = j then (if i = 0 then 1 else a (x 2)) else 0

private noncomputable def w (x : E 3) : E 3 :=
  WithLp.toLp 2 ![x 0, x 1, (x 0) ^ 2 - (x 1) ^ 2 + δ * φ (x 2)]

private noncomputable def f (x : E 3) : E 3 :=
  WithLp.toLp 2 ![x 0, x 1,
    (x 0) ^ 2 - (x 1) ^ 2 + δ * φ (x 2) + c * (1 - (x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2)]

private lemma proj_contDiff (i : Fin 3) : ContDiff ℝ ∞ (fun x : E 3 => x i) :=
  (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff

private lemma g_contDiff (i j : Fin 3) : ContDiff ℝ ∞ (g i j) := by
  fin_cases i <;> fin_cases j
  all_goals dsimp only [g]; try exact contDiff_const
  all_goals exact contDiff_a.comp (proj_contDiff 2)

private lemma g_symm (i j : Fin 3) (x : E 3) : g i j x = g j i x := by
  fin_cases i <;> fin_cases j <;> simp [g]

private lemma metricMatrix_g_eq (x : E 3) :
    metricMatrix g x = Matrix.diagonal ![1, a (x 2), a (x 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricMatrix, g]

private lemma metricMatrix_g_posDef (x : E 3) : (metricMatrix g x).PosDef := by
  rw [metricMatrix_g_eq x, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · norm_num
  · exact a_pos (x 2)
  · exact a_pos (x 2)

private lemma metricMatrix_g_det (x : E 3) : (metricMatrix g x).det = a (x 2) ^ 2 := by
  rw [metricMatrix_g_eq x, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [sq]

private lemma metricMatrix_g_inv (x : E 3) :
    (metricMatrix g x)⁻¹ = Matrix.diagonal ![1, (a (x 2))⁻¹, (a (x 2))⁻¹] := by
  rw [metricMatrix_g_eq x]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i
  · norm_num
  · exact mul_inv_cancel₀ (ne_of_gt (a_pos (x 2)))
  · exact mul_inv_cancel₀ (ne_of_gt (a_pos (x 2)))

/-- Helper: `ContDiff ℝ ∞` for a map into `E 3` via its three coordinate functions. -/
private lemma contDiff_toLp3 {u₀ u₁ u₂ : E 3 → ℝ}
    (h0 : ContDiff ℝ ∞ u₀) (h1 : ContDiff ℝ ∞ u₁) (h2 : ContDiff ℝ ∞ u₂) :
    ContDiff ℝ ∞ (fun x : E 3 => (WithLp.toLp 2 ![u₀ x, u₁ x, u₂ x] : E 3)) := by
  have heq : (fun x : E 3 => (WithLp.toLp 2 ![u₀ x, u₁ x, u₂ x] : E 3)) =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv ∘
      (fun x : E 3 => ![u₀ x, u₁ x, u₂ x]) := rfl
  rw [heq]
  refine ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma contDiff_w : ContDiff ℝ ∞ w := by
  refine contDiff_toLp3 (proj_contDiff 0) (proj_contDiff 1) ?_
  exact (((proj_contDiff 0).pow 2).sub ((proj_contDiff 1).pow 2)).add
    (contDiff_const.mul (contDiff_φ.comp (proj_contDiff 2)))

private lemma contDiff_f : ContDiff ℝ ∞ f := by
  refine contDiff_toLp3 (proj_contDiff 0) (proj_contDiff 1) ?_
  have hw2 : ContDiff ℝ ∞ (fun x : E 3 => (x 0) ^ 2 - (x 1) ^ 2 + δ * φ (x 2)) :=
    (((proj_contDiff 0).pow 2).sub ((proj_contDiff 1).pow 2)).add
      (contDiff_const.mul (contDiff_φ.comp (proj_contDiff 2)))
  have hq : ContDiff ℝ ∞ (fun x : E 3 => 1 - (x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2) :=
    ((contDiff_const.sub ((proj_contDiff 0).pow 2)).sub ((proj_contDiff 1).pow 2)).sub
      ((proj_contDiff 2).pow 2)
  exact hw2.add (contDiff_const.mul hq)

private lemma w_eq_f_on_sphere {x : E 3} (hx : x ∈ sphere (0 : E 3) 1) : w x = f x := by
  rw [mem_sphere_zero_iff_norm] at hx
  have hsq : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_three] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    linarith
  ext i
  fin_cases i
  · rfl
  · rfl
  · change (x 0) ^ 2 - (x 1) ^ 2 + δ * φ (x 2) =
      (x 0) ^ 2 - (x 1) ^ 2 + δ * φ (x 2) + c * (1 - (x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2)
    have hzero : 1 - (x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2 = 0 := by linarith
    rw [hzero, mul_zero, add_zero]

end MetricAndMaps

section DerivativesAndHarmonicity

/-- Coordinate projection `HasFDerivAt`. -/
private lemma hasFDerivAt_proj (i : Fin 3) (x : E 3) :
    HasFDerivAt (fun y : E 3 => y i) (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).hasFDerivAt

/-- Partial derivative via `HasFDerivAt`. -/
private lemma partialDeriv_eq_of_hasFDerivAt {u : E 3 → ℝ} {L : E 3 →L[ℝ] ℝ} {x : E 3}
    (h : HasFDerivAt u L x) (i : Fin 3) :
    partialDeriv i u x = L (EuclideanSpace.single i 1) := by
  unfold partialDeriv
  rw [h.fderiv]

private lemma partialDeriv_const (r : ℝ) (i : Fin 3) (x : E 3) :
    partialDeriv i (fun _ : E 3 => r) x = 0 := by
  rw [partialDeriv_eq_of_hasFDerivAt (hasFDerivAt_const r x) i]; simp

private lemma partialDeriv_proj (k i : Fin 3) (x : E 3) :
    partialDeriv i (fun y : E 3 => y k) x = if k = i then 1 else 0 := by
  rw [partialDeriv_eq_of_hasFDerivAt (hasFDerivAt_proj k x) i]
  simp

/-- Chain rule composing a scalar `HasDerivAt` with a coordinate projection `E 3 → ℝ`. -/
private lemma hasFDerivAt_comp_proj {u : ℝ → ℝ} {u' : ℝ} (i : Fin 3) (x : E 3)
    (hu : HasDerivAt u u' (x i)) :
    HasFDerivAt (fun y : E 3 => u (y i)) (u' • (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ)) x := by
  have h1 : HasFDerivAt (fun y : E 3 => u (y i))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u').comp
        (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ)) x :=
    hu.hasFDerivAt.comp x (hasFDerivAt_proj i x)
  have heq : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u').comp
      (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ) =
      u' • (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ) := by
    ext v
    simp [mul_comm]
  rwa [heq] at h1

private lemma hasFDerivAt_sq_proj (i : Fin 3) (x : E 3) :
    HasFDerivAt (fun y : E 3 => (y i) ^ 2)
      ((2 * x i) • (EuclideanSpace.proj i : E 3 →L[ℝ] ℝ)) x := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x i) (x i) := by
    simpa using hasDerivAt_pow 2 (x i)
  exact hasFDerivAt_comp_proj i x h

private lemma hasFDerivAt_w2 (x : E 3) :
    HasFDerivAt (fun y : E 3 => (y 0) ^ 2 - (y 1) ^ 2 + δ * φ (y 2))
      ((2 * x 0) • (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ) -
       (2 * x 1) • (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ) +
       (δ * φ₁ (x 2)) • (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ)) x :=
  ((hasFDerivAt_sq_proj 0 x).sub (hasFDerivAt_sq_proj 1 x)).add
    (hasFDerivAt_comp_proj 2 x ((hasDerivAt_φ (x 2)).const_mul δ))

private lemma hasFDerivAt_f2 (x : E 3) :
    HasFDerivAt
      (fun y : E 3 => (y 0) ^ 2 - (y 1) ^ 2 + δ * φ (y 2) +
        c * (1 - (y 0) ^ 2 - (y 1) ^ 2 - (y 2) ^ 2))
      (((2 * x 0) • (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ) -
        (2 * x 1) • (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ) +
        (δ * φ₁ (x 2)) • (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ)) +
       c • ((((0 : E 3 →L[ℝ] ℝ) -
         (2 * x 0) • (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ)) -
         (2 * x 1) • (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ)) -
         (2 * x 2) • (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ))) x :=
  (hasFDerivAt_w2 x).add
    (((((hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_sq_proj 0 x)).sub
      (hasFDerivAt_sq_proj 1 x)).sub (hasFDerivAt_sq_proj 2 x)).const_mul c)

private lemma partialDeriv_w2_0 (x : E 3) :
    partialDeriv 0 (fun y : E 3 => w y 2) x = 2 * x 0 := by
  change partialDeriv 0 (fun y : E 3 => (y 0) ^ 2 - (y 1) ^ 2 + δ * φ (y 2)) x = 2 * x 0
  rw [partialDeriv_eq_of_hasFDerivAt (hasFDerivAt_w2 x) 0]
  simp

private lemma partialDeriv_w2_1 (x : E 3) :
    partialDeriv 1 (fun y : E 3 => w y 2) x = -2 * x 1 := by
  change partialDeriv 1 (fun y : E 3 => (y 0) ^ 2 - (y 1) ^ 2 + δ * φ (y 2)) x = -2 * x 1
  rw [partialDeriv_eq_of_hasFDerivAt (hasFDerivAt_w2 x) 1]
  simp

private lemma partialDeriv_w2_2 (x : E 3) :
    partialDeriv 2 (fun y : E 3 => w y 2) x = δ * φ₁ (x 2) := by
  change partialDeriv 2 (fun y : E 3 => (y 0) ^ 2 - (y 1) ^ 2 + δ * φ (y 2)) x = δ * φ₁ (x 2)
  rw [partialDeriv_eq_of_hasFDerivAt (hasFDerivAt_w2 x) 2]
  simp

/-- Simplified formula for `scaledLaplaceBeltrami g u x` for our diagonal metric `g`. -/
private lemma scaledLaplaceBeltrami_g_eq (u : E 3 → ℝ) (x : E 3) :
    scaledLaplaceBeltrami g u x =
      partialDeriv 0 (fun y => a (y 2) * partialDeriv 0 u y) x +
      partialDeriv 1 (fun y => partialDeriv 1 u y) x +
      partialDeriv 2 (fun y => partialDeriv 2 u y) x := by
  unfold scaledLaplaceBeltrami
  rw [Fin.sum_univ_three]
  have hsqrt : ∀ y : E 3, Real.sqrt (metricMatrix g y).det = a (y 2) := by
    intro y
    rw [metricMatrix_g_det y, Real.sqrt_sq (le_of_lt (a_pos (y 2)))]
  have hflux0 : (fun y : E 3 => Real.sqrt (metricMatrix g y).det *
      ∑ j : Fin 3, (metricMatrix g y)⁻¹ 0 j * partialDeriv j u y) =
      (fun y : E 3 => a (y 2) * partialDeriv 0 u y) := by
    ext y
    rw [hsqrt y, metricMatrix_g_inv y, Fin.sum_univ_three]
    simp
  have hflux1 : (fun y : E 3 => Real.sqrt (metricMatrix g y).det *
      ∑ j : Fin 3, (metricMatrix g y)⁻¹ 1 j * partialDeriv j u y) =
      (fun y : E 3 => partialDeriv 1 u y) := by
    ext y
    have ha : a (y 2) ≠ 0 := ne_of_gt (a_pos (y 2))
    rw [hsqrt y, metricMatrix_g_inv y, Fin.sum_univ_three]
    simp [mul_inv_cancel_left₀ ha]
  have hflux2 : (fun y : E 3 => Real.sqrt (metricMatrix g y).det *
      ∑ j : Fin 3, (metricMatrix g y)⁻¹ 2 j * partialDeriv j u y) =
      (fun y : E 3 => partialDeriv 2 u y) := by
    ext y
    have ha : a (y 2) ≠ 0 := ne_of_gt (a_pos (y 2))
    rw [hsqrt y, metricMatrix_g_inv y, Fin.sum_univ_three]
    simp [mul_inv_cancel_left₀ ha]
  rw [hflux0, hflux1, hflux2]

/-- Every component of `w` is `g`-harmonic everywhere on `ℝ³`. -/
private lemma w_harmonic (x : E 3) (k : Fin 3) :
    scaledLaplaceBeltrami g (fun y => w y k) x = 0 := by
  rw [scaledLaplaceBeltrami_g_eq]
  fin_cases k
  · change partialDeriv 0 (fun y : E 3 => a (y 2) * partialDeriv 0 (fun z => w z 0) y) x +
      partialDeriv 1 (fun y : E 3 => partialDeriv 1 (fun z => w z 0) y) x +
      partialDeriv 2 (fun y : E 3 => partialDeriv 2 (fun z => w z 0) y) x = 0
    have h0 : (fun y : E 3 => a (y 2) * partialDeriv 0 (fun z => w z 0) y) =
        (fun y : E 3 => a (y 2)) := by
      ext y; change a (y 2) * partialDeriv 0 (fun z => z 0) y = a (y 2)
      rw [partialDeriv_proj]; simp
    have h1 : (fun y : E 3 => partialDeriv 1 (fun z => w z 0) y) = (fun _ => (0 : ℝ)) := by
      ext y; change partialDeriv 1 (fun z => z 0) y = 0; rw [partialDeriv_proj]; simp
    have h2 : (fun y : E 3 => partialDeriv 2 (fun z => w z 0) y) = (fun _ => (0 : ℝ)) := by
      ext y; change partialDeriv 2 (fun z => z 0) y = 0; rw [partialDeriv_proj]; simp
    rw [h0, h1, h2, partialDeriv_const, partialDeriv_const]
    have hda : HasFDerivAt (fun y : E 3 => a (y 2))
        ((deriv a (x 2)) • (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ)) x :=
      hasFDerivAt_comp_proj 2 x (contDiff_a.differentiable (by simp) (x 2)).hasDerivAt
    rw [partialDeriv_eq_of_hasFDerivAt hda 0]
    simp
  · change partialDeriv 0 (fun y : E 3 => a (y 2) * partialDeriv 0 (fun z => w z 1) y) x +
      partialDeriv 1 (fun y : E 3 => partialDeriv 1 (fun z => w z 1) y) x +
      partialDeriv 2 (fun y : E 3 => partialDeriv 2 (fun z => w z 1) y) x = 0
    have h0 : (fun y : E 3 => a (y 2) * partialDeriv 0 (fun z => w z 1) y) =
        (fun _ => (0 : ℝ)) := by
      ext y; change a (y 2) * partialDeriv 0 (fun z => z 1) y = 0; rw [partialDeriv_proj]; simp
    have h1 : (fun y : E 3 => partialDeriv 1 (fun z => w z 1) y) = (fun _ => (1 : ℝ)) := by
      ext y; change partialDeriv 1 (fun z => z 1) y = 1; rw [partialDeriv_proj]; simp
    have h2 : (fun y : E 3 => partialDeriv 2 (fun z => w z 1) y) = (fun _ => (0 : ℝ)) := by
      ext y; change partialDeriv 2 (fun z => z 1) y = 0; rw [partialDeriv_proj]; simp
    rw [h0, h1, h2, partialDeriv_const, partialDeriv_const, partialDeriv_const]; ring
  · change partialDeriv 0 (fun y : E 3 => a (y 2) * partialDeriv 0 (fun z => w z 2) y) x +
      partialDeriv 1 (fun y : E 3 => partialDeriv 1 (fun z => w z 2) y) x +
      partialDeriv 2 (fun y : E 3 => partialDeriv 2 (fun z => w z 2) y) x = 0
    have h0 : (fun y : E 3 => a (y 2) * partialDeriv 0 (fun z => w z 2) y) =
        (fun y : E 3 => a (y 2) * (2 * y 0)) := by
      ext y; rw [partialDeriv_w2_0 y]
    have h1 : (fun y : E 3 => partialDeriv 1 (fun z => w z 2) y) =
        (fun y : E 3 => -2 * y 1) := by
      ext y; rw [partialDeriv_w2_1 y]
    have h2 : (fun y : E 3 => partialDeriv 2 (fun z => w z 2) y) =
        (fun y : E 3 => δ * φ₁ (y 2)) := by
      ext y; rw [partialDeriv_w2_2 y]
    rw [h0, h1, h2]
    have hd0 : HasFDerivAt (fun y : E 3 => a (y 2) * (2 * y 0))
        ((a (x 2)) • ((2 : ℝ) • (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ)) +
         (2 * x 0) • ((deriv a (x 2)) • (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ))) x := by
      have ha_d : HasFDerivAt (fun y : E 3 => a (y 2))
          ((deriv a (x 2)) • (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ)) x :=
        hasFDerivAt_comp_proj 2 x (contDiff_a.differentiable (by simp) (x 2)).hasDerivAt
      have hx0_d : HasFDerivAt (fun y : E 3 => 2 * y 0)
          ((2 : ℝ) • (EuclideanSpace.proj 0 : E 3 →L[ℝ] ℝ)) x :=
        (hasFDerivAt_proj 0 x).const_mul 2
      exact ha_d.mul hx0_d
    have hd1 : HasFDerivAt (fun y : E 3 => -2 * y 1)
        ((-2 : ℝ) • (EuclideanSpace.proj 1 : E 3 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_proj 1 x).const_mul (-2)
    have hd2 : HasFDerivAt (fun y : E 3 => δ * φ₁ (y 2))
        ((δ * φ₂ (x 2)) • (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ)) x :=
      hasFDerivAt_comp_proj 2 x ((hasDerivAt_φ₁ (x 2)).const_mul δ)
    rw [partialDeriv_eq_of_hasFDerivAt hd0 0, partialDeriv_eq_of_hasFDerivAt hd1 1,
        partialDeriv_eq_of_hasFDerivAt hd2 2]
    simp
    unfold a
    ring

/-- General determinant formula for a lower-triangular map `(x₀, x₁, u(x))` on `E 3`. -/
private lemma det_lower_tri {u : E 3 → ℝ} {L : E 3 →L[ℝ] ℝ} {x : E 3}
    (hu : HasFDerivAt u L x) :
    LinearMap.det ((fderiv ℝ (fun y : E 3 => (WithLp.toLp 2 ![y 0, y 1, u y] : E 3)) x :
      E 3 →L[ℝ] E 3) : E 3 →ₗ[ℝ] E 3) = L (EuclideanSpace.single 2 1) := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] E 3 := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  let D : E 3 →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, L]
  have hpi : HasFDerivAt (fun y : E 3 => ![y 0, y 1, u y]) D x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa [D] using hasFDerivAt_proj 0 x
    · simpa [D] using hasFDerivAt_proj 1 x
    · simpa [D] using hu
  have hF : HasFDerivAt (fun y : E 3 => (WithLp.toLp 2 ![y 0, y 1, u y] : E 3))
      (e.toContinuousLinearMap.comp D) x :=
    e.hasFDerivAt.comp x hpi
  rw [hF.fderiv]
  let b := PiLp.basisFun 2 ℝ (Fin 3)
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      ((e.toContinuousLinearMap.comp D : E 3 →L[ℝ] E 3) : E 3 →ₗ[ℝ] E 3) =
      !![1, 0, 0;
         0, 1, 0;
         L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1),
           L (EuclideanSpace.single 2 1)] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hb : b j = EuclideanSpace.single j 1 := PiLp.basisFun_apply 2 ℝ (Fin 3) j
    have hrepr : ∀ v : E 3, b.repr v i = v i := fun _ => rfl
    rw [hb, hrepr]
    change D (EuclideanSpace.single j 1) i = _
    fin_cases i <;> fin_cases j <;> simp [D]
  rw [hmat, Matrix.det_fin_three]
  simp

private lemma det_f_eq (x : E 3) :
    LinearMap.det ((fderiv ℝ f x : E 3 →L[ℝ] E 3) : E 3 →ₗ[ℝ] E 3) =
      δ * φ₁ (x 2) - 2 * c * x 2 := by
  unfold f
  rw [det_lower_tri (hasFDerivAt_f2 x)]
  simp
  ring

private lemma det_w_eq (x : E 3) :
    LinearMap.det ((fderiv ℝ w x : E 3 →L[ℝ] E 3) : E 3 →ₗ[ℝ] E 3) =
      δ * φ₁ (x 2) := by
  unfold w
  rw [det_lower_tri (hasFDerivAt_w2 x)]
  simp

private lemma det_f_pos_on_closedBall {x : E 3} (hx : x ∈ closedBall (0 : E 3) 1) :
    0 < LinearMap.det ((fderiv ℝ f x : E 3 →L[ℝ] E 3) : E 3 →ₗ[ℝ] E 3) := by
  rw [det_f_eq x]
  rw [mem_closedBall_zero_iff] at hx
  have hx2 : |x 2| ≤ 1 := by
    have hle := PiLp.norm_apply_le x (2 : Fin 3)
    rw [Real.norm_eq_abs] at hle
    exact le_trans hle hx
  exact det_f_pos hx2

private lemma singular_set_pos_volume :
    volume {x : E 3 | x ∈ ball (0 : E 3) 1 ∧
      LinearMap.det ((fderiv ℝ w x : E 3 →L[ℝ] E 3) : E 3 →ₗ[ℝ] E 3) = 0} ≠ 0 := by
  let p : E 3 := WithLp.toLp 2 ![0, 0, -(3 / 4 : ℝ)]
  have hp_norm : ‖p‖ = 3 / 4 := by
    have hsq : ‖p‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [p]
    nlinarith [norm_nonneg p]
  have hsub : ball p (1 / 8 : ℝ) ⊆
      {x : E 3 | x ∈ ball (0 : E 3) 1 ∧
        LinearMap.det ((fderiv ℝ w x : E 3 →L[ℝ] E 3) : E 3 →ₗ[ℝ] E 3) = 0} := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      calc ‖x‖ = ‖(x - p) + p‖ := by simp
        _ ≤ ‖x - p‖ + ‖p‖ := norm_add_le _ _
        _ < 1 / 8 + 3 / 4 := by linarith
        _ < 1 := by norm_num
    · rw [det_w_eq x]
      have h2 : |x 2 - p 2| < 1 / 8 := by
        have hle := PiLp.norm_apply_le (x - p) (2 : Fin 3)
        rw [Real.norm_eq_abs] at hle
        exact lt_of_le_of_lt hle hx
      have hp2 : p 2 = -(3 / 4 : ℝ) := rfl
      have hx2 : x 2 + 1 / 2 ≤ 0 := by linarith [(abs_lt.mp h2).2, hp2]
      unfold φ₁ ψ₁
      rw [expNegInvGlue.zero_of_nonpos hx2, mul_zero, mul_zero]
  have hpos : 0 < volume (ball p (1 / 8 : ℝ)) :=
    Metric.measure_ball_pos volume p (by norm_num)
  exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono hsub))

end DerivativesAndHarmonicity

end MO238755Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238755.main) := by
  intro hmain
  have hzero := hmain 3 MO238755Disproof.g MO238755Disproof.f MO238755Disproof.w
    MO238755Disproof.g_contDiff
    MO238755Disproof.g_symm
    (fun x _ => MO238755Disproof.metricMatrix_g_posDef x)
    MO238755Disproof.contDiff_f
    (fun _ hx => MO238755Disproof.det_f_pos_on_closedBall hx)
    MO238755Disproof.contDiff_w.continuous.continuousOn
    (MO238755Disproof.contDiff_w.of_le (by simpa using WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffOn
    (fun x _ k => MO238755Disproof.w_harmonic x k)
    (fun _ hx => MO238755Disproof.w_eq_f_on_sphere hx)
  exact MO238755Disproof.singular_set_pos_volume hzero
