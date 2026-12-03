import OMAStatements.S_mo_293159
import Mathlib

/-!
# Proof of MO 293159, question (ii): traces of the cosecant Hankel matrix

Proves `OMA.S_mo_293159.main` for every `m > 0`:
1. `(G m).PosDef`,
2. `((G m) ^ 0).trace = (m : ℝ)`,
3. `∀ k : ℕ, ((G m) ^ (k + 1)).trace = -PowerSeries.coeff k (PowerSeries.derivative ℝ (Q m) * (Q m)⁻¹)`,
4. `(CFC.log (G m)).trace = Real.log (weight (Finset.univ : Finset (Fin m)))`.

## Attribution and Proof Structure
Statement by `@jiyongparkphysics` from MathOverflow 293159. Uses the classical Cauchy determinant
formula (A. L. Cauchy, 1841) via Schur complement elimination on the symmetric additive Cauchy
matrix `1 / (x_i + x_j)` with `x_i = tan (angle m i)`:
- `G m = diag(1 / cos θ_i) * (1 / (tan θ_i + tan θ_j)) * diag(1 / cos θ_i)` for `θ_i ∈ (0, π / 2)`.
- The Schur complement identity `1/(b+c) - 2a/((b+a)(a+c)) = ((b-a)/(b+a)) * (1/(b+c)) * ((c-a)/(c+a))`
  yields both positive definiteness of `G m` and the principal minor identity `det ((G m)|_{s×s}) = weight s`.
- Expanding `det (1 - X • G m)` by permutations identifies `Q m` with `det (1 - X • G m)` in
  `PowerSeries ℝ`, while the Hermitian spectral theorem diagonalizes `G m = U * diag(λ) * Uᵀ`,
  giving `Q m = ∏ i, (1 - C (λ i) * X)`, the logarithmic derivative trace formula, and
  `(CFC.log (G m)).trace = ∑ i, Real.log (λ i) = Real.log (det (G m)) = Real.log (weight univ)`.
-/

namespace MO293159Proof

open Real Matrix Polynomial PowerSeries OMA.S_mo_293159
open scoped BigOperators

section AngleAndTrig

private lemma angle_pos {m : ℕ} (hm : 0 < m) (i : Fin m) : 0 < angle m i := by
  unfold angle
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hi : (0 : ℝ) < (i.val : ℝ) + 1 / 4 := by positivity
  have hpi : (0 : ℝ) < π := Real.pi_pos
  positivity

private lemma angle_lt_pi_div_two {m : ℕ} (hm : 0 < m) (i : Fin m) : angle m i < π / 2 := by
  unfold angle
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hi : (i.val : ℝ) + 1 / 4 < (m : ℝ) := by
    have hlt : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
    linarith
  have hpi : (0 : ℝ) < π := Real.pi_pos
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  nlinarith

private lemma angle_strictMono {m : ℕ} (hm : 0 < m) : StrictMono (angle m) := by
  intro i j hij
  unfold angle
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  have hpi : (0 : ℝ) < π := Real.pi_pos
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hpi) (by positivity)

private lemma cos_angle_pos {m : ℕ} (hm : 0 < m) (i : Fin m) : 0 < cos (angle m i) := by
  apply Real.cos_pos_of_mem_Ioo
  have h1 := angle_pos hm i
  have h2 := angle_lt_pi_div_two hm i
  constructor <;> linarith

private lemma sin_angle_pos {m : ℕ} (hm : 0 < m) (i : Fin m) : 0 < sin (angle m i) := by
  apply Real.sin_pos_of_pos_of_lt_pi (angle_pos hm i)
  linarith [angle_lt_pi_div_two hm i, Real.pi_pos]

private lemma tan_angle_pos {m : ℕ} (hm : 0 < m) (i : Fin m) : 0 < tan (angle m i) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_angle_pos hm i) (cos_angle_pos hm i)

private lemma tan_angle_strictMono {m : ℕ} (hm : 0 < m) :
    StrictMono (fun i : Fin m => tan (angle m i)) := by
  intro i j hij
  apply Real.strictMonoOn_tan
  · constructor <;> linarith [angle_pos hm i, angle_lt_pi_div_two hm i]
  · constructor <;> linarith [angle_pos hm j, angle_lt_pi_div_two hm j]
  · exact angle_strictMono hm hij

private lemma sin_angle_add_pos {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    0 < sin (angle m i + angle m j) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [angle_pos hm i, angle_pos hm j]
  · linarith [angle_lt_pi_div_two hm i, angle_lt_pi_div_two hm j]

private lemma tan_add_tan_eq {a b : ℝ} (hca : cos a ≠ 0) (hcb : cos b ≠ 0) :
    tan a + tan b = sin (a + b) / (cos a * cos b) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_add]
  field_simp

private lemma tan_sub_tan_eq {a b : ℝ} (hca : cos a ≠ 0) (hcb : cos b ≠ 0) :
    tan b - tan a = sin (b - a) / (cos a * cos b) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
  field_simp

private lemma inv_sin_add_eq {a b : ℝ} (hca : cos a ≠ 0) (hcb : cos b ≠ 0) (hs : sin (a + b) ≠ 0) :
    1 / sin (a + b) = (1 / cos a) * (1 / (tan a + tan b)) * (1 / cos b) := by
  rw [tan_add_tan_eq hca hcb]
  field_simp

private lemma inv_sin_two_mul_eq {a : ℝ} (hca : cos a ≠ 0) (hsa : sin a ≠ 0) :
    1 / sin (2 * a) = (1 / cos a) ^ 2 * (1 / (2 * tan a)) := by
  rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  field_simp

private lemma tan_ratio_eq_sin_ratio {a b : ℝ} (hca : cos a ≠ 0) (hcb : cos b ≠ 0)
    (hs : sin (a + b) ≠ 0) :
    (tan b - tan a) / (tan a + tan b) = sin (b - a) / sin (a + b) := by
  rw [tan_sub_tan_eq hca hcb, tan_add_tan_eq hca hcb]
  field_simp

end AngleAndTrig

section CauchyMatrix

/-- Symmetric additive Cauchy matrix `C_{i, j} = 1 / (x i + x j)`. -/
private noncomputable def cauchyMat {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 / (x i + x j)

private lemma cauchyMat_isHermitian {n : ℕ} (x : Fin n → ℝ) : (cauchyMat x).IsHermitian := by
  ext i j
  simp [cauchyMat, add_comm]

/-- Core Schur complement identity for the symmetric additive Cauchy matrix. -/
private lemma cauchy_schur_entry {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 / (b + c) - (2 * a / (b + a)) * (1 / (a + c)) =
      ((b - a) / (b + a)) * (1 / (b + c)) * ((c - a) / (c + a)) := by
  have h1 : b + c ≠ 0 := by linarith
  have h2 : b + a ≠ 0 := by linarith
  have h3 : a + c ≠ 0 := by linarith
  have h4 : c + a ≠ 0 := by linarith
  field_simp
  ring

/-- Quadratic form Schur decomposition for `cauchyMat` on `Fin (n + 1)`. -/
private lemma cauchyMat_quad_succ {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : ∀ i, 0 < x i)
    (v : Fin (n + 1) → ℝ) :
    v ⬝ᵥ (cauchyMat x *ᵥ v) =
      (1 / (2 * x 0)) * (v 0 + ∑ i : Fin n, (2 * x 0 / (x i.succ + x 0)) * v i.succ) ^ 2 +
      (fun i : Fin n => ((x i.succ - x 0) / (x i.succ + x 0)) * v i.succ) ⬝ᵥ
        (cauchyMat (fun i : Fin n => x i.succ) *ᵥ
          (fun i : Fin n => ((x i.succ - x 0) / (x i.succ + x 0)) * v i.succ)) := by
  set a := x 0
  set x' : Fin n → ℝ := fun i => x i.succ
  set w : Fin n → ℝ := fun i => v i.succ
  set S : ℝ := ∑ i : Fin n, (2 * a / (x' i + a)) * w i
  have ha : 0 < a := hx 0
  have hL : v ⬝ᵥ (cauchyMat x *ᵥ v) =
      v 0 * (1 / (a + a)) * v 0 +
      (∑ j : Fin n, v 0 * (1 / (a + x' j)) * w j) +
      (∑ i : Fin n, w i * (1 / (x' i + a)) * v 0) +
      ∑ i : Fin n, ∑ j : Fin n, w i * (1 / (x' i + x' j)) * w j := by
    simp only [dotProduct, mulVec, cauchyMat, Matrix.of_apply, Fin.sum_univ_succ]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∀ j : Fin n, v 0 * (1 / (x 0 + x j.succ) * v j.succ) =
        v 0 * (1 / (a + x' j)) * w j := fun j => by ring
    have h2 : ∀ i : Fin n, v i.succ * (1 / (x i.succ + x 0) * v 0) =
        w i * (1 / (x' i + a)) * v 0 := fun i => by ring
    have h3 : ∀ i j : Fin n, v i.succ * (1 / (x i.succ + x j.succ) * v j.succ) =
        w i * (1 / (x' i + x' j)) * w j := fun i j => by ring
    simp only [h1, h2, h3]
    ring
  have hS2 : (1 / (2 * a)) * S ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        w i * ((2 * a / (x' i + a)) * (1 / (a + x' j))) * w j := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : x' i + a ≠ 0 := by linarith [hx i.succ]
    have hj : x' j + a ≠ 0 := by linarith [hx j.succ]
    have hj' : a + x' j ≠ 0 := by linarith [hx j.succ]
    field_simp
    ring
  have hcross : (1 / (2 * a)) * (2 * v 0 * S) =
      (∑ j : Fin n, v 0 * (1 / (a + x' j)) * w j) +
      (∑ i : Fin n, w i * (1 / (x' i + a)) * v 0) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi1 : x' i + a ≠ 0 := by linarith [hx i.succ]
    have hi2 : a + x' i ≠ 0 := by linarith [hx i.succ]
    field_simp
    ring
  have hRquad :
      (fun i : Fin n => ((x' i - a) / (x' i + a)) * w i) ⬝ᵥ
        (cauchyMat x' *ᵥ (fun i : Fin n => ((x' i - a) / (x' i + a)) * w i)) =
      ∑ i : Fin n, ∑ j : Fin n,
        w i * (((x' i - a) / (x' i + a)) * (1 / (x' i + x' j)) *
          ((x' j - a) / (x' j + a))) * w j := by
    simp only [dotProduct, mulVec, cauchyMat, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hdouble :
      (∑ i : Fin n, ∑ j : Fin n, w i * (1 / (x' i + x' j)) * w j) =
      (∑ i : Fin n, ∑ j : Fin n,
        w i * ((2 * a / (x' i + a)) * (1 / (a + x' j))) * w j) +
      (∑ i : Fin n, ∑ j : Fin n,
        w i * (((x' i - a) / (x' i + a)) * (1 / (x' i + x' j)) *
          ((x' j - a) / (x' j + a))) * w j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsch := cauchy_schur_entry ha (hx i.succ) (hx j.succ)
    linear_combination w i * w j * hsch
  have hdiag : v 0 * (1 / (a + a)) * v 0 = (1 / (2 * a)) * v 0 ^ 2 := by
    have : a + a = 2 * a := by ring
    rw [this]; ring
  have hexp : (1 / (2 * a)) * (v 0 + S) ^ 2 =
      (1 / (2 * a)) * v 0 ^ 2 + (1 / (2 * a)) * (2 * v 0 * S) + (1 / (2 * a)) * S ^ 2 := by ring
  rw [hL, hdiag, hdouble, hexp, hcross, hS2, hRquad]
  ring

/-- Every symmetric additive Cauchy matrix on distinct positive nodes is positive definite. -/
private lemma cauchyMat_posDef {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hinj : Function.Injective x) : (cauchyMat x).PosDef := by
  induction n with
  | zero =>
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨cauchyMat_isHermitian x, fun v hv => ?_⟩
    exact False.elim (hv (Subsingleton.elim v 0))
  | succ n ih =>
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨cauchyMat_isHermitian x, fun v hv => ?_⟩
    simp only [star_trivial]
    rw [cauchyMat_quad_succ hx v]
    set x' : Fin n → ℝ := fun i => x i.succ
    set w : Fin n → ℝ := fun i => v i.succ
    set w' : Fin n → ℝ := fun i => ((x' i - x 0) / (x' i + x 0)) * w i
    have hx' : ∀ i : Fin n, 0 < x' i := fun i => hx i.succ
    have hinj' : Function.Injective x' := fun i j h => Fin.succ_injective n (hinj h)
    have hPD' : (cauchyMat x').PosDef := ih hx' hinj'
    have hfirst_nn : 0 ≤ (1 / (2 * x 0)) *
        (v 0 + ∑ i : Fin n, (2 * x 0 / (x' i + x 0)) * w i) ^ 2 := by
      have ha : 0 < x 0 := hx 0
      positivity
    by_cases hw : w = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun hw j
      have hsum0 : (∑ i : Fin n, (2 * x 0 / (x' i + x 0)) * w i) = 0 := by
        simp [hw]
      have hw'0 : w' = 0 := by ext i; simp [w', hw]
      rw [hsum0, add_zero, hw'0]
      simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
      have ha : 0 < x 0 := hx 0
      have hsq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
      positivity
    · have hw' : w' ≠ 0 := by
        intro h0
        apply hw
        ext i
        have hi0 : ((x' i - x 0) / (x' i + x 0)) * w i = 0 := congrFun h0 i
        have hne : x' i - x 0 ≠ 0 := sub_ne_zero.mpr fun h =>
          Fin.succ_ne_zero i (hinj h)
        have hpos : x' i + x 0 ≠ 0 := by linarith [hx i.succ, hx 0]
        have hrat : (x' i - x 0) / (x' i + x 0) ≠ 0 := div_ne_zero hne hpos
        exact (mul_eq_zero.mp hi0).resolve_left hrat
      have hpos' : 0 < w' ⬝ᵥ (cauchyMat x' *ᵥ w') := by
        simpa [star_trivial] using hPD'.dotProduct_mulVec_pos hw'
      linarith

/-- Exact determinant formula for the symmetric additive Cauchy matrix on positive nodes. -/
private lemma det_cauchyMat {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (cauchyMat x).det =
      (∏ i : Fin n, 1 / (2 * x i)) *
        ∏ i : Fin n, ∏ j : Fin n,
          if i < j then ((x j - x i) / (x i + x j)) ^ 2 else 1 := by
  induction n with
  | zero => simp [cauchyMat]
  | succ n ih =>
    set a := x 0
    set x' : Fin n → ℝ := fun i => x i.succ
    have ha : 0 < a := hx 0
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j =>
        if i = j then 1 else if j = 0 then -(2 * a / (x i + a)) else 0
    have hL_tri : L.IsLowerTriangular := by
      intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
      simp [L, hne, hj0]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L hL_tri]
      simp [L]
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := L * cauchyMat x
    have hM00 : M 0 0 = 1 / (2 * a) := by
      simp only [M, Matrix.mul_apply, Fin.sum_univ_succ, L, cauchyMat, Matrix.of_apply,
        ↓reduceIte, one_mul]
      have hzero : (∑ k : Fin n,
          (if (0 : Fin (n + 1)) = k.succ then (1 : ℝ) else
            if k.succ = 0 then -(2 * a / (x 0 + a)) else 0) * (1 / (x k.succ + x 0))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have h1 : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
        have h2 : k.succ ≠ 0 := Fin.succ_ne_zero k
        simp [h1, h2]
      rw [hzero, add_zero]
      have : x 0 + x 0 = 2 * a := by ring
      rw [this]
    have hM_col0 : ∀ i : Fin n, M i.succ 0 = 0 := by
      intro i
      simp only [M, Matrix.mul_apply, Fin.sum_univ_succ, L, cauchyMat, Matrix.of_apply,
        Fin.succ_ne_zero, ↓reduceIte]
      have hrest : (∑ k : Fin n,
          (if i.succ = k.succ then (1 : ℝ) else 0) * (1 / (x k.succ + a))) =
          1 / (x' i + a) := by
        rw [Finset.sum_eq_single i]
        · simp [x']
        · intro k _ hki
          have : i.succ ≠ k.succ := fun h => hki (Fin.succ_injective n h).symm
          simp [this]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hrest]
      have hxa : x' i + a ≠ 0 := by linarith [hx i.succ]
      have ha2 : a + a ≠ 0 := by linarith
      change -(2 * a / (x' i + a)) * (1 / (a + a)) + 1 / (x' i + a) = 0
      field_simp
      ring
    let D : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun i => (x' i - a) / (x' i + a)
    have hM_sub : M.submatrix Fin.succ Fin.succ = D * cauchyMat x' * D := by
      ext i j
      have hR : (D * cauchyMat x' * D) i j =
          ((x' i - a) / (x' i + a)) * (1 / (x' i + x' j)) * ((x' j - a) / (x' j + a)) := by
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp [cauchyMat]
      rw [hR]
      simp only [Matrix.submatrix_apply, M, Matrix.mul_apply, Fin.sum_univ_succ, L, cauchyMat,
        Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
      have hrest : (∑ k : Fin n,
          (if i.succ = k.succ then (1 : ℝ) else 0) * (1 / (x k.succ + x j.succ))) =
          1 / (x' i + x' j) := by
        rw [Finset.sum_eq_single i]
        · simp [x']
        · intro k _ hki
          have : i.succ ≠ k.succ := fun h => hki (Fin.succ_injective n h).symm
          simp [this]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hrest]
      have hsch := cauchy_schur_entry ha (hx i.succ) (hx j.succ)
      change -(2 * a / (x' i + a)) * (1 / (a + x' j)) + 1 / (x' i + x' j) =
        (x' i - a) / (x' i + a) * (1 / (x' i + x' j)) * ((x' j - a) / (x' j + a))
      linarith
    have hdet_eq : (cauchyMat x).det = M.det := by
      simp [M, Matrix.det_mul, hL_det]
    rw [hdet_eq, Matrix.det_succ_column_zero M, Fin.sum_univ_succ]
    have htail : (∑ i : Fin n, (-1 : ℝ) ^ (i.succ : ℕ) * M i.succ 0 *
        (M.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hM_col0 i, mul_zero, zero_mul]
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hM00, Fin.succAbove_zero, hM_sub,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ih (fun i => hx i.succ)]
    have hprod_diag : (∏ i : Fin (n + 1), 1 / (2 * x i)) =
        (1 / (2 * a)) * ∏ i : Fin n, 1 / (2 * x' i) := by
      rw [Fin.prod_univ_succ]
    have hprod_off :
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
          if i < j then ((x j - x i) / (x i + x j)) ^ 2 else 1) =
        (∏ k : Fin n, ((x' k - a) / (x' k + a)) ^ 2) *
        (∏ i : Fin n, ∏ j : Fin n,
          if i < j then ((x' j - x' i) / (x' i + x' j)) ^ 2 else 1) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · rw [Fin.prod_univ_succ]
        simp only [lt_self_iff_false, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [if_pos (Fin.succ_pos k)]
        have : x 0 + x k.succ = x' k + a := add_comm _ _
        rw [this]
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.prod_univ_succ]
        simp only [Fin.not_lt_zero, ↓reduceIte, one_mul, Fin.succ_lt_succ_iff]
        rfl
    rw [hprod_diag, hprod_off]
    have hsq : (∏ i : Fin n, (x' i - a) / (x' i + a)) *
        (∏ i : Fin n, (x' i - a) / (x' i + a)) =
        ∏ i : Fin n, ((x' i - a) / (x' i + a)) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => (sq _).symm
    calc 1 / (2 * a) * ((∏ i : Fin n, (x' i - a) / (x' i + a)) *
            ((∏ i : Fin n, 1 / (2 * x' i)) *
              ∏ i : Fin n, ∏ j : Fin n,
                if i < j then ((x' j - x' i) / (x' i + x' j)) ^ 2 else 1) *
            (∏ i : Fin n, (x' i - a) / (x' i + a)))
        = 1 / (2 * a) * (∏ i : Fin n, 1 / (2 * x' i)) *
            ((∏ i : Fin n, (x' i - a) / (x' i + a)) *
              (∏ i : Fin n, (x' i - a) / (x' i + a))) *
            (∏ i : Fin n, ∏ j : Fin n,
              if i < j then ((x' j - x' i) / (x' i + x' j)) ^ 2 else 1) := by ring
      _ = 1 / (2 * a) * (∏ i : Fin n, 1 / (2 * x' i)) *
            (∏ i : Fin n, ((x' i - a) / (x' i + a)) ^ 2) *
            (∏ i : Fin n, ∏ j : Fin n,
              if i < j then ((x' j - x' i) / (x' i + x' j)) ^ 2 else 1) := by rw [hsq]
      _ = 1 / (2 * a) * (∏ i : Fin n, 1 / (2 * x' i)) *
            ((∏ k : Fin n, ((x' k - a) / (x' k + a)) ^ 2) *
              ∏ i : Fin n, ∏ j : Fin n,
                if i < j then ((x' j - x' i) / (x' i + x' j)) ^ 2 else 1) := by ring

end CauchyMatrix

section MatrixGProperties

private lemma G_isHermitian (m : ℕ) : (G m).IsHermitian := by
  ext i j
  simp [G, add_comm]

private lemma G_eq_diag_mul_cauchy {m : ℕ} (hm : 0 < m) :
    G m =
      Matrix.diagonal (fun i : Fin m => 1 / cos (angle m i)) *
      cauchyMat (fun i : Fin m => tan (angle m i)) *
      Matrix.diagonal (fun i : Fin m => 1 / cos (angle m i)) := by
  ext i j
  simp only [G, cauchyMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  exact inv_sin_add_eq (ne_of_gt (cos_angle_pos hm i)) (ne_of_gt (cos_angle_pos hm j))
    (ne_of_gt (sin_angle_add_pos hm i j))

private lemma G_posDef {m : ℕ} (hm : 0 < m) : (G m).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨G_isHermitian m, fun v hv => ?_⟩
  simp only [star_trivial]
  let d : Fin m → ℝ := fun i => 1 / cos (angle m i)
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal d
  let C : Matrix (Fin m) (Fin m) ℝ := cauchyMat (fun i : Fin m => tan (angle m i))
  have hC : C.PosDef := cauchyMat_posDef (tan_angle_pos hm) (tan_angle_strictMono hm).injective
  have hG : G m = D * C * D := G_eq_diag_mul_cauchy hm
  have hDv : D *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    ext i
    have hi : d i * v i = 0 := by
      simpa [D, Matrix.mulVec_diagonal] using congrFun h0 i
    have hd : d i ≠ 0 := div_ne_zero one_ne_zero (ne_of_gt (cos_angle_pos hm i))
    exact (mul_eq_zero.mp hi).resolve_left hd
  have hquad : v ⬝ᵥ (G m *ᵥ v) = (D *ᵥ v) ⬝ᵥ (C *ᵥ (D *ᵥ v)) := by
    conv_lhs =>
      rw [hG, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
    have hvec : v ᵥ* D = D *ᵥ v := by
      ext i
      rw [Matrix.vecMul_diagonal, Matrix.mulVec_diagonal]
      ring
    rw [hvec]
  rw [hquad]
  simpa [star_trivial] using hC.dotProduct_mulVec_pos hDv

/-- Every principal minor of `G m` equals `weight s`. -/
private lemma det_submatrix_G_eq_weight {m : ℕ} (hm : 0 < m) (s : Finset (Fin m)) :
    ((G m).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det = weight s := by
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let idx : Fin s.card → Fin m := fun k => (e k).val
  have hreindex :
      ((G m).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det =
        ((G m).submatrix idx idx).det := by
    have h1 := Matrix.det_submatrix_equiv_self e.toEquiv
      ((G m).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m))
    simpa [Matrix.submatrix_submatrix, Function.comp_def, idx] using h1.symm
  rw [hreindex]
  let d : Fin s.card → ℝ := fun k => 1 / cos (angle m (idx k))
  let x : Fin s.card → ℝ := fun k => tan (angle m (idx k))
  have hsub : (G m).submatrix idx idx =
      Matrix.diagonal d * cauchyMat x * Matrix.diagonal d := by
    ext k l
    simp only [Matrix.submatrix_apply, G, cauchyMat, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.of_apply, d, x]
    exact inv_sin_add_eq (ne_of_gt (cos_angle_pos hm (idx k)))
      (ne_of_gt (cos_angle_pos hm (idx l))) (ne_of_gt (sin_angle_add_pos hm (idx k) (idx l)))
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      det_cauchyMat (fun k => tan_angle_pos hm (idx k))]
  have hdiag_part :
      (∏ k : Fin s.card, d k) * (∏ k : Fin s.card, 1 / (2 * x k)) * (∏ k : Fin s.card, d k) =
        ∏ i : s, 1 / sin (2 * angle m i.val) := by
    have h1 : (∏ k : Fin s.card, d k) * (∏ k : Fin s.card, 1 / (2 * x k)) *
        (∏ k : Fin s.card, d k) = ∏ k : Fin s.card, (d k) ^ 2 * (1 / (2 * x k)) := by
      have : (∏ k : Fin s.card, d k) * (∏ k : Fin s.card, d k) =
          ∏ k : Fin s.card, (d k) ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ => (sq _).symm
      calc (∏ k : Fin s.card, d k) * (∏ k : Fin s.card, 1 / (2 * x k)) * (∏ k : Fin s.card, d k)
          = ((∏ k : Fin s.card, d k) * (∏ k : Fin s.card, d k)) *
              (∏ k : Fin s.card, 1 / (2 * x k)) := by ring
        _ = (∏ k : Fin s.card, (d k) ^ 2) * (∏ k : Fin s.card, 1 / (2 * x k)) := by rw [this]
        _ = ∏ k : Fin s.card, (d k) ^ 2 * (1 / (2 * x k)) := (Finset.prod_mul_distrib).symm
    rw [h1]
    refine Fintype.prod_equiv e.toEquiv _ _ fun k => ?_
    exact (inv_sin_two_mul_eq (ne_of_gt (cos_angle_pos hm (idx k)))
      (ne_of_gt (sin_angle_pos hm (idx k)))).symm
  have hoff_part :
      (∏ k : Fin s.card, ∏ l : Fin s.card,
        if k < l then ((x l - x k) / (x k + x l)) ^ 2 else 1) =
      ∏ i : s, ∏ j : s,
        if i < j then
          (sin (angle m j.val - angle m i.val) / sin (angle m i.val + angle m j.val)) ^ 2
        else 1 := by
    refine Fintype.prod_equiv e.toEquiv _ _ fun k => ?_
    refine Fintype.prod_equiv e.toEquiv _ _ fun l => ?_
    have hlt : k < l ↔ e.toEquiv k < e.toEquiv l := e.lt_iff_lt.symm
    by_cases hkl : k < l
    · rw [if_pos hkl, if_pos (hlt.mp hkl)]
      congr 1
      exact tan_ratio_eq_sin_ratio (ne_of_gt (cos_angle_pos hm (idx k)))
        (ne_of_gt (cos_angle_pos hm (idx l))) (ne_of_gt (sin_angle_add_pos hm (idx k) (idx l)))
    · rw [if_neg hkl, if_neg (mt hlt.mpr hkl)]
  unfold weight
  calc (∏ k : Fin s.card, d k) *
          ((∏ k : Fin s.card, 1 / (2 * x k)) *
            ∏ k : Fin s.card, ∏ l : Fin s.card,
              if k < l then ((x l - x k) / (x k + x l)) ^ 2 else 1) *
          (∏ k : Fin s.card, d k)
      = ((∏ k : Fin s.card, d k) * (∏ k : Fin s.card, 1 / (2 * x k)) * (∏ k : Fin s.card, d k)) *
          (∏ k : Fin s.card, ∏ l : Fin s.card,
            if k < l then ((x l - x k) / (x k + x l)) ^ 2 else 1) := by ring
    _ = (∏ i : s, 1 / sin (2 * angle m i.val)) *
          ∏ i : s, ∏ j : s,
            if i < j then
              (sin (angle m j.val - angle m i.val) / sin (angle m i.val + angle m j.val)) ^ 2
            else 1 := by rw [hdiag_part, hoff_part]

private lemma det_G_eq_weight_univ {m : ℕ} (hm : 0 < m) :
    (G m).det = weight (Finset.univ : Finset (Fin m)) := by
  rw [← det_submatrix_G_eq_weight hm Finset.univ]
  let e : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Matrix.det_submatrix_equiv_self e (G m)).symm

end MatrixGProperties

section PrincipalMinorExpansion

/-- Principal minor expansion of `det (1 - X • A)` in `Polynomial ℝ`. -/
private lemma det_one_sub_X_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (1 - (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C :
      Matrix (Fin m) (Fin m) (Polynomial ℝ)).det =
      ∑ s : Finset (Fin m),
        (-Polynomial.X) ^ s.card *
          Polynomial.C ((A.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det) := by
  rw [Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin m),
      (∏ i : Fin m, (1 - (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C :
        Matrix (Fin m) (Fin m) (Polynomial ℝ)) (σ i) i) =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        ((-Polynomial.X) ^ s.card * (∏ i ∈ s, Polynomial.C (A (σ i) i))) *
          (∏ i ∈ Finset.univ \ s, if σ i = i then (1 : Polynomial ℝ) else 0) := by
    intro σ
    have hentry : ∀ i : Fin m,
        (1 - (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C :
          Matrix (Fin m) (Fin m) (Polynomial ℝ)) (σ i) i =
        (-Polynomial.X * Polynomial.C (A (σ i) i)) +
          (if σ i = i then (1 : Polynomial ℝ) else 0) := by
      intro i
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      ring
    simp_rw [hentry]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hprod, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hfix : ∀ σ : Equiv.Perm (Fin m),
      (∏ i ∈ Finset.univ \ s, if σ i = i then (1 : Polynomial ℝ) else 0) =
        if ∀ i : Fin m, i ∉ s → σ i = i then (1 : Polynomial ℝ) else 0 := by
    intro σ
    by_cases h : ∀ i : Fin m, i ∉ s → σ i = i
    · rw [if_pos h]
      refine Finset.prod_eq_one fun i hi => ?_
      have hins : i ∉ s := (Finset.mem_sdiff.mp hi).2
      rw [if_pos (h i hins)]
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨i, hins, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hins⟩) ?_
      rw [if_neg hne]
  simp_rw [hfix]
  have hpull :
      (∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ) *
          ((-Polynomial.X) ^ s.card * (∏ i ∈ s, Polynomial.C (A (σ i) i)) *
            if ∀ i : Fin m, i ∉ s → σ i = i then (1 : Polynomial ℝ) else 0)) =
      (-Polynomial.X) ^ s.card *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => ∀ i, i ∉ s → σ i = i),
          ((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ) * (∏ i ∈ s, Polynomial.C (A (σ i) i)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  rw [hpull]
  congr 1
  rw [Matrix.det_apply, map_sum]
  symm
  refine Finset.sum_nbij (fun τ : Equiv.Perm s => Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_
  · intro τ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem τ hi⟩
  · intro τ₁ _ τ₂ _ h
    exact Equiv.Perm.ofSubtype_injective h
  · intro σ hσ
    rw [Finset.mem_coe, Finset.mem_filter] at hσ
    have hmem : ∀ i : Fin m, σ i ∈ s ↔ i ∈ s := by
      intro i
      constructor
      · intro hsi
        by_contra hi
        rw [hσ.2 i hi] at hsi
        exact hi hsi
      · intro hi
        by_contra hsi
        have hfix_si : σ (σ i) = σ i := hσ.2 (σ i) hsi
        have heq : σ i = i := σ.injective hfix_si
        rw [heq] at hsi
        exact hsi hi
    refine ⟨σ.subtypePerm hmem, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext i
    by_cases hi : i ∈ s
    · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, hσ.2 i hi]
  · intro τ _
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod,
        Equiv.Perm.sign_ofSubtype]
    congr 1
    rw [← Finset.prod_coe_sort s (fun i => Polynomial.C (A (Equiv.Perm.ofSubtype τ i) i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Equiv.Perm.ofSubtype_apply_coe]

private lemma Q_eq_det_poly {m : ℕ} (hm : 0 < m) :
    Q m = ((1 - (Polynomial.X : Polynomial ℝ) • (G m).map Polynomial.C :
      Matrix (Fin m) (Fin m) (Polynomial ℝ)).det : PowerSeries ℝ) := by
  ext j
  rw [Polynomial.coeff_coe, det_one_sub_X_smul, Polynomial.finsetSum_coeff]
  have hterm : ∀ s : Finset (Fin m),
      Polynomial.coeff ((-Polynomial.X) ^ s.card *
        Polynomial.C (((G m).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det)) j =
      if s.card = j then (-1 : ℝ) ^ j * weight s else 0 := by
    intro s
    rw [det_submatrix_G_eq_weight hm s]
    have hneg : (-Polynomial.X : Polynomial ℝ) ^ s.card =
        Polynomial.C ((-1 : ℝ) ^ s.card) * Polynomial.X ^ s.card := by
      rw [neg_eq_neg_one_mul, mul_pow, ← map_one Polynomial.C, ← map_neg Polynomial.C,
          ← map_pow Polynomial.C]
    rw [hneg, mul_right_comm, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases h : s.card = j
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hfilt : (Finset.univ : Finset (Finset (Fin m))).filter (fun s => s.card = j) =
      (Finset.univ : Finset (Fin m)).powersetCard j := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  simp [Q]

end PrincipalMinorExpansion

section SpectralAndLogDeriv

private lemma G_eq_spectral (m : ℕ) :
    G m =
      (G_isHermitian m).eigenvectorUnitary.val *
      Matrix.diagonal (G_isHermitian m).eigenvalues *
      star (G_isHermitian m).eigenvectorUnitary.val := by
  have h := (G_isHermitian m).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Function.comp_def] using h

private lemma trace_G_pow (m k : ℕ) :
    ((G m) ^ (k + 1)).trace = ∑ i : Fin m, ((G_isHermitian m).eigenvalues i) ^ (k + 1) := by
  have hspec := (G_isHermitian m).spectral_theorem
  have hpow : (G m) ^ (k + 1) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ)
        (G_isHermitian m).eigenvectorUnitary
        ((Matrix.diagonal (RCLike.ofReal ∘ (G_isHermitian m).eigenvalues)) ^ (k + 1)) := by
    conv_lhs => rw [hspec]
    exact (map_pow _ _ _).symm
  rw [hpow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp

private lemma Q_eq_prod_eigenvalues {m : ℕ} (hm : 0 < m) :
    Q m = ∏ i : Fin m, (1 - PowerSeries.C ((G_isHermitian m).eigenvalues i) * PowerSeries.X) := by
  rw [Q_eq_det_poly hm]
  set U : Matrix (Fin m) (Fin m) ℝ := (G_isHermitian m).eigenvectorUnitary.val
  set lam : Fin m → ℝ := (G_isHermitian m).eigenvalues
  let UC : Matrix (Fin m) (Fin m) (Polynomial ℝ) := U.map Polynomial.C
  let UstarC : Matrix (Fin m) (Fin m) (Polynomial ℝ) := (star U).map Polynomial.C
  have hUUstar : UC * UstarC = 1 := by
    have h1 : U * star U = 1 := Unitary.coe_mul_star_self (G_isHermitian m).eigenvectorUnitary
    have h2 : (U * star U).map Polynomial.C = UC * UstarC := Matrix.map_mul
    rw [← h2, h1, Matrix.map_one Polynomial.C (map_zero _) (map_one _)]
  have hmat :
      (1 - (Polynomial.X : Polynomial ℝ) • (G m).map Polynomial.C :
        Matrix (Fin m) (Fin m) (Polynomial ℝ)) =
      UC * Matrix.diagonal (fun i => 1 - Polynomial.C (lam i) * Polynomial.X) * UstarC := by
    have hG : (G m).map Polynomial.C = UC * Matrix.diagonal (fun i => Polynomial.C (lam i)) * UstarC := by
      conv_lhs => rw [G_eq_spectral m]
      rw [Matrix.map_mul, Matrix.map_mul]
      congr 2
      apply Matrix.ext
      intro i j
      by_cases hij : i = j
      · subst hij; simp [lam]
      · simp [hij]
    have hdiag :
        Matrix.diagonal (fun i : Fin m => 1 - Polynomial.C (lam i) * Polynomial.X) =
        (1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) -
          (Polynomial.X : Polynomial ℝ) • Matrix.diagonal (fun i : Fin m => Polynomial.C (lam i)) := by
      apply Matrix.ext
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.smul_apply, smul_eq_mul]
        ring
      · simp [hij]
    rw [hG, hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUstar,
        Matrix.mul_smul, Matrix.smul_mul]
  have hdet :
      (1 - (Polynomial.X : Polynomial ℝ) • (G m).map Polynomial.C :
        Matrix (Fin m) (Fin m) (Polynomial ℝ)).det =
      ∏ i : Fin m, (1 - Polynomial.C (lam i) * Polynomial.X) := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hdetU : UC.det * UstarC.det = 1 := by
      rw [← Matrix.det_mul, hUUstar, Matrix.det_one]
    calc UC.det * (∏ i : Fin m, (1 - Polynomial.C (lam i) * Polynomial.X)) * UstarC.det
        = (UC.det * UstarC.det) * (∏ i : Fin m, (1 - Polynomial.C (lam i) * Polynomial.X)) := by ring
      _ = ∏ i : Fin m, (1 - Polynomial.C (lam i) * Polynomial.X) := by rw [hdetU, one_mul]
  rw [hdet]
  change Polynomial.coeToPowerSeries.ringHom (∏ i : Fin m, (1 - Polynomial.C (lam i) * Polynomial.X)) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- Logarithmic derivative of a finite product of power series with nonzero constant terms. -/
private lemma logDeriv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℝ) (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0) :
    PowerSeries.derivative ℝ (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ =
      ∑ i ∈ s, PowerSeries.derivative ℝ (f i) * (f i)⁻¹ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    have hfa : PowerSeries.constantCoeff (f a) ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hp : PowerSeries.constantCoeff (∏ i ∈ s, f i) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert has, Finset.sum_insert has, Derivation.leibniz,
        PowerSeries.mul_inv_rev]
    simp only [smul_eq_mul]
    have hcancel_a : f a * (f a)⁻¹ = 1 := PowerSeries.mul_inv_cancel (f a) hfa
    have hcancel_p : (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel (∏ i ∈ s, f i) hp
    rw [add_mul]
    have h1 : f a * PowerSeries.derivative ℝ (∏ i ∈ s, f i) *
        ((∏ i ∈ s, f i)⁻¹ * (f a)⁻¹) =
        PowerSeries.derivative ℝ (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ := by
      calc f a * PowerSeries.derivative ℝ (∏ i ∈ s, f i) * ((∏ i ∈ s, f i)⁻¹ * (f a)⁻¹)
          = (f a * (f a)⁻¹) * (PowerSeries.derivative ℝ (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹) := by ring
        _ = PowerSeries.derivative ℝ (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ := by rw [hcancel_a, one_mul]
    have h2 : (∏ i ∈ s, f i) * PowerSeries.derivative ℝ (f a) *
        ((∏ i ∈ s, f i)⁻¹ * (f a)⁻¹) =
        PowerSeries.derivative ℝ (f a) * (f a)⁻¹ := by
      calc (∏ i ∈ s, f i) * PowerSeries.derivative ℝ (f a) * ((∏ i ∈ s, f i)⁻¹ * (f a)⁻¹)
          = ((∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹) * (PowerSeries.derivative ℝ (f a) * (f a)⁻¹) := by ring
        _ = PowerSeries.derivative ℝ (f a) * (f a)⁻¹ := by rw [hcancel_p, one_mul]
    rw [h1, h2, ih hfs, add_comm]

private lemma inv_one_sub_C_mul_X (r : ℝ) :
    (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℝ)⁻¹ =
      PowerSeries.mk (fun k => r ^ k) := by
  have hne : PowerSeries.constantCoeff (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℝ) ≠ 0 := by
    simp
  rw [PowerSeries.inv_eq_iff_mul_eq_one hne]
  ext k
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
    have hmul : PowerSeries.coeff (k + 1)
        (PowerSeries.mk (fun n => r ^ n) * (PowerSeries.C r * PowerSeries.X)) =
        r * r ^ k := by
      rw [← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
          PowerSeries.coeff_mk, mul_comm]
    rw [hmul, PowerSeries.coeff_mk, pow_succ', sub_self]

private lemma coeff_logDeriv_one_sub_C_mul_X (r : ℝ) (k : ℕ) :
    PowerSeries.coeff k
      (PowerSeries.derivative ℝ (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℝ) *
        (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℝ)⁻¹) = -(r ^ (k + 1)) := by
  rw [inv_one_sub_C_mul_X]
  have hd : PowerSeries.derivative ℝ (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℝ) =
      -PowerSeries.C r := by
    rw [map_sub, PowerSeries.derivative_one, Derivation.leibniz, PowerSeries.derivative_C,
        PowerSeries.derivative_X]
    simp
  rw [hd, neg_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, pow_succ']

private lemma trace_G_pow_eq_neg_coeff_logDeriv {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ((G m) ^ (k + 1)).trace =
      -PowerSeries.coeff k (PowerSeries.derivative ℝ (Q m) * (Q m)⁻¹) := by
  rw [trace_G_pow, Q_eq_prod_eigenvalues hm, logDeriv_prod]
  · rw [map_sum]
    simp_rw [coeff_logDeriv_one_sub_C_mul_X]
    simp
  · intro i _
    simp

open scoped Matrix.Norms.L2Operator in
private lemma trace_cfc_log_G {m : ℕ} (hm : 0 < m) :
    (CFC.log (G m)).trace = Real.log (weight (Finset.univ : Finset (Fin m))) := by
  have hH : (G m).IsHermitian := G_isHermitian m
  have hPD : (G m).PosDef := G_posDef hm
  have htr : (CFC.log (G m)).trace = ∑ i : Fin m, Real.log (hH.eigenvalues i) := by
    rw [CFC.log, hH.cfc_eq Real.log, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
        Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
    simp
  rw [htr, ← det_G_eq_weight_univ hm, hH.det_eq_prod_eigenvalues, Real.log_prod]
  · simp
  · intro i _
    simpa using ne_of_gt (hPD.eigenvalues_pos i)

end SpectralAndLogDeriv

end MO293159Proof

open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_293159.main := by
  intro m hm
  refine ⟨MO293159Proof.G_posDef hm, ?_,
    fun k => MO293159Proof.trace_G_pow_eq_neg_coeff_logDeriv hm k,
    MO293159Proof.trace_cfc_log_G hm⟩
  simp [Matrix.trace_one]
