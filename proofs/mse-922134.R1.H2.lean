import OMAReductions.R_mse_922134_R1

/-!
# Proof of `mse-922134.R1.H2`

Proves the two Gamma-index asymptotic limits for `scale n = (n + 2) / log (n + 2)` and
`index x = ⌊log (Γ x)⌋₊`:
1. `Tendsto index atTop atTop`,
2. `Tendsto (fun x : ℝ => scale (index x) / x) atTop (𝓝 1)`.

## Proof Method
- For `x ≥ 3` with `m = ⌊x⌋₊ ≥ 3`, monotonicity of `Real.Gamma` on `[2, ∞)`
  (`Real.Gamma_strictMonoOn_Ici`) and `Real.Gamma_nat_eq_factorial` give the exact sandwich
  `log ((m - 1)!) ≤ log (Γ x) ≤ log (m!)`, handling both `x = m` and non-integer `x`.
- Elementary bounds `k * log k - k ≤ log (k!)` (by induction from `log u ≤ u - 1`) and
  `log (m!) ≤ m * log m` (`Nat.factorial_le_pow`) yield `log (Γ x) / (x * log x) → 1` by squeezing
  via `m / x → 1`, `(m - 1) / x → 1`, and `log u(x) / log x → 1`.
- Consequently `log (Γ x) → ∞`, giving `index x → ∞` and `q x / (x * log x) → 1` for
  `q x = (index x : ℝ) + 2`.
- Writing `r x = q x / (x * log x) → 1`, on the tail `x > exp 1` we have
  `log (q x) / log x = 1 + log (log x) / log x + log (r x) / log x → 1` (using `log t / t → 0`
  via `log t = 2 log √t ≤ 2 √t`), and `scale (index x) / x = r x / (log (q x) / log x) → 1`.

## Scope & Attribution
- Proves only the real Gamma-index step `H2`; the zeta-zero ordinate density step `H1` and the
  full MSE 922134 conjecture remain separate/open.
- Source problem: `https://math.stackexchange.com/questions/922134`.
- Original statement `mse-922134`: `@Dugongue`.
- Registered reduction `mse-922134.R1` and proof outline: PR `#175726`.
- Formal proof of `mse-922134.R1.H2`: `@bdolan02`.
-/

namespace MSE_922134_R1_H2

open Filter Topology

private lemma log_factorial_ge (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) ≤ Real.log (k.factorial : ℝ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      have hkp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk1p : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hlog_step : ((k + 1 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [← Real.log_div (ne_of_gt hk1p) (ne_of_gt hkp)]
        have hle := Real.log_le_sub_one_of_pos (div_pos hk1p hkp)
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hkp)
        have hsimp : ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = 1 := by
          push_cast
          field_simp [ne_of_gt hkp]
          ring
        linarith
      have hfac : Real.log (((k + 2).factorial : ℕ) : ℝ) =
          Real.log ((k + 2 : ℕ) : ℝ) + Real.log (((k + 1).factorial : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul,
            Real.log_mul (ne_of_gt hk1p) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      change ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) ≤
        Real.log (((k + 2).factorial : ℕ) : ℝ)
      have hexp : ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) =
          (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) +
          (((k + 1 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) - 1) +
          Real.log ((k + 2 : ℕ) : ℝ) := by
        linear_combination hcast * Real.log ((k + 2 : ℕ) : ℝ) - hcast
      rw [hfac, hexp]
      linarith

private lemma log_factorial_le (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by
  have hle : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
    exact_mod_cast Nat.factorial_le_pow m
  have hpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h := Real.log_le_log hpos hle
  rwa [Real.log_pow] at h

private lemma log_Gamma_sandwich {x : ℝ} (hx : 3 ≤ x) :
    Real.log (((⌊x⌋₊ - 1).factorial : ℕ) : ℝ) ≤ Real.log (Real.Gamma x) ∧
    Real.log (Real.Gamma x) ≤ Real.log ((⌊x⌋₊.factorial : ℕ) : ℝ) := by
  set m := ⌊x⌋₊ with hm_def
  have hm3 : 3 ≤ m := Nat.le_floor (by linarith : (3 : ℝ) ≤ x)
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_le_m1 : x ≤ ((m + 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    push_cast
    linarith
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have hx_ge2 : (2 : ℝ) ≤ x := by linarith
  have hm1_ge2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by linarith
  have hmono : MonotoneOn Real.Gamma (Set.Ici 2) := Real.Gamma_strictMonoOn_Ici.monotoneOn
  have hlo : Real.Gamma (m : ℝ) ≤ Real.Gamma x := hmono hm_ge2 hx_ge2 hm_le_x
  have hhi : Real.Gamma x ≤ Real.Gamma ((m + 1 : ℕ) : ℝ) := hmono hx_ge2 hm1_ge2 hx_le_m1
  have hGm : Real.Gamma (m : ℝ) = (((m - 1).factorial : ℕ) : ℝ) := by
    have heq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast
      ring
    rw [heq, Real.Gamma_nat_eq_factorial]
  have hGm1 : Real.Gamma ((m + 1 : ℕ) : ℝ) = ((m.factorial : ℕ) : ℝ) := by
    push_cast
    exact Real.Gamma_nat_eq_factorial m
  rw [hGm] at hlo
  rw [hGm1] at hhi
  have hfac_pos : (0 : ℝ) < (((m - 1).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hGx_pos : 0 < Real.Gamma x := lt_of_lt_of_le hfac_pos hlo
  exact ⟨Real.log_le_log hfac_pos hlo, Real.log_le_log hGx_pos hhi⟩

private lemma tendsto_floor_div_self :
    Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
  have hlo : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hlt := Nat.lt_floor_add_one x
    have hx0 : 0 < x := by linarith
    rw [le_div_iff₀ hx0]
    have h1 : (1 - 1 / x) * x = x - 1 := by field_simp [ne_of_gt hx0]
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hle := Nat.floor_le (by linarith : 0 ≤ x)
    have hx0 : 0 < x := by linarith
    rw [div_le_iff₀ hx0]
    linarith

private lemma tendsto_floor_pred_div_self :
    Tendsto (fun x : ℝ => ((⌊x⌋₊ - 1 : ℕ) : ℝ) / x) atTop (𝓝 1) := by
  have hsub : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x - 1 / x) atTop (𝓝 (1 - 0)) :=
    tendsto_floor_div_self.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hm1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx : ((1 : ℕ) : ℝ) ≤ x)
  rw [Nat.cast_sub hm1, Nat.cast_one, sub_div]

private lemma tendsto_log_ratio_of_div_one {u : ℝ → ℝ}
    (hu : Tendsto (fun x : ℝ => u x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => Real.log (u x) / Real.log x) atTop (𝓝 1) := by
  have hlog_u_div : Tendsto (fun x : ℝ => Real.log (u x / x)) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hu
  rw [Real.log_one] at hlog_u_div
  have hquot : Tendsto (fun x : ℝ => Real.log (u x / x) / Real.log x) atTop (𝓝 0) :=
    hlog_u_div.div_atTop Real.tendsto_log_atTop
  have hsum : Tendsto (fun x : ℝ => 1 + Real.log (u x / x) / Real.log x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hquot
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  have hpos_ratio : ∀ᶠ x in atTop, 0 < u x / x :=
    hu.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hpos_ratio] with x hx hrat
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have hu_eq : u x = x * (u x / x) := by field_simp [ne_of_gt hx0]
  conv_rhs => rw [hu_eq]
  rw [Real.log_mul (ne_of_gt hx0) (ne_of_gt hrat), add_div, div_self hlogx]

private lemma tendsto_log_Gamma_div_xlogx :
    Tendsto (fun x : ℝ => Real.log (Real.Gamma x) / (x * Real.log x)) atTop (𝓝 1) := by
  have hlog_m : Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) :=
    tendsto_log_ratio_of_div_one tendsto_floor_div_self
  have hlog_mp : Tendsto (fun x : ℝ => Real.log ((⌊x⌋₊ - 1 : ℕ) : ℝ) / Real.log x) atTop (𝓝 1) :=
    tendsto_log_ratio_of_div_one tendsto_floor_pred_div_self
  have hlo_lim : Tendsto (fun x : ℝ =>
      (((⌊x⌋₊ - 1 : ℕ) : ℝ) / x) * (Real.log ((⌊x⌋₊ - 1 : ℕ) : ℝ) / Real.log x) -
      (((⌊x⌋₊ - 1 : ℕ) : ℝ) / x) / Real.log x) atTop (𝓝 (1 * 1 - 0)) :=
    (tendsto_floor_pred_div_self.mul hlog_mp).sub
      (tendsto_floor_pred_div_self.div_atTop Real.tendsto_log_atTop)
  rw [mul_one, sub_zero] at hlo_lim
  have hhi_lim : Tendsto (fun x : ℝ =>
      ((⌊x⌋₊ : ℝ) / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x)) atTop (𝓝 (1 * 1)) :=
    tendsto_floor_div_self.mul hlog_m
  rw [mul_one] at hhi_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hsand := (log_Gamma_sandwich hx).1
    have hm3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by linarith : (3 : ℝ) ≤ x)
    have hfac_lb := log_factorial_ge (⌊x⌋₊ - 1) (by omega)
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hden : 0 < x * Real.log x := mul_pos hxpos hlogpos
    have hcomb : ((⌊x⌋₊ - 1 : ℕ) : ℝ) * Real.log ((⌊x⌋₊ - 1 : ℕ) : ℝ) - ((⌊x⌋₊ - 1 : ℕ) : ℝ) ≤
        Real.log (Real.Gamma x) := le_trans hfac_lb hsand
    have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hden)
    have heq : (((⌊x⌋₊ - 1 : ℕ) : ℝ) * Real.log ((⌊x⌋₊ - 1 : ℕ) : ℝ) - ((⌊x⌋₊ - 1 : ℕ) : ℝ)) /
        (x * Real.log x) =
        (((⌊x⌋₊ - 1 : ℕ) : ℝ) / x) * (Real.log ((⌊x⌋₊ - 1 : ℕ) : ℝ) / Real.log x) -
        (((⌊x⌋₊ - 1 : ℕ) : ℝ) / x) / Real.log x := by
      field_simp [ne_of_gt hxpos, ne_of_gt hlogpos]
    linarith
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hsand := (log_Gamma_sandwich hx).2
    have hm3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by linarith : (3 : ℝ) ≤ x)
    have hfac_ub := log_factorial_le ⌊x⌋₊
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hden : 0 < x * Real.log x := mul_pos hxpos hlogpos
    have hcomb : Real.log (Real.Gamma x) ≤ (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) :=
      le_trans hsand hfac_ub
    have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hden)
    have heq : ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) / (x * Real.log x) =
        ((⌊x⌋₊ : ℝ) / x) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x) := by
      field_simp [ne_of_gt hxpos, ne_of_gt hlogpos]
    linarith

private lemma tendsto_log_div_self_zero :
    Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun t : ℝ => Real.sqrt t) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max b 0 ^ 2, fun t ht => ?_⟩
    have h1 : max b 0 ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt ht
    exact le_trans (le_max_left b 0) h1
  have hub : Tendsto (fun t : ℝ => (2 : ℝ) / Real.sqrt t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_nonneg (Real.log_nonneg ht) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hlog_sq : Real.log t = 2 * Real.log (Real.sqrt t) := by
      conv_lhs => rw [← Real.sq_sqrt (le_of_lt ht0)]
      rw [Real.log_pow, Nat.cast_ofNat]
    have hle : Real.log (Real.sqrt t) ≤ Real.sqrt t := by
      have := Real.log_le_sub_one_of_pos hs0
      linarith
    have hnum : Real.log t ≤ 2 * Real.sqrt t := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt ht0)
    have hsimp : 2 * Real.sqrt t / t = 2 / Real.sqrt t := by
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht0)
      field_simp [ne_of_gt hs0, ne_of_gt ht0]
      linarith
    linarith

private theorem solve_H2 : OMA.R_mse_922134_R1.H2 := by
  dsimp only [OMA.R_mse_922134_R1.H2]
  set scale := fun n : ℕ => ((n : ℝ) + 2) / Real.log ((n : ℝ) + 2)
  set index := fun x : ℝ => ⌊Real.log (Real.Gamma x)⌋₊
  have hxlogx : Tendsto (fun x : ℝ => x * Real.log x) atTop atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ tendsto_id Real.tendsto_log_atTop
  have hlogG_top : Tendsto (fun x : ℝ => Real.log (Real.Gamma x)) atTop atTop := by
    have hprod : Tendsto (fun x : ℝ =>
        (Real.log (Real.Gamma x) / (x * Real.log x)) * (x * Real.log x)) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop zero_lt_one tendsto_log_Gamma_div_xlogx hxlogx
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hden : x * Real.log x ≠ 0 := ne_of_gt (mul_pos (by linarith) (Real.log_pos hx))
    exact div_mul_cancel₀ _ hden
  have hindex_top : Tendsto index atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hlogG_top (N : ℝ)
    exact ⟨M, fun x hx => Nat.le_floor (hM x hx)⟩
  refine ⟨hindex_top, ?_⟩
  set q : ℝ → ℝ := fun x => (index x : ℝ) + 2
  set r : ℝ → ℝ := fun x => q x / (x * Real.log x)
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hlo : Tendsto (fun x : ℝ =>
        Real.log (Real.Gamma x) / (x * Real.log x) + 1 / (x * Real.log x)) atTop (𝓝 (1 + 0)) :=
      tendsto_log_Gamma_div_xlogx.add (tendsto_const_nhds.div_atTop hxlogx)
    have hhi : Tendsto (fun x : ℝ =>
        Real.log (Real.Gamma x) / (x * Real.log x) + 2 / (x * Real.log x)) atTop (𝓝 (1 + 0)) :=
      tendsto_log_Gamma_div_xlogx.add (tendsto_const_nhds.div_atTop hxlogx)
    rw [add_zero] at hlo hhi
    have hlogG_nn : ∀ᶠ x in atTop, 0 ≤ Real.log (Real.Gamma x) :=
      hlogG_top.eventually (eventually_ge_atTop (0 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hlogG_nn] with x hx _
      have hden : 0 < x * Real.log x := mul_pos (by linarith) (Real.log_pos hx)
      have hlt : Real.log (Real.Gamma x) - 1 < (index x : ℝ) := Nat.sub_one_lt_floor _
      have hnum : Real.log (Real.Gamma x) + 1 ≤ q x := by dsimp [q]; linarith
      have := div_le_div_of_nonneg_right hnum (le_of_lt hden)
      rw [add_div] at this
      exact this
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hlogG_nn] with x hx hnn
      have hden : 0 < x * Real.log x := mul_pos (by linarith) (Real.log_pos hx)
      have hle : (index x : ℝ) ≤ Real.log (Real.Gamma x) := Nat.floor_le hnn
      have hnum : q x ≤ Real.log (Real.Gamma x) + 2 := by dsimp [q]; linarith
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hden)
      dsimp [r]
      linarith [add_div (Real.log (Real.Gamma x)) 2 (x * Real.log x)]
  have hlogq_ratio : Tendsto (fun x : ℝ => Real.log (q x) / Real.log x) atTop (𝓝 1) := by
    have hloglog : Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
      tendsto_log_div_self_zero.comp Real.tendsto_log_atTop
    have hlogr : Tendsto (fun x : ℝ => Real.log (r x)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hr_lim
    rw [Real.log_one] at hlogr
    have hlogr_div : Tendsto (fun x : ℝ => Real.log (r x) / Real.log x) atTop (𝓝 0) :=
      hlogr.div_atTop Real.tendsto_log_atTop
    have hsum : Tendsto (fun x : ℝ =>
        1 + Real.log (Real.log x) / Real.log x + Real.log (r x) / Real.log x)
        atTop (𝓝 (1 + 0 + 0)) :=
      (tendsto_const_nhds.add hloglog).add hlogr_div
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
    have hx1 : 1 < x := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hx
    have hx0 : 0 < x := by linarith
    have hlogx1 : 1 < Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hx
    have hlogx0 : 0 < Real.log x := by linarith
    have hq0 : 0 < q x := by
      have : (0 : ℝ) ≤ (index x : ℝ) := Nat.cast_nonneg _
      dsimp [q]; linarith
    have hr0 : 0 < r x := div_pos hq0 (mul_pos hx0 hlogx0)
    have hq_eq : q x = r x * (x * Real.log x) := by
      dsimp [r]
      field_simp [ne_of_gt hx0, ne_of_gt hlogx0]
    have hlogq : Real.log (q x) = Real.log (r x) + Real.log x + Real.log (Real.log x) := by
      rw [hq_eq, Real.log_mul (ne_of_gt hr0) (ne_of_gt (mul_pos hx0 hlogx0)),
          Real.log_mul (ne_of_gt hx0) (ne_of_gt hlogx0)]
      ring
    rw [hlogq]
    field_simp [ne_of_gt hlogx0]
    ring
  have hquot : Tendsto (fun x : ℝ => r x / (Real.log (q x) / Real.log x)) atTop (𝓝 (1 / 1)) :=
    hr_lim.div hlogq_ratio one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hlogx0 : 0 < Real.log x := Real.log_pos hx
  have hq_gt1 : 1 < q x := by
    have : (0 : ℝ) ≤ (index x : ℝ) := Nat.cast_nonneg _
    dsimp [q]; linarith
  have hlogq0 : 0 < Real.log (q x) := Real.log_pos hq_gt1
  dsimp [scale, r, q, index]
  field_simp [ne_of_gt hx0, ne_of_gt hlogx0, ne_of_gt hlogq0]

end MSE_922134_R1_H2

theorem OMA.solution : OMA.R_mse_922134_R1.H2 := MSE_922134_R1_H2.solve_H2
