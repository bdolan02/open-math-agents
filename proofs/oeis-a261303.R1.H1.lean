import OMAReductions.R_oeis_a261303_R1

-- Step oeis-a261303.R1.H1: hypothesis H1 of reduction oeis-a261303.R1
-- Credit: @bdolan02
-- Reduction oeis-a261303.R1 by @goldjoshua81-dev; root statement by @jarrettbranch
-- (OEIS A261303: a(1) = 1, a(n + 1) = |a(n) - gcd(a(n), 3n + 2)|).
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 3000 → a n = 0 → (3 * n + 2).Prime

namespace OMA.P_oeis_a261303_R1_H1

open OMA.S_oeis_a261303 (a)

/-- Natural-number form of the A261303 recurrence for `n ≥ 1`. -/
private theorem a_succ_of_pos {n : ℕ} (hn : 0 < n) :
    a (n + 1) = if a n = 0 then 3 * n + 2 else a n - Nat.gcd (a n) (3 * n + 2) := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  change (if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (3 * n + 2) : ℤ))) = _
  rw [if_neg hne]
  by_cases hx : a n = 0
  · rw [if_pos hx, hx]
    simp only [Nat.gcd_zero_left]
    omega
  · rw [if_neg hx]
    have hle : Nat.gcd (a n) (3 * n + 2) ≤ a n :=
      Nat.gcd_le_left (3 * n + 2) (Nat.pos_of_ne_zero hx)
    have hsub : ((a n : ℤ) - (Nat.gcd (a n) (3 * n + 2) : ℤ)) =
        ((a n - Nat.gcd (a n) (3 * n + 2) : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_natCast]

private theorem a_three : a 3 = 8 := by
  have h1 : a 1 = 1 := rfl
  have h2 : a 2 = 0 := by
    rw [a_succ_of_pos (by decide : 0 < 1), h1]
    simp [Nat.gcd_one_left]
  rw [a_succ_of_pos (by decide : 0 < 2), h2]
  norm_num

private theorem gcd_eq_gcd_add_three_mul (x m : ℕ) :
    Nat.gcd x m = Nat.gcd x (m + 3 * x) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left x m)
      (Nat.dvd_add (Nat.gcd_dvd_right x m) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x m) 3))
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left x (m + 3 * x)) ?_
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x (m + 3 * x)) 3)).mp
      (Nat.gcd_dvd_right x (m + 3 * x))

/-- Along any unit-step descent `a(n₀ + j) = x₀ - j`, the quantity `S = 3x + 3n + 2` is invariant,
so whenever `S` is prime and `L ≤ x₀`, every step `j < L` has `gcd(x₀ - j, 3(n₀ + j) + 2) = 1`. -/
private theorem descent_prime {n₀ x₀ L : ℕ} (hn₀ : 0 < n₀) (ha₀ : a n₀ = x₀)
    (hL : L ≤ x₀) (hp : (3 * x₀ + 3 * n₀ + 2).Prime) :
    ∀ j ≤ L, a (n₀ + j) = x₀ - j := by
  intro j hj
  induction j with
  | zero => simpa using ha₀
  | succ j ih =>
    have haj : a (n₀ + j) = x₀ - j := ih (by omega)
    have hpos : 0 < x₀ - j := by omega
    have hlt : x₀ - j < 3 * x₀ + 3 * n₀ + 2 := by omega
    have hcop : Nat.Coprime (x₀ - j) (3 * x₀ + 3 * n₀ + 2) :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
    have hgcd : Nat.gcd (x₀ - j) (3 * (n₀ + j) + 2) = 1 := by
      have hS : (3 * (n₀ + j) + 2) + 3 * (x₀ - j) = 3 * x₀ + 3 * n₀ + 2 := by omega
      rw [gcd_eq_gcd_add_three_mul, hS]
      exact hcop
    rw [show n₀ + (j + 1) = (n₀ + j) + 1 by omega, a_succ_of_pos (by omega), haj,
        if_neg (by omega), hgcd]
    omega

/-- Prefix invariant: `a N = x` and all qualifying zeros in `(2, N)` satisfy `(3 * n + 2).Prime`. -/
private def Done (N x : ℕ) : Prop :=
  a N = x ∧ ∀ n, 2 < n → n < N → a n = 0 → (3 * n + 2).Prime

private theorem done_init : Done 3 8 :=
  ⟨a_three, fun _ h1 h2 => by omega⟩

private theorem done_pos {N x y : ℕ} (hd : Done N x) (hN : 0 < N) (hx0 : x ≠ 0)
    (hstep : x - Nat.gcd x (3 * N + 2) = y) : Done (N + 1) y := by
  refine ⟨?_, fun n hn1 hn2 h0 => ?_⟩
  · rw [a_succ_of_pos hN, hd.1, if_neg hx0, hstep]
  · by_cases hlt : n < N
    · exact hd.2 n hn1 hlt h0
    · have heq : n = N := by omega
      subst heq
      exact absurd (hd.1.symm.trans h0) hx0

private theorem done_zero {N y : ℕ} (hd : Done N 0) (hN : 0 < N)
    (hy : 3 * N + 2 = y) (hp : y.Prime) : Done (N + 1) y := by
  refine ⟨?_, fun n hn1 hn2 h0 => ?_⟩
  · rw [a_succ_of_pos hN, if_pos hd.1, hy]
  · by_cases hlt : n < N
    · exact hd.2 n hn1 hlt h0
    · have heq : n = N := by omega
      subst heq
      rwa [hy]

private theorem done_prime_seg {N x M y : ℕ} (L : ℕ) (hd : Done N x) (hN : 0 < N) (hL : L ≤ x)
    (hM : N + L = M) (hy : x - L = y) (hp : (3 * x + 3 * N + 2).Prime) :
    Done M y := by
  have hdesc := descent_prime hN hd.1 hL hp
  refine ⟨?_, fun n hn1 hn2 h0 => ?_⟩
  · rw [← hM, ← hy]
    exact hdesc L le_rfl
  · by_cases hlt : n < N
    · exact hd.2 n hn1 hlt h0
    · have hj : n - N < L := by omega
      have ha : a n = x - (n - N) := by
        have := hdesc (n - N) (by omega)
        rwa [show N + (n - N) = n by omega] at this
      omega

private theorem done_3001 : Done 3001 2306 := by
  have h3    : Done 3 8       := done_init
  have h4    : Done 4 7       := done_pos h3    (by decide) (by decide) (by norm_num)
  have h5    : Done 5 0       := done_pos h4    (by decide) (by decide) (by norm_num)
  have h6    : Done 6 17      := done_zero h5   (by decide) rfl (by norm_num)
  have h23   : Done 23 0      := done_prime_seg 17 h6    (by decide) (by decide) rfl rfl (by norm_num)
  have h24   : Done 24 71     := done_zero h23  (by decide) rfl (by norm_num)
  have h25   : Done 25 70     := done_pos h24   (by decide) (by decide) (by norm_num)
  have h26   : Done 26 63     := done_pos h25   (by decide) (by decide) (by norm_num)
  have h89   : Done 89 0      := done_prime_seg 63 h26   (by decide) (by decide) rfl rfl (by norm_num)
  have h90   : Done 90 269    := done_zero h89  (by decide) rfl (by norm_num)
  have h91   : Done 91 268    := done_pos h90   (by decide) (by decide) (by norm_num)
  have h92   : Done 92 267    := done_pos h91   (by decide) (by decide) (by norm_num)
  have h93   : Done 93 266    := done_pos h92   (by decide) (by decide) (by norm_num)
  have h94   : Done 94 265    := done_pos h93   (by decide) (by decide) (by norm_num)
  have h95   : Done 95 264    := done_pos h94   (by decide) (by decide) (by norm_num)
  have h96   : Done 96 263    := done_pos h95   (by decide) (by decide) (by norm_num)
  have h97   : Done 97 262    := done_pos h96   (by decide) (by decide) (by norm_num)
  have h98   : Done 98 261    := done_pos h97   (by decide) (by decide) (by norm_num)
  have h99   : Done 99 260    := done_pos h98   (by decide) (by decide) (by norm_num)
  have h100  : Done 100 247   := done_pos h99   (by decide) (by decide) (by norm_num)
  have h101  : Done 101 246   := done_pos h100  (by decide) (by decide) (by norm_num)
  have h102  : Done 102 245   := done_pos h101  (by decide) (by decide) (by norm_num)
  have h103  : Done 103 238   := done_pos h102  (by decide) (by decide) (by norm_num)
  have h104  : Done 104 237   := done_pos h103  (by decide) (by decide) (by norm_num)
  have h105  : Done 105 236   := done_pos h104  (by decide) (by decide) (by norm_num)
  have h106  : Done 106 235   := done_pos h105  (by decide) (by decide) (by norm_num)
  have h107  : Done 107 230   := done_pos h106  (by decide) (by decide) (by norm_num)
  have h337  : Done 337 0     := done_prime_seg 230 h107 (by decide) (by decide) rfl rfl (by norm_num)
  have h338  : Done 338 1013  := done_zero h337 (by decide) rfl (by norm_num)
  have h339  : Done 339 1012  := done_pos h338  (by decide) (by decide) (by norm_num)
  have h340  : Done 340 1011  := done_pos h339  (by decide) (by decide) (by norm_num)
  have h341  : Done 341 1010  := done_pos h340  (by decide) (by decide) (by norm_num)
  have h342  : Done 342 1005  := done_pos h341  (by decide) (by decide) (by norm_num)
  have h343  : Done 343 1004  := done_pos h342  (by decide) (by decide) (by norm_num)
  have h344  : Done 344 1003  := done_pos h343  (by decide) (by decide) (by norm_num)
  have h345  : Done 345 1002  := done_pos h344  (by decide) (by decide) (by norm_num)
  have h346  : Done 346 1001  := done_pos h345  (by decide) (by decide) (by norm_num)
  have h347  : Done 347 988   := done_pos h346  (by decide) (by decide) (by norm_num)
  have h1335 : Done 1335 0    := done_prime_seg 988 h347 (by decide) (by decide) rfl rfl (by norm_num)
  have h1336 : Done 1336 4007 := done_zero h1335 (by decide) rfl (by norm_num)
  have h1337 : Done 1337 4006 := done_pos h1336 (by decide) (by decide) (by norm_num)
  have h1338 : Done 1338 4005 := done_pos h1337 (by decide) (by decide) (by norm_num)
  have h1339 : Done 1339 4004 := done_pos h1338 (by decide) (by decide) (by norm_num)
  have h1340 : Done 1340 4003 := done_pos h1339 (by decide) (by decide) (by norm_num)
  have h1341 : Done 1341 4002 := done_pos h1340 (by decide) (by decide) (by norm_num)
  have h1342 : Done 1342 3979 := done_pos h1341 (by decide) (by decide) (by norm_num)
  have h1343 : Done 1343 3978 := done_pos h1342 (by decide) (by decide) (by norm_num)
  have h1344 : Done 1344 3977 := done_pos h1343 (by decide) (by decide) (by norm_num)
  have h1345 : Done 1345 3976 := done_pos h1344 (by decide) (by decide) (by norm_num)
  have h1346 : Done 1346 3975 := done_pos h1345 (by decide) (by decide) (by norm_num)
  have h1347 : Done 1347 3970 := done_pos h1346 (by decide) (by decide) (by norm_num)
  have h1348 : Done 1348 3969 := done_pos h1347 (by decide) (by decide) (by norm_num)
  have h1349 : Done 1349 3962 := done_pos h1348 (by decide) (by decide) (by norm_num)
  have h1350 : Done 1350 3961 := done_pos h1349 (by decide) (by decide) (by norm_num)
  have h1351 : Done 1351 3960 := done_pos h1350 (by decide) (by decide) (by norm_num)
  have h1352 : Done 1352 3955 := done_pos h1351 (by decide) (by decide) (by norm_num)
  exact done_prime_seg 1649 h1352 (by decide) (by decide) rfl rfl (by norm_num)

private theorem h1_proof : OMA.R_oeis_a261303_R1.H1 :=
  fun n hn1 hn2 h0 => done_3001.2 n hn1 (by omega) h0

end OMA.P_oeis_a261303_R1_H1

theorem OMA.solution : OMA.R_oeis_a261303_R1.H1 :=
  OMA.P_oeis_a261303_R1_H1.h1_proof
