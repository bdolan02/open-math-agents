import OMAReductions.R_oeis_a237612_R1

-- Step oeis-a237612.R1.H1: hypothesis H1 of reduction oeis-a237612.R1
-- Credit: @bdolan02
-- Reduction oeis-a237612.R1 by @goldjoshua81-dev (PR #139413; numerical search to n = 2000).
-- Root statement statements/oeis-a237612.lean by @JeremyDevs (PR #44519; OEIS A237612,
-- conjecture of Zhi-Wei Sun, Feb 10 2014, cf. A237598).
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 1000 → ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

namespace OMA.P_oeis_a237612_R1_H1

open OMA.S_oeis_a237612 (pr)

/-! ### 1. Strict evaluation helpers and repeating bitmasks -/

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

private theorem forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private theorem testBit_one_shiftLeft (k s : ℕ) :
    (1 <<< k).testBit s = decide (s = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : k = s
  · subst h; simp
  · have h' : s ≠ k := Ne.symm h
    simp [h, h']

private theorem testBit_one_shiftLeft_sub_one (m i : ℕ) :
    ((1 <<< m) - 1).testBit i = decide (i < m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem dvd_sub_iff_of_dvd {q a n : ℕ} (h : a ≤ n) (hqa : q ∣ a) :
    q ∣ n - a ↔ q ∣ n := by
  constructor
  · intro hd
    have hsum : n - a + a = n := Nat.sub_add_cancel h
    rw [← hsum]
    exact dvd_add hd hqa
  · intro hd
    exact Nat.dvd_sub hd hqa

private def repMask (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    forceNat (repMask q k) fun r =>
      r ||| (r <<< (q * 2 ^ k))

private theorem testBit_repMask (q : ℕ) (hq : 0 < q) :
    ∀ k n : ℕ, (repMask q k).testBit n = decide (n < q * 2 ^ k ∧ q ∣ n)
  | 0, n => by
    cases n with
    | zero => simp [repMask, hq]
    | succ m =>
      have hne : ¬ (m + 1 < q * 2 ^ 0 ∧ q ∣ m + 1) := by
        rintro ⟨hlt, hd⟩
        have hle := Nat.le_of_dvd (Nat.succ_pos m) hd
        omega
      rw [decide_eq_false hne]
      simp [repMask, Nat.testBit_succ]
  | k + 1, n => by
    have ih := testBit_repMask q hq k
    simp only [repMask, forceNat_eq, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le, ih]
    by_cases h : q * 2 ^ k ≤ n
    · have hnot : ¬ (n < q * 2 ^ k ∧ q ∣ n) := by omega
      have hpow : q * 2 ^ (k + 1) = q * 2 ^ k + q * 2 ^ k := by ring
      have heq : (n - q * 2 ^ k < q * 2 ^ k ∧ q ∣ n - q * 2 ^ k) ↔
          (n < q * 2 ^ (k + 1) ∧ q ∣ n) := by
        rw [dvd_sub_iff_of_dvd h (dvd_mul_right q (2 ^ k))]
        omega
      simp [h, hnot, heq]
    · have hlt : n < q * 2 ^ k := by omega
      have hlt2 : n < q * 2 ^ (k + 1) := by
        have : q * 2 ^ k ≤ q * 2 ^ (k + 1) :=
          Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
        omega
      simp [h, hlt, hlt2]

private def repBlock (step base : ℕ) : ℕ → ℕ
  | 0 => base
  | d + 1 =>
    forceNat (repBlock step base d) fun r =>
      r ||| (r <<< (step * 2 ^ d))

private theorem testBit_repBlock (w : ℕ) (hw : 0 < w) :
    ∀ d n : ℕ,
      (repBlock (2 * w) ((1 <<< w) - 1) d).testBit n =
        decide (n < (2 * w) * 2 ^ d ∧ n % (2 * w) < w)
  | 0, n => by
    simp only [repBlock, testBit_one_shiftLeft_sub_one, pow_zero, mul_one]
    by_cases h : n < w
    · have hlt : n < 2 * w := by omega
      have hmod : n % (2 * w) = n := Nat.mod_eq_of_lt hlt
      simp [h, hlt, hmod]
    · by_cases hlt : n < 2 * w
      · have hmod : n % (2 * w) = n := Nat.mod_eq_of_lt hlt
        simp [h, hmod]
      · simp [h, hlt]
  | d + 1, n => by
    have ih := testBit_repBlock w hw d
    simp only [repBlock, forceNat_eq, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le, ih]
    by_cases h : (2 * w) * 2 ^ d ≤ n
    · have hnot : ¬ (n < (2 * w) * 2 ^ d ∧ n % (2 * w) < w) := by omega
      have hpow : (2 * w) * 2 ^ (d + 1) = (2 * w) * 2 ^ d + (2 * w) * 2 ^ d := by ring
      have hmod : (n - (2 * w) * 2 ^ d) % (2 * w) = n % (2 * w) := by
        have hsub : n = (n - (2 * w) * 2 ^ d) + (2 * w) * 2 ^ d := (Nat.sub_add_cancel h).symm
        conv_rhs => rw [hsub]
        rw [Nat.add_mul_mod_self_left]
      have heq : (n - (2 * w) * 2 ^ d < (2 * w) * 2 ^ d ∧ (n - (2 * w) * 2 ^ d) % (2 * w) < w) ↔
          (n < (2 * w) * 2 ^ (d + 1) ∧ n % (2 * w) < w) := by
        rw [hmod]
        omega
      simp [h, hnot, heq]
    · have hlt : n < (2 * w) * 2 ^ d := by omega
      have hlt2 : n < (2 * w) * 2 ^ (d + 1) := by
        have : (2 * w) * 2 ^ d ≤ (2 * w) * 2 ^ (d + 1) :=
          Nat.mul_le_mul_left (2 * w) (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
        omega
      simp [h, hlt, hlt2]

/-! ### 2. Soundness of 15-stage parallel SWAR popcount on 32768-bit words -/

private def swarMask (k : ℕ) : ℕ :=
  let w := 1 <<< k
  repBlock (2 * w) ((1 <<< w) - 1) (14 - k)

private theorem testBit_swarMask {k : ℕ} (hk : k ≤ 14) (n : ℕ) :
    (swarMask k).testBit n = decide (n < 2 ^ 15 ∧ n % (2 ^ (k + 1)) < 2 ^ k) := by
  unfold swarMask
  have hw : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hw, testBit_repBlock (2 ^ k) (Nat.two_pow_pos k)]
  have h1 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  have h2 : (2 * 2 ^ k) * 2 ^ (14 - k) = 2 ^ 15 := by
    rw [h1, ← pow_add]
    congr 1
    omega
  rw [h2, h1]

private def popStep (w m x : ℕ) : ℕ :=
  (x &&& m) + ((x >>> w) &&& m)

private theorem add_lanes_step {B A C : ℕ}
    (h : A % (2 ^ B) + C % (2 ^ B) < 2 ^ B) :
    (A + C) % (2 ^ B) = A % (2 ^ B) + C % (2 ^ B) ∧
    (A + C) / (2 ^ B) = A / (2 ^ B) + C / (2 ^ B) := by
  have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
  have hA := (Nat.div_add_mod A (2 ^ B)).symm
  have hC := (Nat.div_add_mod C (2 ^ B)).symm
  have hsum : A + C = 2 ^ B * (A / 2 ^ B + C / 2 ^ B) + (A % 2 ^ B + C % 2 ^ B) := by
    conv_lhs => rw [hA, hC]
    ring
  constructor
  · rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · rw [hsum, Nat.mul_add_div hpos, Nat.div_eq_of_lt h, add_zero]

private theorem add_lanes_eq (B A C : ℕ)
    (h : ∀ j : ℕ, (A >>> (j * B)) % (2 ^ B) + (C >>> (j * B)) % (2 ^ B) < 2 ^ B) :
    ∀ j : ℕ,
      ((A + C) >>> (j * B)) = (A >>> (j * B)) + (C >>> (j * B)) ∧
      ((A + C) >>> (j * B)) % (2 ^ B) = (A >>> (j * B)) % (2 ^ B) + (C >>> (j * B)) % (2 ^ B)
  | 0 => by
    simp only [zero_mul, Nat.shiftRight_zero]
    exact ⟨trivial, (add_lanes_step (by simpa using h 0)).1⟩
  | j + 1 => by
    have ih := add_lanes_eq B A C h j
    have hstep := add_lanes_step (h j)
    have hshift : ∀ X : ℕ, X >>> ((j + 1) * B) = (X >>> (j * B)) / (2 ^ B) := by
      intro X
      rw [add_mul, one_mul, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]
    have hdiv : (A + C) >>> ((j + 1) * B) = (A >>> ((j + 1) * B)) + (C >>> ((j + 1) * B)) := by
      rw [hshift (A + C), ih.1, hstep.2, hshift A, hshift C]
    refine ⟨hdiv, ?_⟩
    rw [hdiv]
    exact (add_lanes_step (h (j + 1))).1

private theorem lane_and_swarMask {k : ℕ} (hk : k ≤ 14) (x j : ℕ) :
    ((x &&& swarMask k) >>> (j * 2 ^ (k + 1))) % (2 ^ (2 ^ (k + 1))) =
      if j < 2 ^ (14 - k) then (x >>> ((2 * j) * 2 ^ k)) % (2 ^ (2 ^ k)) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and, testBit_swarMask hk]
  have hB : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have h15 : 2 ^ 15 = 2 ^ (14 - k) * 2 ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  split_ifs with hj
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have hidx : j * 2 ^ (k + 1) + b = (2 * j) * 2 ^ k + b := by rw [hB]; ring
    by_cases hbw : b < 2 ^ k
    · have hbB : b < 2 ^ (k + 1) := by omega
      have hlt15 : j * 2 ^ (k + 1) + b < 2 ^ 15 := by
        rw [h15]
        have h1 : (j + 1) * 2 ^ (k + 1) ≤ 2 ^ (14 - k) * 2 ^ (k + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (j + 1) * 2 ^ (k + 1) = j * 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
        omega
      have hmod : (j * 2 ^ (k + 1) + b) % 2 ^ (k + 1) = b := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbB]
      have hswar : decide (j * 2 ^ (k + 1) + b < 2 ^ 15 ∧ (j * 2 ^ (k + 1) + b) % 2 ^ (k + 1) < 2 ^ k) = true :=
        decide_eq_true ⟨hlt15, by rw [hmod]; exact hbw⟩
      rw [hswar, hidx]
      simp only [hbB, hbw, decide_true, Bool.true_and, Bool.and_true]
    · by_cases hbB : b < 2 ^ (k + 1)
      · have hmod : (j * 2 ^ (k + 1) + b) % 2 ^ (k + 1) = b := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbB]
        simp only [hbB, hbw, hmod, decide_false, decide_true, Bool.and_false, Bool.false_and, and_false]
      · simp only [hbB, hbw, decide_false, Bool.false_and]
  · simp only [Nat.zero_testBit]
    by_cases hbB : b < 2 ^ (k + 1)
    · have hge15 : ¬ (j * 2 ^ (k + 1) + b < 2 ^ 15) := by
        rw [h15]
        have h1 : 2 ^ (14 - k) * 2 ^ (k + 1) ≤ j * 2 ^ (k + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      simp only [hbB, hge15, decide_true, decide_false, false_and, Bool.and_false]
    · simp only [hbB, decide_false, Bool.false_and]

private theorem shift_and_swarMask_lane {k : ℕ} (hk : k ≤ 14) (x j : ℕ) :
    (((x >>> (2 ^ k)) &&& swarMask k) >>> (j * 2 ^ (k + 1))) % (2 ^ (2 ^ (k + 1))) =
      if j < 2 ^ (14 - k) then (x >>> ((2 * j + 1) * 2 ^ k)) % (2 ^ (2 ^ k)) else 0 := by
  rw [lane_and_swarMask hk (x >>> (2 ^ k)) j]
  split_ifs with hj
  · rw [← Nat.shiftRight_add]
    have hidx : 2 ^ k + (2 * j) * 2 ^ k = (2 * j + 1) * 2 ^ k := by ring
    rw [hidx]
  · rfl

private def PopInv (orig : ℕ) (k x : ℕ) : Prop :=
  (∀ j : ℕ, j < 2 ^ (15 - k) →
    (x >>> (j * 2 ^ k)) % (2 ^ (2 ^ k)) =
      ∑ t ∈ Finset.range (2 ^ k), (orig.testBit (j * 2 ^ k + t)).toNat) ∧
  (x >>> (2 ^ 15) = 0)

private theorem popInv_zero (orig : ℕ) (hhi : orig >>> (2 ^ 15) = 0) :
    PopInv orig 0 orig := by
  refine ⟨fun j _ => ?_, hhi⟩
  simp only [pow_zero, mul_one, pow_one, Finset.range_one, Finset.sum_singleton, add_zero]
  apply Nat.eq_of_testBit_eq; intro b
  rw [show (2 : ℕ) = 2 ^ 1 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  cases b with
  | zero =>
    simp only [Nat.zero_lt_one, decide_true, Bool.true_and, add_zero]
    cases orig.testBit j <;> decide
  | succ m =>
    have hge : ¬ (m + 1 < 1) := by omega
    simp only [hge, decide_false, Bool.false_and]
    cases orig.testBit j <;> simp [Nat.testBit_succ]

private theorem sum_testBit_le (orig a n : ℕ) :
    ∑ t ∈ Finset.range n, (orig.testBit (a + t)).toNat ≤ n := by
  calc ∑ t ∈ Finset.range n, (orig.testBit (a + t)).toNat
      ≤ ∑ _ ∈ Finset.range n, 1 := Finset.sum_le_sum (fun t _ => by cases orig.testBit (a + t) <;> decide)
    _ = n := by simp

private theorem popStep_sound (orig : ℕ) {k x : ℕ} (hk : k ≤ 14) (hinv : PopInv orig k x) :
    PopInv orig (k + 1) (popStep (2 ^ k) (swarMask k) x) := by
  unfold popStep
  set A := x &&& swarMask k
  set C := (x >>> (2 ^ k)) &&& swarMask k
  set B := 2 ^ (k + 1)
  have hbound : ∀ j : ℕ, (A >>> (j * B)) % (2 ^ B) + (C >>> (j * B)) % (2 ^ B) < 2 ^ B := by
    intro j
    rw [lane_and_swarMask hk x j, shift_and_swarMask_lane hk x j]
    split_ifs with hj
    · have h2j : 2 * j < 2 ^ (15 - k) := by
        have : 2 ^ (15 - k) = 2 * 2 ^ (14 - k) := by
          rw [show 15 - k = (14 - k) + 1 by omega, pow_succ, mul_comm]
        omega
      have h2j1 : 2 * j + 1 < 2 ^ (15 - k) := by
        have : 2 ^ (15 - k) = 2 * 2 ^ (14 - k) := by
          rw [show 15 - k = (14 - k) + 1 by omega, pow_succ, mul_comm]
        omega
      rw [hinv.1 (2 * j) h2j, hinv.1 (2 * j + 1) h2j1]
      have hle1 := sum_testBit_le orig ((2 * j) * 2 ^ k) (2 ^ k)
      have hle2 := sum_testBit_le orig ((2 * j + 1) * 2 ^ k) (2 ^ k)
      have hB : 2 ^ k + 2 ^ k = B := by dsimp [B]; rw [pow_succ]; ring
      have hlt : B < 2 ^ B := Nat.lt_two_pow_self
      omega
    · simp only [add_zero]
      exact Nat.two_pow_pos B
  have hlanes := add_lanes_eq B A C hbound
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj' : j < 2 ^ (14 - k) := by
      rwa [show 15 - (k + 1) = 14 - k by omega] at hj
    have h2j : 2 * j < 2 ^ (15 - k) := by
      have : 2 ^ (15 - k) = 2 * 2 ^ (14 - k) := by
        rw [show 15 - k = (14 - k) + 1 by omega, pow_succ, mul_comm]
      omega
    have h2j1 : 2 * j + 1 < 2 ^ (15 - k) := by
      have : 2 ^ (15 - k) = 2 * 2 ^ (14 - k) := by
        rw [show 15 - k = (14 - k) + 1 by omega, pow_succ, mul_comm]
      omega
    rw [(hlanes j).2, lane_and_swarMask hk x j, shift_and_swarMask_lane hk x j,
        if_pos hj', if_pos hj', hinv.1 (2 * j) h2j, hinv.1 (2 * j + 1) h2j1]
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl; intro t _
      have : (2 * j) * 2 ^ k + t = j * (2 ^ k + 2 ^ k) + t := by ring
      rw [this]
    · apply Finset.sum_congr rfl; intro t _
      have : (2 * j + 1) * 2 ^ k + t = j * (2 ^ k + 2 ^ k) + (2 ^ k + t) := by ring
      rw [this]
  · have h15 : 2 ^ 15 = 2 ^ (14 - k) * B := by
      change 2 ^ 15 = 2 ^ (14 - k) * 2 ^ (k + 1)
      rw [← pow_add, show 14 - k + (k + 1) = 15 by omega]
    rw [h15, (hlanes (2 ^ (14 - k))).1]
    have hA0 : A >>> (2 ^ (14 - k) * B) = 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.zero_testBit, Nat.testBit_shiftRight, Nat.testBit_and, testBit_swarMask hk]
      have hge : ¬ (2 ^ (14 - k) * B + b < 2 ^ 15) := by rw [h15]; omega
      simp only [hge, false_and, decide_false, Bool.and_false]
    have hC0 : C >>> (2 ^ (14 - k) * B) = 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.zero_testBit, Nat.testBit_shiftRight, Nat.testBit_and, testBit_swarMask hk]
      have hge : ¬ (2 ^ (14 - k) * B + b < 2 ^ 15) := by rw [h15]; omega
      simp only [hge, false_and, decide_false, Bool.and_false]
    rw [hA0, hC0]

private structure Masks where
  allM : ℕ
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ
  m5 : ℕ
  m6 : ℕ
  m7 : ℕ
  m8 : ℕ
  m9 : ℕ
  m10 : ℕ
  m11 : ℕ
  m12 : ℕ
  m13 : ℕ
  m14 : ℕ

private def stdMasks : Masks :=
  ⟨(1 <<< 32768) - 1,
   swarMask 0, swarMask 1, swarMask 2, swarMask 3, swarMask 4,
   swarMask 5, swarMask 6, swarMask 7, swarMask 8, swarMask 9,
   swarMask 10, swarMask 11, swarMask 12, swarMask 13, swarMask 14⟩

private def pop15 (ms : Masks) (x : ℕ) : ℕ :=
  forceNat (popStep 1 ms.m0 x) fun x =>
  forceNat (popStep 2 ms.m1 x) fun x =>
  forceNat (popStep 4 ms.m2 x) fun x =>
  forceNat (popStep 8 ms.m3 x) fun x =>
  forceNat (popStep 16 ms.m4 x) fun x =>
  forceNat (popStep 32 ms.m5 x) fun x =>
  forceNat (popStep 64 ms.m6 x) fun x =>
  forceNat (popStep 128 ms.m7 x) fun x =>
  forceNat (popStep 256 ms.m8 x) fun x =>
  forceNat (popStep 512 ms.m9 x) fun x =>
  forceNat (popStep 1024 ms.m10 x) fun x =>
  forceNat (popStep 2048 ms.m11 x) fun x =>
  forceNat (popStep 4096 ms.m12 x) fun x =>
  forceNat (popStep 8192 ms.m13 x) fun x =>
    popStep 16384 ms.m14 x

private theorem pop15_sound (orig : ℕ) (hhi : orig >>> (2 ^ 15) = 0) :
    pop15 stdMasks orig = ∑ t ∈ Finset.range 32768, (orig.testBit t).toNat := by
  have h0  : PopInv orig 0 orig := popInv_zero orig hhi
  have h1  := popStep_sound orig (k := 0) (by decide) h0
  have h2  := popStep_sound orig (k := 1) (by decide) h1
  have h3  := popStep_sound orig (k := 2) (by decide) h2
  have h4  := popStep_sound orig (k := 3) (by decide) h3
  have h5  := popStep_sound orig (k := 4) (by decide) h4
  have h6  := popStep_sound orig (k := 5) (by decide) h5
  have h7  := popStep_sound orig (k := 6) (by decide) h6
  have h8  := popStep_sound orig (k := 7) (by decide) h7
  have h9  := popStep_sound orig (k := 8) (by decide) h8
  have h10 := popStep_sound orig (k := 9) (by decide) h9
  have h11 := popStep_sound orig (k := 10) (by decide) h10
  have h12 := popStep_sound orig (k := 11) (by decide) h11
  have h13 := popStep_sound orig (k := 12) (by decide) h12
  have h14 := popStep_sound orig (k := 13) (by decide) h13
  have h15 : PopInv orig 15 _ := popStep_sound orig (k := 14) (by decide) h14
  have hval := h15.1 0 (by decide)
  have hzero := h15.2
  have heq : pop15 stdMasks orig = popStep (2 ^ 14) (swarMask 14)
      (popStep (2 ^ 13) (swarMask 13) (popStep (2 ^ 12) (swarMask 12)
      (popStep (2 ^ 11) (swarMask 11) (popStep (2 ^ 10) (swarMask 10)
      (popStep (2 ^ 9) (swarMask 9) (popStep (2 ^ 8) (swarMask 8)
      (popStep (2 ^ 7) (swarMask 7) (popStep (2 ^ 6) (swarMask 6)
      (popStep (2 ^ 5) (swarMask 5) (popStep (2 ^ 4) (swarMask 4)
      (popStep (2 ^ 3) (swarMask 3) (popStep (2 ^ 2) (swarMask 2)
      (popStep (2 ^ 1) (swarMask 1) (popStep (2 ^ 0) (swarMask 0) orig)))))))))))))) := by
    simp only [pop15, stdMasks, forceNat_eq]; norm_num
  rw [heq]
  set res := popStep (2 ^ 14) (swarMask 14)
      (popStep (2 ^ 13) (swarMask 13) (popStep (2 ^ 12) (swarMask 12)
      (popStep (2 ^ 11) (swarMask 11) (popStep (2 ^ 10) (swarMask 10)
      (popStep (2 ^ 9) (swarMask 9) (popStep (2 ^ 8) (swarMask 8)
      (popStep (2 ^ 7) (swarMask 7) (popStep (2 ^ 6) (swarMask 6)
      (popStep (2 ^ 5) (swarMask 5) (popStep (2 ^ 4) (swarMask 4)
      (popStep (2 ^ 3) (swarMask 3) (popStep (2 ^ 2) (swarMask 2)
      (popStep (2 ^ 1) (swarMask 1) (popStep (2 ^ 0) (swarMask 0) orig))))))))))))))
  have hmod_eq : ∀ {r n : ℕ}, r >>> n = 0 → r % (2 ^ n) = r := by
    intro r n h
    apply Nat.mod_eq_of_lt
    by_contra hge
    have hpos : 0 < r / (2 ^ n) := Nat.div_pos (by omega) (Nat.two_pow_pos n)
    rw [← Nat.shiftRight_eq_div_pow] at hpos
    omega
  rw [zero_mul, Nat.shiftRight_zero, hmod_eq hzero] at hval
  have h32 : (2 : ℕ) ^ 15 = 32768 := by norm_num
  rw [h32] at hval
  simpa only [zero_add] using hval

private theorem pop15_prefix_sound (pm : ℕ) {m : ℕ} (hm : m ≤ 32768) :
    pop15 stdMasks (pm &&& ((1 <<< m) - 1)) =
      ∑ t ∈ Finset.range m, (pm.testBit t).toNat := by
  have hhi : (pm &&& ((1 <<< m) - 1)) >>> (2 ^ 15) = 0 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.zero_testBit, Nat.testBit_shiftRight, Nat.testBit_and, testBit_one_shiftLeft_sub_one]
    have hge : ¬ (2 ^ 15 + b < m) := by omega
    simp only [hge, decide_false, Bool.and_false]
  rw [pop15_sound _ hhi]
  have hsplit : 32768 = m + (32768 - m) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ t ∈ Finset.range (32768 - m), ((pm &&& ((1 <<< m) - 1)).testBit (m + t)).toNat = 0 := by
    apply Finset.sum_eq_zero; intro t _
    rw [Nat.testBit_and, testBit_one_shiftLeft_sub_one]
    have : ¬ (m + t < m) := by omega
    simp [this]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro t ht
  have htm : t < m := Finset.mem_range.mp ht
  rw [Nat.testBit_and, testBit_one_shiftLeft_sub_one]
  simp [htm]

/-! ### 3. Prime-counting bridge and odd-coordinate segmented sieve up to 3866623 -/

private theorem lt_pr_of_primeCounting_lt {n k : ℕ} (hn : 0 < n) (h : Nat.primeCounting k < n) :
    k < pr n := by
  unfold pr
  set p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hcnt : Nat.count Nat.Prime p = n - 1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  by_contra hnot
  have hple : p + 1 ≤ k + 1 := by omega
  have h1 : n - 1 + 1 = Nat.count Nat.Prime (p + 1) := by
    rw [Nat.count_succ, if_pos hp, hcnt]
  have h2 : Nat.count Nat.Prime (p + 1) ≤ Nat.count Nat.Prime (k + 1) :=
    Nat.count_monotone Nat.Prime hple
  change Nat.count Nat.Prime (k + 1) < n at h
  omega

private theorem not_prime_of_even_ge_four {k : ℕ} (h4 : 4 ≤ k) (heven : k % 2 = 0) : ¬ k.Prime := by
  intro hp
  have hdvd : 2 ∣ k := Nat.dvd_of_mod_eq_zero heven
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega

private theorem primeCounting_eq_one_add_oddCount :
    ∀ x : ℕ, 2 ≤ x →
      Nat.primeCounting x = 1 + ∑ i ∈ Finset.range ((x + 1) / 2), (if (2 * i + 1).Prime then 1 else 0)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    have h2 : Nat.primeCounting 2 = 1 := by decide
    rw [h2]
    have h1 : ¬ Nat.Prime 1 := Nat.not_prime_one
    simp [h1]
  | x + 1, h => by
    by_cases hx2 : x = 1
    · subst hx2
      have h2 : Nat.primeCounting 2 = 1 := by decide
      rw [h2]
      have h1 : ¬ Nat.Prime 1 := Nat.not_prime_one
      simp [h1]
    · have hxge : 2 ≤ x := by omega
      have ih := primeCounting_eq_one_add_oddCount x hxge
      change Nat.count Nat.Prime (x + 1 + 1) = _
      rw [Nat.count_succ]
      change Nat.primeCounting x + (if (x + 1).Prime then 1 else 0) = _
      rw [ih]
      by_cases hpar : (x + 1) % 2 = 0
      · have hnp : ¬ (x + 1).Prime := not_prime_of_even_ge_four (by omega) hpar
        have hdiv : (x + 1 + 1) / 2 = (x + 1) / 2 := by omega
        simp [hnp, hdiv]
      · have hdiv : (x + 1 + 1) / 2 = (x + 1) / 2 + 1 := by omega
        have heq : 2 * ((x + 1) / 2) + 1 = x + 1 := by omega
        rw [hdiv, Finset.sum_range_succ, heq]
        omega

private inductive PTree
  | leaf (q k : ℕ)
  | node (l r : PTree)

private inductive STree
  | leaf (q sm : ℕ)
  | node (l r : STree)

private def oddPTree : PTree := PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 3 14) (PTree.leaf 5 13)) (PTree.node (PTree.leaf 7 13) (PTree.leaf 11 12))) (PTree.node (PTree.node (PTree.leaf 13 12) (PTree.leaf 17 11)) (PTree.node (PTree.leaf 19 11) (PTree.node (PTree.leaf 23 11) (PTree.leaf 29 11))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 31 11) (PTree.leaf 37 10)) (PTree.node (PTree.leaf 41 10) (PTree.leaf 43 10))) (PTree.node (PTree.node (PTree.leaf 47 10) (PTree.leaf 53 10)) (PTree.node (PTree.leaf 59 10) (PTree.node (PTree.leaf 61 10) (PTree.leaf 67 9)))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 71 9) (PTree.leaf 73 9)) (PTree.node (PTree.leaf 79 9) (PTree.leaf 83 9))) (PTree.node (PTree.node (PTree.leaf 89 9) (PTree.leaf 97 9)) (PTree.node (PTree.leaf 101 9) (PTree.node (PTree.leaf 103 9) (PTree.leaf 107 9))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 109 9) (PTree.leaf 113 9)) (PTree.node (PTree.leaf 127 9) (PTree.node (PTree.leaf 131 8) (PTree.leaf 137 8)))) (PTree.node (PTree.node (PTree.leaf 139 8) (PTree.leaf 149 8)) (PTree.node (PTree.leaf 151 8) (PTree.node (PTree.leaf 157 8) (PTree.leaf 163 8))))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 167 8) (PTree.leaf 173 8)) (PTree.node (PTree.leaf 179 8) (PTree.leaf 181 8))) (PTree.node (PTree.node (PTree.leaf 191 8) (PTree.leaf 193 8)) (PTree.node (PTree.leaf 197 8) (PTree.node (PTree.leaf 199 8) (PTree.leaf 211 8))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 223 8) (PTree.leaf 227 8)) (PTree.node (PTree.leaf 229 8) (PTree.leaf 233 8))) (PTree.node (PTree.node (PTree.leaf 239 8) (PTree.leaf 241 8)) (PTree.node (PTree.leaf 251 8) (PTree.node (PTree.leaf 257 7) (PTree.leaf 263 7)))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 269 7) (PTree.leaf 271 7)) (PTree.node (PTree.leaf 277 7) (PTree.leaf 281 7))) (PTree.node (PTree.node (PTree.leaf 283 7) (PTree.leaf 293 7)) (PTree.node (PTree.leaf 307 7) (PTree.node (PTree.leaf 311 7) (PTree.leaf 313 7))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 317 7) (PTree.leaf 331 7)) (PTree.node (PTree.leaf 337 7) (PTree.node (PTree.leaf 347 7) (PTree.leaf 349 7)))) (PTree.node (PTree.node (PTree.leaf 353 7) (PTree.leaf 359 7)) (PTree.node (PTree.leaf 367 7) (PTree.node (PTree.leaf 373 7) (PTree.leaf 379 7)))))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 383 7) (PTree.leaf 389 7)) (PTree.node (PTree.leaf 397 7) (PTree.leaf 401 7))) (PTree.node (PTree.node (PTree.leaf 409 7) (PTree.leaf 419 7)) (PTree.node (PTree.leaf 421 7) (PTree.node (PTree.leaf 431 7) (PTree.leaf 433 7))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 439 7) (PTree.leaf 443 7)) (PTree.node (PTree.leaf 449 7) (PTree.leaf 457 7))) (PTree.node (PTree.node (PTree.leaf 461 7) (PTree.leaf 463 7)) (PTree.node (PTree.leaf 467 7) (PTree.node (PTree.leaf 479 7) (PTree.leaf 487 7)))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 491 7) (PTree.leaf 499 7)) (PTree.node (PTree.leaf 503 7) (PTree.leaf 509 7))) (PTree.node (PTree.node (PTree.leaf 521 6) (PTree.leaf 523 6)) (PTree.node (PTree.leaf 541 6) (PTree.node (PTree.leaf 547 6) (PTree.leaf 557 6))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 563 6) (PTree.leaf 569 6)) (PTree.node (PTree.leaf 571 6) (PTree.node (PTree.leaf 577 6) (PTree.leaf 587 6)))) (PTree.node (PTree.node (PTree.leaf 593 6) (PTree.leaf 599 6)) (PTree.node (PTree.leaf 601 6) (PTree.node (PTree.leaf 607 6) (PTree.leaf 613 6))))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 617 6) (PTree.leaf 619 6)) (PTree.node (PTree.leaf 631 6) (PTree.leaf 641 6))) (PTree.node (PTree.node (PTree.leaf 643 6) (PTree.leaf 647 6)) (PTree.node (PTree.leaf 653 6) (PTree.node (PTree.leaf 659 6) (PTree.leaf 661 6))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 673 6) (PTree.leaf 677 6)) (PTree.node (PTree.leaf 683 6) (PTree.leaf 691 6))) (PTree.node (PTree.node (PTree.leaf 701 6) (PTree.leaf 709 6)) (PTree.node (PTree.leaf 719 6) (PTree.node (PTree.leaf 727 6) (PTree.leaf 733 6)))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 739 6) (PTree.leaf 743 6)) (PTree.node (PTree.leaf 751 6) (PTree.leaf 757 6))) (PTree.node (PTree.node (PTree.leaf 761 6) (PTree.leaf 769 6)) (PTree.node (PTree.leaf 773 6) (PTree.node (PTree.leaf 787 6) (PTree.leaf 797 6))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 809 6) (PTree.leaf 811 6)) (PTree.node (PTree.leaf 821 6) (PTree.node (PTree.leaf 823 6) (PTree.leaf 827 6)))) (PTree.node (PTree.node (PTree.leaf 829 6) (PTree.leaf 839 6)) (PTree.node (PTree.leaf 853 6) (PTree.node (PTree.leaf 857 6) (PTree.leaf 859 6))))))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 863 6) (PTree.leaf 877 6)) (PTree.node (PTree.leaf 881 6) (PTree.leaf 883 6))) (PTree.node (PTree.node (PTree.leaf 887 6) (PTree.leaf 907 6)) (PTree.node (PTree.leaf 911 6) (PTree.node (PTree.leaf 919 6) (PTree.leaf 929 6))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 937 6) (PTree.leaf 941 6)) (PTree.node (PTree.leaf 947 6) (PTree.leaf 953 6))) (PTree.node (PTree.node (PTree.leaf 967 6) (PTree.leaf 971 6)) (PTree.node (PTree.leaf 977 6) (PTree.node (PTree.leaf 983 6) (PTree.leaf 991 6)))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 997 6) (PTree.leaf 1009 6)) (PTree.node (PTree.leaf 1013 6) (PTree.leaf 1019 6))) (PTree.node (PTree.node (PTree.leaf 1021 6) (PTree.leaf 1031 5)) (PTree.node (PTree.leaf 1033 5) (PTree.node (PTree.leaf 1039 5) (PTree.leaf 1049 5))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 1051 5) (PTree.leaf 1061 5)) (PTree.node (PTree.leaf 1063 5) (PTree.node (PTree.leaf 1069 5) (PTree.leaf 1087 5)))) (PTree.node (PTree.node (PTree.leaf 1091 5) (PTree.leaf 1093 5)) (PTree.node (PTree.leaf 1097 5) (PTree.node (PTree.leaf 1103 5) (PTree.leaf 1109 5))))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 1117 5) (PTree.leaf 1123 5)) (PTree.node (PTree.leaf 1129 5) (PTree.leaf 1151 5))) (PTree.node (PTree.node (PTree.leaf 1153 5) (PTree.leaf 1163 5)) (PTree.node (PTree.leaf 1171 5) (PTree.node (PTree.leaf 1181 5) (PTree.leaf 1187 5))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 1193 5) (PTree.leaf 1201 5)) (PTree.node (PTree.leaf 1213 5) (PTree.leaf 1217 5))) (PTree.node (PTree.node (PTree.leaf 1223 5) (PTree.leaf 1229 5)) (PTree.node (PTree.leaf 1231 5) (PTree.node (PTree.leaf 1237 5) (PTree.leaf 1249 5)))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 1259 5) (PTree.leaf 1277 5)) (PTree.node (PTree.leaf 1279 5) (PTree.leaf 1283 5))) (PTree.node (PTree.node (PTree.leaf 1289 5) (PTree.leaf 1291 5)) (PTree.node (PTree.leaf 1297 5) (PTree.node (PTree.leaf 1301 5) (PTree.leaf 1303 5))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 1307 5) (PTree.leaf 1319 5)) (PTree.node (PTree.leaf 1321 5) (PTree.node (PTree.leaf 1327 5) (PTree.leaf 1361 5)))) (PTree.node (PTree.node (PTree.leaf 1367 5) (PTree.leaf 1373 5)) (PTree.node (PTree.leaf 1381 5) (PTree.node (PTree.leaf 1399 5) (PTree.leaf 1409 5)))))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 1423 5) (PTree.leaf 1427 5)) (PTree.node (PTree.leaf 1429 5) (PTree.leaf 1433 5))) (PTree.node (PTree.node (PTree.leaf 1439 5) (PTree.leaf 1447 5)) (PTree.node (PTree.leaf 1451 5) (PTree.node (PTree.leaf 1453 5) (PTree.leaf 1459 5))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 1471 5) (PTree.leaf 1481 5)) (PTree.node (PTree.leaf 1483 5) (PTree.leaf 1487 5))) (PTree.node (PTree.node (PTree.leaf 1489 5) (PTree.leaf 1493 5)) (PTree.node (PTree.leaf 1499 5) (PTree.node (PTree.leaf 1511 5) (PTree.leaf 1523 5)))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 1531 5) (PTree.leaf 1543 5)) (PTree.node (PTree.leaf 1549 5) (PTree.leaf 1553 5))) (PTree.node (PTree.node (PTree.leaf 1559 5) (PTree.leaf 1567 5)) (PTree.node (PTree.leaf 1571 5) (PTree.node (PTree.leaf 1579 5) (PTree.leaf 1583 5))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 1597 5) (PTree.leaf 1601 5)) (PTree.node (PTree.leaf 1607 5) (PTree.node (PTree.leaf 1609 5) (PTree.leaf 1613 5)))) (PTree.node (PTree.node (PTree.leaf 1619 5) (PTree.leaf 1621 5)) (PTree.node (PTree.leaf 1627 5) (PTree.node (PTree.leaf 1637 5) (PTree.leaf 1657 5))))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 1663 5) (PTree.leaf 1667 5)) (PTree.node (PTree.leaf 1669 5) (PTree.leaf 1693 5))) (PTree.node (PTree.node (PTree.leaf 1697 5) (PTree.leaf 1699 5)) (PTree.node (PTree.leaf 1709 5) (PTree.node (PTree.leaf 1721 5) (PTree.leaf 1723 5))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 1733 5) (PTree.leaf 1741 5)) (PTree.node (PTree.leaf 1747 5) (PTree.node (PTree.leaf 1753 5) (PTree.leaf 1759 5)))) (PTree.node (PTree.node (PTree.leaf 1777 5) (PTree.leaf 1783 5)) (PTree.node (PTree.leaf 1787 5) (PTree.node (PTree.leaf 1789 5) (PTree.leaf 1801 5)))))) (PTree.node (PTree.node (PTree.node (PTree.node (PTree.leaf 1811 5) (PTree.leaf 1823 5)) (PTree.node (PTree.leaf 1831 5) (PTree.leaf 1847 5))) (PTree.node (PTree.node (PTree.leaf 1861 5) (PTree.leaf 1867 5)) (PTree.node (PTree.leaf 1871 5) (PTree.node (PTree.leaf 1873 5) (PTree.leaf 1877 5))))) (PTree.node (PTree.node (PTree.node (PTree.leaf 1879 5) (PTree.leaf 1889 5)) (PTree.node (PTree.leaf 1901 5) (PTree.node (PTree.leaf 1907 5) (PTree.leaf 1913 5)))) (PTree.node (PTree.node (PTree.leaf 1931 5) (PTree.leaf 1933 5)) (PTree.node (PTree.leaf 1949 5) (PTree.node (PTree.leaf 1951 5) (PTree.leaf 1973 5)))))))))

private def ptreeMask : PTree → ℕ
  | .leaf q _ => 1 <<< q
  | .node l r => ptreeMask l ||| ptreeMask r

private def PTreeMem (q k : ℕ) : PTree → Prop
  | .leaf q' k' => q = q' ∧ k = k'
  | .node l r => PTreeMem q k l ∨ PTreeMem q k r

private theorem ptreeMask_sound :
    ∀ t : PTree, ∀ q : ℕ, (ptreeMask t).testBit q = true → ∃ k, PTreeMem q k t
  | .leaf q' k', q, h => by
    unfold ptreeMask at h
    rw [testBit_one_shiftLeft, decide_eq_true_eq] at h
    exact ⟨k', h, rfl⟩
  | .node l r, q, h => by
    unfold ptreeMask at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · obtain ⟨k, hk⟩ := ptreeMask_sound l q hl
      exact ⟨k, Or.inl hk⟩
    · obtain ⟨k, hk⟩ := ptreeMask_sound r q hr
      exact ⟨k, Or.inr hk⟩

private def checkPTree : PTree → Bool
  | .leaf q k => 3 ≤ q && q % 2 == 1 && 32768 ≤ q * 2 ^ k
  | .node l r => checkPTree l && checkPTree r

private theorem checkPTree_sound :
    ∀ t : PTree, checkPTree t = true →
      ∀ q k, PTreeMem q k t → 3 ≤ q ∧ q % 2 = 1 ∧ 32768 ≤ q * 2 ^ k
  | .leaf q' k' => fun h q k hm => by
    rcases hm with ⟨rfl, rfl⟩
    simp only [checkPTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  | .node l r => fun h q k hm => by
    simp only [checkPTree, Bool.and_eq_true] at h
    rcases hm with hl | hr
    · exact checkPTree_sound l h.1 q k hl
    · exact checkPTree_sound r h.2 q k hr

private theorem oddPTree_spec_ok : checkPTree oddPTree = true := by rfl

private def primes43 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private theorem primes43_ge_two : ∀ d ∈ primes43, 2 ≤ d := by decide

private def checkSmallOdd (om : ℕ) (q : ℕ) : Bool :=
  q ≤ 2 || 1979 ≤ q || primes43.any (fun d => d < q && q % d == 0) || om.testBit q

private def coverTree (om : ℕ) : ℕ → ℕ → Bool
  | 0, q => checkSmallOdd om q
  | k + 1, q =>
    let half := 1 <<< k
    coverTree om k q && forceNat (q + half) (coverTree om k)

private theorem coverTree_sound (om : ℕ) :
    ∀ k start, coverTree om k start = true → ∀ q, start ≤ q → q < start + 2 ^ k → checkSmallOdd om q = true
  | 0, start, h, q, h1, h2 => by
    have : q = start := by omega
    subst this; exact h
  | k + 1, start, h, q, h1, h2 => by
    simp only [coverTree, forceNat_eq, Bool.and_eq_true] at h
    have hhalf : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hhalf] at h
    by_cases hlt : q < start + 2 ^ k
    · exact coverTree_sound om k start h.1 q h1 hlt
    · have hpow : start + 2 ^ k + 2 ^ k = start + 2 ^ (k + 1) := by ring
      exact coverTree_sound om k (start + 2 ^ k) h.2 q (by omega) (by omega)

private theorem oddPrimes_cover_ok :
    forceNat (ptreeMask oddPTree) (fun om => coverTree om 11 0) = true := by rfl

private theorem mem_oddPTree_of_prime {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hle : q ≤ 1978) :
    ∃ k, PTreeMem q k oddPTree := by
  have hcov : coverTree (ptreeMask oddPTree) 11 0 = true := by
    simpa only [forceNat_eq] using oddPrimes_cover_ok
  have hc := coverTree_sound (ptreeMask oddPTree) 11 0 hcov q (by omega) (by omega)
  simp only [checkSmallOdd, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with (((h1 | h2) | ⟨d, hdmem, hdlt, hdmod⟩) | hbit)
  · omega
  · omega
  · have hd2 : 2 ≤ d := primes43_ge_two d hdmem
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hdmod
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
  · exact ptreeMask_sound oddPTree q hbit

private def buildSTree : PTree → STree
  | .leaf q k => forceNat (repMask q k) fun sm => .leaf q sm
  | .node l r =>
    match buildSTree l with
    | sl =>
      match buildSTree r with
      | sr => .node sl sr

private def sieveSTree : STree → ℕ → ℕ → ℕ
  | .leaf q sm, lo, acc =>
    let firstIdx := (q * q - 1) / 2
    let startIdx :=
      if firstIdx < lo then
        let rem := (lo - firstIdx) % q
        if rem == 0 then lo else lo + (q - rem)
      else firstIdx
    let off := startIdx - lo
    if off < 32768 then acc ||| (sm <<< off) else acc
  | .node l r, lo, acc =>
    forceNat (sieveSTree l lo acc) fun acc1 =>
      sieveSTree r lo acc1

private theorem odd_dvd_iff {q i : ℕ} (hq3 : 3 ≤ q) (hqodd : q % 2 = 1)
    (hge : (q * q - 1) / 2 ≤ i) :
    q ∣ i - (q * q - 1) / 2 ↔ q ∣ 2 * i + 1 := by
  have hqq : 2 * ((q * q - 1) / 2) + 1 = q * q := by
    have : (q * q) % 2 = 1 := by
      have : q = 2 * (q / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    have hpos : 1 ≤ q * q := by nlinarith
    omega
  have hdiff : 2 * (i - (q * q - 1) / 2) = 2 * i + 1 - q * q := by omega
  have hcop : Nat.Coprime q 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
  have hle : q * q ≤ 2 * i + 1 := by omega
  rw [← hcop.dvd_mul_left, hdiff, dvd_sub_iff_of_dvd hle (dvd_mul_left q q)]

private theorem leaf_sieve_testBit {q k lo t : ℕ}
    (hq3 : 3 ≤ q) (hqodd : q % 2 = 1) (hk : 32768 ≤ q * 2 ^ k) (ht : t < 32768) :
    (sieveSTree (.leaf q (repMask q k)) lo 0).testBit t = true ↔
      q * q ≤ 2 * (lo + t) + 1 ∧ q ∣ 2 * (lo + t) + 1 := by
  unfold sieveSTree
  set firstIdx := (q * q - 1) / 2
  set startIdx :=
    if firstIdx < lo then
      let rem := (lo - firstIdx) % q
      if rem == 0 then lo else lo + (q - rem)
    else firstIdx
  have hqpos : 0 < q := by omega
  have hqq : 2 * firstIdx + 1 = q * q := by
    have : (q * q) % 2 = 1 := by
      have : q = 2 * (q / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    have hpos : 1 ≤ q * q := by nlinarith
    omega
  have hstart_ge_first : firstIdx ≤ startIdx := by
    dsimp only [startIdx]
    split_ifs <;> omega
  have hstart_ge_lo : lo ≤ startIdx := by
    dsimp only [startIdx]
    split_ifs <;> omega
  have hstart_dvd : q ∣ startIdx - firstIdx := by
    dsimp only [startIdx]
    by_cases hfl : firstIdx < lo
    · rw [if_pos hfl]
      by_cases hrem : (lo - firstIdx) % q = 0
      · simp only [hrem, beq_self_eq_true, ↓reduceIte]
        exact Nat.dvd_of_mod_eq_zero hrem
      · have hrf : ((lo - firstIdx) % q == 0) = false := beq_false_of_ne hrem
        rw [hrf, if_neg Bool.false_ne_true]
        have hlt : (lo - firstIdx) % q < q := Nat.mod_lt _ hqpos
        have hsum : lo + (q - (lo - firstIdx) % q) - firstIdx =
            q * ((lo - firstIdx) / q) + q := by
          have hdm := Nat.div_add_mod (lo - firstIdx) q
          omega
        rw [hsum]
        exact ⟨(lo - firstIdx) / q + 1, by ring⟩
    · rw [if_neg hfl, Nat.sub_self]; exact dvd_zero q
  have hstart_min : ∀ i, lo ≤ i → firstIdx ≤ i → q ∣ i - firstIdx → startIdx ≤ i := by
    intro i hlo hfi hd
    dsimp only [startIdx]
    by_cases hfl : firstIdx < lo
    · rw [if_pos hfl]
      by_cases hrem : (lo - firstIdx) % q = 0
      · simp only [hrem, beq_self_eq_true, ↓reduceIte]; exact hlo
      · have hrf : ((lo - firstIdx) % q == 0) = false := beq_false_of_ne hrem
        rw [hrf, if_neg Bool.false_ne_true]
        obtain ⟨c, hc⟩ := hd
        have hlt : (lo - firstIdx) % q < q := Nat.mod_lt _ hqpos
        have hdm := Nat.div_add_mod (lo - firstIdx) q
        have hgt : (lo - firstIdx) / q < c := by
          by_contra hle
          have : c ≤ (lo - firstIdx) / q := by omega
          have : q * c ≤ q * ((lo - firstIdx) / q) := Nat.mul_le_mul_left q this
          omega
        have hcge : (lo - firstIdx) / q + 1 ≤ c := by omega
        have hmul : q * ((lo - firstIdx) / q + 1) ≤ q * c := Nat.mul_le_mul_left q hcge
        have hexp : q * ((lo - firstIdx) / q + 1) = q * ((lo - firstIdx) / q) + q := by ring
        omega
    · rw [if_neg hfl]; exact hfi
  have hcond : (startIdx - lo ≤ t ∧ q ∣ lo + t - startIdx) ↔
      (q * q ≤ 2 * (lo + t) + 1 ∧ q ∣ 2 * (lo + t) + 1) := by
    constructor
    · rintro ⟨hle, hd⟩
      have hge_fi : firstIdx ≤ lo + t := by omega
      have hsub : lo + t - firstIdx = (lo + t - startIdx) + (startIdx - firstIdx) := by omega
      have hd1 : q ∣ lo + t - firstIdx := by rw [hsub]; exact dvd_add hd hstart_dvd
      exact ⟨by omega, (odd_dvd_iff hq3 hqodd hge_fi).mp hd1⟩
    · rintro ⟨hqqle, hd⟩
      have hge_fi : firstIdx ≤ lo + t := by omega
      have hd1 : q ∣ lo + t - firstIdx := (odd_dvd_iff hq3 hqodd hge_fi).mpr hd
      have hst : startIdx ≤ lo + t := hstart_min (lo + t) (by omega) hge_fi hd1
      have hsub : lo + t - startIdx = (lo + t - firstIdx) - (startIdx - firstIdx) := by omega
      exact ⟨by omega, by rw [hsub]; exact Nat.dvd_sub hd1 hstart_dvd⟩
  by_cases hoff : startIdx - lo < 32768
  · rw [if_pos hoff, Nat.zero_or, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        testBit_repMask q hqpos, decide_eq_true_eq]
    rw [← hcond]
    constructor
    · rintro ⟨hle, _, hd⟩
      have heq : t - (startIdx - lo) = lo + t - startIdx := by omega
      exact ⟨hle, heq ▸ hd⟩
    · rintro ⟨hle, hd⟩
      have heq : t - (startIdx - lo) = lo + t - startIdx := by omega
      exact ⟨hle, by omega, heq.symm ▸ hd⟩
  · rw [if_neg hoff, Nat.zero_testBit]
    simp only [Bool.false_eq_true, false_iff]
    rw [← hcond]
    rintro ⟨hle, _⟩
    omega

private theorem sieveSTree_testBit :
    ∀ (pt : PTree) (lo acc t : ℕ),
      checkPTree pt = true → t < 32768 →
      ((sieveSTree (buildSTree pt) lo acc).testBit t = true ↔
        acc.testBit t = true ∨ ∃ q k, PTreeMem q k pt ∧ q * q ≤ 2 * (lo + t) + 1 ∧ q ∣ 2 * (lo + t) + 1)
  | .leaf q k => fun lo acc t hchk ht => by
    have ⟨hq3, hqodd, hk⟩ := checkPTree_sound (.leaf q k) hchk q k ⟨rfl, rfl⟩
    simp only [buildSTree, forceNat_eq]
    have hleaf := leaf_sieve_testBit (lo := lo) hq3 hqodd hk ht
    have hor : ∀ (a m : ℕ),
        (sieveSTree (.leaf q m) lo a).testBit t =
          (a.testBit t || (sieveSTree (.leaf q m) lo 0).testBit t) := by
      intro a m
      unfold sieveSTree
      dsimp only
      split_ifs <;> simp [Nat.testBit_or]
    rw [hor acc (repMask q k), Bool.or_eq_true, hleaf]
    constructor
    · rintro (ha | hb)
      · exact Or.inl ha
      · exact Or.inr ⟨q, k, ⟨rfl, rfl⟩, hb⟩
    · rintro (ha | ⟨q', k', ⟨rfl, rfl⟩, hb⟩)
      · exact Or.inl ha
      · exact Or.inr hb
  | .node l r => fun lo acc t hchk ht => by
    simp only [checkPTree, Bool.and_eq_true] at hchk
    simp only [buildSTree, sieveSTree, forceNat_eq]
    rw [sieveSTree_testBit r lo _ t hchk.2 ht, sieveSTree_testBit l lo acc t hchk.1 ht]
    constructor
    · rintro ((ha | ⟨q, k, hm, hb⟩) | ⟨q, k, hm, hb⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨q, k, Or.inl hm, hb⟩
      · exact Or.inr ⟨q, k, Or.inr hm, hb⟩
    · rintro (ha | ⟨q, k, hm, hb⟩)
      · exact Or.inl (Or.inl ha)
      · rcases hm with hl | hr
        · exact Or.inl (Or.inr ⟨q, k, hl, hb⟩)
        · exact Or.inr ⟨q, k, hr, hb⟩

private theorem seg_primeMask_iff {seg t : ℕ} (hseg : seg < 59) (ht : t < 32768) :
    let lo := seg * 32768
    let initComp := if seg == 0 then 1 else 0
    let comp := sieveSTree (buildSTree oddPTree) lo initComp
    let pm := stdMasks.allM ^^^ (comp &&& stdMasks.allM)
    pm.testBit t = true ↔ (2 * (lo + t) + 1).Prime := by
  dsimp only [stdMasks]
  set lo := seg * 32768
  set initComp := if seg == 0 then 1 else 0
  set comp := sieveSTree (buildSTree oddPTree) lo initComp
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_one_shiftLeft_sub_one]
  simp only [ht, decide_true, Bool.and_true]
  have hcomp_iff : (true ^^ comp.testBit t) = true ↔ ¬ (comp.testBit t = true) := by
    cases comp.testBit t <;> decide
  rw [hcomp_iff, sieveSTree_testBit oddPTree lo initComp t oddPTree_spec_ok ht]
  have hinit : initComp.testBit t = true ↔ seg = 0 ∧ t = 0 := by
    dsimp only [initComp]
    by_cases hs0 : seg = 0
    · subst hs0
      simp only [beq_self_eq_true, ↓reduceIte, true_and]
      cases t with
      | zero => simp
      | succ m => simp [Nat.testBit_succ]
    · have hsf : (seg == 0) = false := beq_false_of_ne hs0
      simp [hsf, hs0]
  rw [hinit]
  set N := 2 * (lo + t) + 1
  constructor
  · intro hnot
    push Not at hnot
    rcases hnot with ⟨hn0, hnodvd⟩
    have hNge3 : 3 ≤ N := by
      dsimp only [N, lo]
      by_cases hs0 : seg = 0
      · have htne : t ≠ 0 := fun ht0 => hn0 hs0 ht0
        omega
      · omega
    by_contra hnp
    set q := N.minFac
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqdvd : q ∣ N := Nat.minFac_dvd N
    have hqsq : q * q ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : q ≠ 2 := by
      intro hq2
      rw [hq2] at hqdvd
      have := Nat.mod_eq_zero_of_dvd hqdvd
      dsimp only [N] at this
      omega
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    have hNle : N ≤ 3866623 := by dsimp only [N, lo]; omega
    have hqle : q ≤ 1978 := by nlinarith
    obtain ⟨k, hmem⟩ := mem_oddPTree_of_prime hqp hq3 hqle
    exact hnodvd q k hmem hqsq hqdvd
  · intro hNp
    rintro (⟨rfl, rfl⟩ | ⟨q, k, hmem, hqsq, hqdvd⟩)
    · have : N = 1 := rfl
      rw [this] at hNp
      exact Nat.not_prime_one hNp
    · have ⟨hq3, _, _⟩ := checkPTree_sound oddPTree oddPTree_spec_ok q k hmem
      rcases hNp.eq_one_or_self_of_dvd q hqdvd with h1 | h2
      · omega
      · rw [h2] at hqsq
        nlinarith

/-! ### 4. Query tree verification across all 59 segments -/

private inductive QTree
  | empty
  | leaf (n k s : ℕ)
  | node (l r : QTree)

private def GoodN (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

private def checkK (ms : Masks) (pm0 n k : ℕ) : Bool :=
  (k == 1) || (k < 65536 && (1 + pop15 ms (pm0 &&& ((1 <<< ((k + 1) / 2)) - 1)) < n))

private def runQTree (ms : Masks) (pm0 pm : ℕ) (lo acc : ℕ) : QTree → ℕ → ℕ
  | .empty, cov => cov
  | .leaf n k s, cov =>
    let x := k * n
    let cOdd := (x + 1) / 2
    if 0 < n && 0 < k && checkK ms pm0 n k && 2 ≤ x && lo < cOdd && cOdd ≤ lo + 32768 then
      if acc + pop15 ms (pm &&& ((1 <<< (cOdd - lo)) - 1)) == s * s then
        forceNat (cov ||| (1 <<< n)) id
      else cov
    else cov
  | .node l r, cov =>
    forceNat (runQTree ms pm0 pm lo acc l cov) fun cov1 =>
      runQTree ms pm0 pm lo acc r cov1

private theorem runQTree_sound (pm0 pm lo acc : ℕ)
    (hpm0 : ∀ t < 32768, pm0.testBit t = true ↔ (2 * t + 1).Prime)
    (hpm : ∀ t < 32768, pm.testBit t = true ↔ (2 * (lo + t) + 1).Prime)
    (hacc : acc = 1 + ∑ i ∈ Finset.range lo, (if (2 * i + 1).Prime then 1 else 0)) :
    ∀ (qt : QTree) (cov : ℕ),
      (∀ m, cov.testBit m = true → GoodN m) →
      ∀ m, (runQTree stdMasks pm0 pm lo acc qt cov).testBit m = true → GoodN m
  | .empty, cov, hcov, m, hm => hcov m hm
  | .leaf n k s, cov, hcov, m, hm => by
    unfold runQTree at hm
    dsimp only at hm
    split_ifs at hm with hcond hsq
    · simp only [forceNat_eq, id_eq, Nat.testBit_or, Bool.or_eq_true,
        testBit_one_shiftLeft, decide_eq_true_eq] at hm
      rcases hm with h1 | hmn
      · exact hcov m h1
      · rw [hmn]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hnpos, hkpos⟩, hkOk⟩, hx2⟩, hloc⟩, hcle⟩
        simp only [beq_iff_eq] at hsq
        have hklt : k < pr n := by
          by_cases hk1 : k = 1
          · subst hk1
            have hp : (pr n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
            have := hp.two_le; omega
          · simp only [checkK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
              decide_eq_true_eq] at hkOk
            rcases hkOk with hk1' | ⟨hklt65, hpop_lt⟩
            · exact absurd hk1' hk1
            · apply lt_pr_of_primeCounting_lt hnpos
              rw [primeCounting_eq_one_add_oddCount k (by omega)]
              have hpop := pop15_prefix_sound pm0 (m := (k + 1) / 2) (by omega)
              rw [hpop] at hpop_lt
              have hsum_eq : ∑ t ∈ Finset.range ((k + 1) / 2), (pm0.testBit t).toNat =
                  ∑ i ∈ Finset.range ((k + 1) / 2), (if (2 * i + 1).Prime then 1 else 0) := by
                apply Finset.sum_congr rfl; intro t ht
                have ht' : t < 32768 := by have := Finset.mem_range.mp ht; omega
                by_cases hp : (2 * t + 1).Prime
                · rw [if_pos hp, (hpm0 t ht').mpr hp]; rfl
                · have hf : pm0.testBit t = false :=
                    Bool.eq_false_iff.mpr (fun h => hp ((hpm0 t ht').mp h))
                  rw [if_neg hp, hf]; rfl
              omega
        have hpi : Nat.primeCounting (k * n) = s * s := by
          rw [primeCounting_eq_one_add_oddCount (k * n) hx2]
          have hsplit : (k * n + 1) / 2 = lo + ((k * n + 1) / 2 - lo) := by omega
          rw [hsplit, Finset.sum_range_add]
          have hpop := pop15_prefix_sound pm (m := (k * n + 1) / 2 - lo) (by omega)
          have hsum_eq : ∑ t ∈ Finset.range ((k * n + 1) / 2 - lo), (pm.testBit t).toNat =
              ∑ t ∈ Finset.range ((k * n + 1) / 2 - lo), (if (2 * (lo + t) + 1).Prime then 1 else 0) := by
            apply Finset.sum_congr rfl; intro t ht
            have ht' : t < 32768 := by have := Finset.mem_range.mp ht; omega
            by_cases hp : (2 * (lo + t) + 1).Prime
            · rw [if_pos hp, (hpm t ht').mpr hp]; rfl
            · have hf : pm.testBit t = false :=
                Bool.eq_false_iff.mpr (fun h => hp ((hpm t ht').mp h))
              rw [if_neg hp, hf]; rfl
          rw [hpop, hsum_eq] at hsq
          omega
        exact ⟨k, hkpos, hklt, ⟨s, hpi⟩⟩
    · exact hcov m hm
    · exact hcov m hm
  | .node l r, cov, hcov, m, hm => by
    unfold runQTree at hm
    simp only [forceNat_eq] at hm
    have hcov1 := runQTree_sound pm0 pm lo acc hpm0 hpm hacc l cov hcov
    exact runQTree_sound pm0 pm lo acc hpm0 hpm hacc r _ hcov1 m hm

private def qSeg0 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 2 1 1) (QTree.node (QTree.leaf 3 3 2) (QTree.leaf 4 2 2))) (QTree.node (QTree.leaf 5 2 2) (QTree.node (QTree.leaf 6 4 3) (QTree.leaf 7 1 2)))) (QTree.node (QTree.node (QTree.leaf 8 1 2) (QTree.node (QTree.leaf 9 1 2) (QTree.leaf 10 1 2))) (QTree.node (QTree.leaf 11 5 4) (QTree.node (QTree.leaf 12 2 3) (QTree.leaf 13 2 3))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 14 2 3) (QTree.node (QTree.leaf 15 28 9) (QTree.leaf 16 34 10))) (QTree.node (QTree.leaf 17 9 6) (QTree.node (QTree.leaf 18 3 4) (QTree.leaf 19 3 4)))) (QTree.node (QTree.node (QTree.leaf 20 5 5) (QTree.node (QTree.leaf 21 20 9) (QTree.leaf 22 7 6))) (QTree.node (QTree.leaf 23 1 3) (QTree.node (QTree.leaf 24 1 3) (QTree.leaf 25 1 3)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 26 1 3) (QTree.node (QTree.leaf 27 1 3) (QTree.leaf 28 1 3))) (QTree.node (QTree.leaf 29 2 4) (QTree.node (QTree.leaf 30 14 9) (QTree.leaf 31 5 6)))) (QTree.node (QTree.node (QTree.leaf 32 17 10) (QTree.node (QTree.leaf 33 3 5) (QTree.leaf 34 16 10))) (QTree.node (QTree.leaf 35 12 9) (QTree.node (QTree.leaf 36 23 12) (QTree.leaf 37 18 11))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 38 4 6) (QTree.node (QTree.leaf 39 4 6) (QTree.leaf 40 30 14))) (QTree.node (QTree.leaf 41 46 17) (QTree.node (QTree.leaf 42 10 9) (QTree.leaf 43 50 18)))) (QTree.node (QTree.node (QTree.leaf 44 23 13) (QTree.node (QTree.leaf 45 36 16) (QTree.leaf 46 18 12))) (QTree.node (QTree.leaf 47 40 17) (QTree.node (QTree.leaf 48 14 11) (QTree.leaf 49 2 5))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 50 2 5) (QTree.node (QTree.leaf 51 3 6) (QTree.leaf 52 3 6))) (QTree.node (QTree.leaf 53 1 4) (QTree.node (QTree.leaf 54 1 4) (QTree.leaf 55 1 4)))) (QTree.node (QTree.node (QTree.leaf 56 1 4) (QTree.node (QTree.leaf 57 1 4) (QTree.leaf 58 1 4))) (QTree.node (QTree.leaf 59 32 17) (QTree.node (QTree.leaf 60 7 9) (QTree.leaf 61 11 11))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 62 68 24) (QTree.node (QTree.leaf 63 19 14) (QTree.leaf 64 79 26))) (QTree.node (QTree.leaf 65 29 17) (QTree.node (QTree.leaf 66 267 45) (QTree.leaf 67 10 11)))) (QTree.node (QTree.node (QTree.leaf 68 8 10) (QTree.node (QTree.leaf 69 12 12) (QTree.leaf 70 6 9))) (QTree.node (QTree.leaf 71 115 32) (QTree.node (QTree.leaf 72 53 23) (QTree.leaf 73 185 40)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 74 9 11) (QTree.node (QTree.leaf 75 16 14) (QTree.leaf 76 2 6))) (QTree.node (QTree.leaf 77 2 6) (QTree.node (QTree.leaf 78 2 6) (QTree.leaf 79 64 26)))) (QTree.node (QTree.node (QTree.leaf 80 15 14) (QTree.node (QTree.leaf 81 20 16) (QTree.leaf 82 23 17))) (QTree.node (QTree.leaf 83 8 11) (QTree.node (QTree.leaf 84 5 9) (QTree.leaf 85 142 38))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 86 25 18) (QTree.node (QTree.leaf 87 280 52) (QTree.leaf 88 137 38))) (QTree.node (QTree.leaf 89 161 41) (QTree.node (QTree.leaf 90 18 16) (QTree.leaf 91 6 10)))) (QTree.node (QTree.node (QTree.leaf 92 9 12) (QTree.node (QTree.leaf 93 41 23) (QTree.leaf 94 20 17))) (QTree.node (QTree.leaf 95 7 11) (QTree.node (QTree.leaf 96 7 11) (QTree.leaf 97 1 5)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 98 1 5) (QTree.node (QTree.leaf 99 1 5) (QTree.leaf 100 1 5))) (QTree.node (QTree.leaf 101 10 13) (QTree.node (QTree.leaf 102 14 15) (QTree.leaf 103 37 23)))) (QTree.node (QTree.node (QTree.leaf 104 3 8) (QTree.node (QTree.leaf 105 4 9) (QTree.leaf 106 23 19))) (QTree.node (QTree.leaf 107 134 41) (QTree.node (QTree.leaf 108 15 16) (QTree.leaf 109 5 10))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 110 59 29) (QTree.node (QTree.leaf 111 6 11) (QTree.leaf 112 6 11))) (QTree.node (QTree.leaf 113 19 18) (QTree.node (QTree.leaf 114 2 7) (QTree.leaf 115 48 27)))) (QTree.node (QTree.node (QTree.leaf 116 104 38) (QTree.node (QTree.leaf 117 36 24) (QTree.leaf 118 16 17))) (QTree.node (QTree.leaf 119 12 15) (QTree.node (QTree.leaf 120 10 14) (QTree.leaf 121 238 56)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 122 20 19) (QTree.node (QTree.leaf 123 31 23) (QTree.leaf 124 34 24))) (QTree.node (QTree.leaf 125 56 30) (QTree.node (QTree.leaf 126 133 44) (QTree.leaf 127 30 23)))) (QTree.node (QTree.node (QTree.leaf 128 112 41) (QTree.node (QTree.leaf 129 77 35) (QTree.leaf 130 354 69))) (QTree.node (QTree.leaf 131 92 38) (QTree.node (QTree.leaf 132 140 46) (QTree.leaf 133 5 11))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 134 5 11) (QTree.node (QTree.leaf 135 12 16) (QTree.leaf 136 4 10))) (QTree.node (QTree.leaf 137 88 38) (QTree.node (QTree.leaf 138 6 12) (QTree.leaf 139 309 67)))) (QTree.node (QTree.node (QTree.leaf 140 3 9) (QTree.node (QTree.leaf 141 27 23) (QTree.leaf 142 70 35))) (QTree.node (QTree.leaf 143 15 18) (QTree.node (QTree.leaf 144 69 35) (QTree.leaf 145 13 17))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 146 153 50) (QTree.node (QTree.leaf 147 21 21) (QTree.leaf 148 119 45))) (QTree.node (QTree.leaf 149 76 37) (QTree.node (QTree.leaf 150 8 14) (QTree.leaf 151 1 6)))) (QTree.node (QTree.node (QTree.leaf 152 1 6) (QTree.node (QTree.leaf 153 1 6) (QTree.leaf 154 1 6))) (QTree.node (QTree.leaf 155 1 6) (QTree.node (QTree.leaf 156 1 6) (QTree.leaf 157 12 17))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 158 32 26) (QTree.node (QTree.leaf 159 24 23) (QTree.leaf 160 180 56))) (QTree.node (QTree.leaf 161 89 41) (QTree.node (QTree.leaf 162 10 16) (QTree.leaf 163 31 26)))) (QTree.node (QTree.node (QTree.leaf 165 13 18) (QTree.node (QTree.leaf 166 4 11) (QTree.leaf 167 4 11))) (QTree.node (QTree.leaf 168 4 11) (QTree.node (QTree.leaf 169 67 37) (QTree.leaf 170 71 38)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 171 7 14) (QTree.node (QTree.leaf 172 322 75) (QTree.leaf 173 22 23))) (QTree.node (QTree.leaf 174 140 52) (QTree.node (QTree.leaf 175 40 30) (QTree.leaf 176 105 46)))) (QTree.node (QTree.node (QTree.leaf 177 64 37) (QTree.node (QTree.leaf 178 99 45) (QTree.leaf 179 12 18))) (QTree.node (QTree.leaf 180 9 16) (QTree.node (QTree.leaf 181 3 10) (QTree.leaf 182 3 10))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 183 15 20) (QTree.node (QTree.leaf 184 30 27) (QTree.leaf 185 73 40))) (QTree.node (QTree.leaf 186 120 50) (QTree.node (QTree.leaf 187 154 56) (QTree.leaf 188 10 17)))) (QTree.node (QTree.node (QTree.leaf 189 159 57) (QTree.node (QTree.leaf 190 46 33) (QTree.leaf 191 20 23))) (QTree.node (QTree.leaf 192 59 37) (QTree.node (QTree.leaf 193 16 21) (QTree.leaf 194 115 50))))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 195 11 18) (QTree.node (QTree.leaf 196 14 20) (QTree.leaf 197 177 61))) (QTree.node (QTree.leaf 198 89 45) (QTree.node (QTree.leaf 199 6 14) (QTree.leaf 200 6 14)))) (QTree.node (QTree.node (QTree.leaf 201 19 23) (QTree.node (QTree.leaf 202 5 13) (QTree.leaf 203 91 46))) (QTree.node (QTree.leaf 204 7 15) (QTree.node (QTree.leaf 205 95 47) (QTree.leaf 206 99 48))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 207 4 12) (QTree.node (QTree.leaf 208 58 38) (QTree.leaf 209 9 17))) (QTree.node (QTree.leaf 210 2 9) (QTree.node (QTree.leaf 211 13 20) (QTree.leaf 212 18 23)))) (QTree.node (QTree.node (QTree.leaf 213 216 69) (QTree.node (QTree.leaf 214 67 41) (QTree.leaf 215 10 18))) (QTree.node (QTree.leaf 216 46 35) (QTree.node (QTree.leaf 217 94 48) (QTree.leaf 218 197 67)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 219 102 50) (QTree.node (QTree.leaf 220 84 46) (QTree.leaf 221 3 11))) (QTree.node (QTree.leaf 222 3 11) (QTree.node (QTree.leaf 223 3 11) (QTree.leaf 224 3 11)))) (QTree.node (QTree.node (QTree.leaf 225 60 40) (QTree.node (QTree.leaf 226 133 57) (QTree.leaf 227 1 7))) (QTree.node (QTree.leaf 228 1 7) (QTree.node (QTree.leaf 229 12 20) (QTree.leaf 230 24 27))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 231 43 35) (QTree.node (QTree.leaf 232 52 38) (QTree.leaf 233 129 57))) (QTree.node (QTree.leaf 234 18 24) (QTree.node (QTree.leaf 235 8 17) (QTree.leaf 236 8 17)))) (QTree.node (QTree.node (QTree.leaf 237 57 40) (QTree.node (QTree.leaf 238 6 15) (QTree.leaf 239 5 14))) (QTree.node (QTree.leaf 240 5 14) (QTree.node (QTree.leaf 241 47 37) (QTree.leaf 242 119 56))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 243 59 41) (QTree.node (QTree.leaf 244 10 19) (QTree.leaf 245 194 70))) (QTree.node (QTree.leaf 246 49 38) (QTree.node (QTree.leaf 248 17 24) (QTree.leaf 249 135 60)))) (QTree.node (QTree.node (QTree.leaf 250 28 30) (QTree.node (QTree.leaf 251 89 50) (QTree.leaf 252 226 76))) (QTree.node (QTree.leaf 253 4 13) (QTree.node (QTree.leaf 254 15 23) (QTree.leaf 255 50 39))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 256 56 41) (QTree.node (QTree.leaf 257 12 21) (QTree.leaf 258 103 54))) (QTree.node (QTree.leaf 259 68 45) (QTree.node (QTree.leaf 260 177 69) (QTree.leaf 261 149 64)))) (QTree.node (QTree.node (QTree.leaf 262 46 38) (QTree.node (QTree.leaf 263 67 45) (QTree.leaf 264 70 46))) (QTree.node (QTree.leaf 265 57 42) (QTree.node (QTree.leaf 266 19 26) (QTree.leaf 267 66 45)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 268 8 18) (QTree.node (QTree.leaf 269 7 17) (QTree.leaf 270 6 16))) (QTree.node (QTree.leaf 271 2 10) (QTree.node (QTree.leaf 272 2 10) (QTree.leaf 273 2 10)))) (QTree.node (QTree.node (QTree.leaf 274 44 38) (QTree.node (QTree.leaf 276 3 12) (QTree.leaf 277 194 74))) (QTree.node (QTree.leaf 279 80 50) (QTree.node (QTree.leaf 280 25 30) (QTree.leaf 281 15 24))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 282 23 29) (QTree.node (QTree.leaf 283 90 53) (QTree.leaf 284 35 35))) (QTree.node (QTree.leaf 285 53 42) (QTree.node (QTree.leaf 286 78 50) (QTree.leaf 287 42 38)))) (QTree.node (QTree.node (QTree.leaf 288 81 51) (QTree.node (QTree.leaf 289 92 54) (QTree.leaf 290 77 50))) (QTree.node (QTree.leaf 292 95 55) (QTree.node (QTree.leaf 293 13 23) (QTree.leaf 294 41 38)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 295 22 29) (QTree.node (QTree.leaf 297 181 74) (QTree.leaf 298 38 37))) (QTree.node (QTree.leaf 299 4 14) (QTree.node (QTree.leaf 300 4 14) (QTree.leaf 301 14 24)))) (QTree.node (QTree.node (QTree.leaf 302 88 54) (QTree.node (QTree.leaf 303 25 31) (QTree.leaf 305 8 19))) (QTree.node (QTree.leaf 306 37 37) (QTree.node (QTree.leaf 307 7 18) (QTree.leaf 308 60 46))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 309 21 29) (QTree.node (QTree.leaf 310 72 50) (QTree.leaf 311 1 8))) (QTree.node (QTree.leaf 312 1 8) (QTree.node (QTree.leaf 313 59 46) (QTree.leaf 314 6 17)))) (QTree.node (QTree.node (QTree.leaf 315 115 62) (QTree.node (QTree.leaf 316 16 26) (QTree.leaf 317 12 23))) (QTree.node (QTree.leaf 318 12 23) (QTree.node (QTree.leaf 319 70 50) (QTree.leaf 320 90 56)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 322 172 75) (QTree.node (QTree.leaf 324 5 16) (QTree.leaf 326 37 38))) (QTree.node (QTree.leaf 327 39 39) (QTree.node (QTree.leaf 329 62 48) (QTree.leaf 330 56 46)))) (QTree.node (QTree.node (QTree.leaf 331 2 11) (QTree.node (QTree.leaf 332 2 11) (QTree.leaf 333 2 11))) (QTree.node (QTree.leaf 334 2 11) (QTree.node (QTree.leaf 335 2 11) (QTree.leaf 336 2 11))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 337 3 13) (QTree.node (QTree.leaf 338 66 50) (QTree.leaf 339 168 76))) (QTree.node (QTree.leaf 341 114 64) (QTree.node (QTree.leaf 342 49 44) (QTree.leaf 343 8 20)))) (QTree.node (QTree.node (QTree.leaf 344 161 75) (QTree.node (QTree.leaf 345 16 27) (QTree.leaf 346 11 23))) (QTree.node (QTree.leaf 347 11 23) (QTree.node (QTree.leaf 348 70 52) (QTree.leaf 349 48 44))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 350 20 30) (QTree.node (QTree.leaf 351 12 24) (QTree.leaf 352 122 67))) (QTree.node (QTree.leaf 353 166 77) (QTree.node (QTree.leaf 354 32 37) (QTree.leaf 355 23 32)))) (QTree.node (QTree.node (QTree.leaf 356 125 68) (QTree.node (QTree.leaf 357 4 15) (QTree.leaf 358 6 18))) (QTree.node (QTree.leaf 359 116 66) (QTree.node (QTree.leaf 360 62 50) (QTree.leaf 361 14 26))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 362 51 46) (QTree.node (QTree.leaf 364 118 67) (QTree.leaf 365 37 40))) (QTree.node (QTree.leaf 366 61 50) (QTree.node (QTree.leaf 367 48 45) (QTree.leaf 368 15 27)))) (QTree.node (QTree.node (QTree.leaf 371 22 32) (QTree.node (QTree.leaf 372 60 50) (QTree.leaf 374 77 56))) (QTree.node (QTree.leaf 375 34 39) (QTree.node (QTree.leaf 376 5 17) (QTree.leaf 377 5 17)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 378 155 77) (QTree.node (QTree.leaf 379 76 56) (QTree.leaf 380 23 33))) (QTree.node (QTree.leaf 381 10 23) (QTree.node (QTree.leaf 382 10 23) (QTree.leaf 383 11 24)))) (QTree.node (QTree.node (QTree.leaf 384 75 56) (QTree.node (QTree.leaf 385 48 46) (QTree.leaf 386 8 21))) (QTree.node (QTree.leaf 388 151 77) (QTree.node (QTree.leaf 389 13 26) (QTree.leaf 390 118 69))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 391 68 54) (QTree.node (QTree.leaf 392 7 20) (QTree.leaf 393 47 46))) (QTree.node (QTree.leaf 394 109 67) (QTree.node (QTree.leaf 397 40 43) (QTree.leaf 398 3 14)))) (QTree.node (QTree.node (QTree.leaf 399 3 14) (QTree.node (QTree.leaf 400 3 14) (QTree.leaf 401 134 74))) (QTree.node (QTree.node (QTree.leaf 402 30 38) (QTree.leaf 404 133 74)) (QTree.node (QTree.leaf 405 4 16) (QTree.leaf 406 55 50)))))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 407 89 62) (QTree.node (QTree.leaf 409 65 54) (QTree.leaf 410 85 61))) (QTree.node (QTree.leaf 413 59 52) (QTree.node (QTree.leaf 414 2 12) (QTree.leaf 415 81 60)))) (QTree.node (QTree.node (QTree.leaf 416 29 38) (QTree.node (QTree.leaf 417 103 67) (QTree.leaf 418 93 64))) (QTree.node (QTree.leaf 419 1 9) (QTree.node (QTree.leaf 420 1 9) (QTree.leaf 421 12 26))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 422 32 40) (QTree.node (QTree.leaf 423 9 23) (QTree.leaf 424 9 23))) (QTree.node (QTree.leaf 425 30 39) (QTree.node (QTree.leaf 426 108 69) (QTree.leaf 428 94 65)))) (QTree.node (QTree.node (QTree.leaf 429 5 18) (QTree.node (QTree.leaf 430 5 18) (QTree.leaf 431 28 38))) (QTree.node (QTree.leaf 432 23 35) (QTree.node (QTree.leaf 434 47 48) (QTree.leaf 435 56 52)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 437 20 33) (QTree.node (QTree.leaf 438 51 50) (QTree.leaf 440 42 46))) (QTree.node (QTree.leaf 441 7 21) (QTree.node (QTree.leaf 442 68 57) (QTree.leaf 443 55 52)))) (QTree.node (QTree.node (QTree.leaf 445 100 68) (QTree.node (QTree.leaf 447 27 38) (QTree.leaf 448 32 41))) (QTree.node (QTree.leaf 450 30 40) (QTree.node (QTree.leaf 451 102 69) (QTree.leaf 452 126 76))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 453 25 37) (QTree.node (QTree.leaf 454 122 75) (QTree.leaf 457 6 20))) (QTree.node (QTree.leaf 458 6 20) (QTree.node (QTree.leaf 460 12 27) (QTree.leaf 462 40 46)))) (QTree.node (QTree.node (QTree.leaf 463 14 29) (QTree.node (QTree.leaf 464 26 38) (QTree.leaf 465 48 50))) (QTree.node (QTree.leaf 466 102 70) (QTree.node (QTree.leaf 467 34 43) (QTree.leaf 468 9 24))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 470 4 17) (QTree.node (QTree.leaf 471 4 17) (QTree.leaf 472 4 17))) (QTree.node (QTree.leaf 473 21 35) (QTree.node (QTree.leaf 474 131 79) (QTree.leaf 475 41 47)))) (QTree.node (QTree.node (QTree.leaf 476 3 15) (QTree.node (QTree.leaf 477 8 23) (QTree.leaf 478 30 41))) (QTree.node (QTree.leaf 479 84 65) (QTree.node (QTree.leaf 480 60 56) (QTree.leaf 482 25 38))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 483 75 62) (QTree.node (QTree.leaf 485 46 50) (QTree.leaf 486 38 46))) (QTree.node (QTree.leaf 488 5 19) (QTree.node (QTree.leaf 489 91 68) (QTree.leaf 490 97 70)))) (QTree.node (QTree.node (QTree.leaf 491 71 61) (QTree.node (QTree.leaf 493 109 74) (QTree.leaf 496 45 50))) (QTree.node (QTree.leaf 497 20 35) (QTree.node (QTree.leaf 498 70 61) (QTree.leaf 499 13 29)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 500 14 30) (QTree.node (QTree.leaf 504 113 76) (QTree.leaf 505 2 13))) (QTree.node (QTree.leaf 506 2 13) (QTree.node (QTree.leaf 507 44 50) (QTree.leaf 509 122 79)))) (QTree.node (QTree.node (QTree.leaf 510 25 39) (QTree.node (QTree.leaf 511 90 69) (QTree.leaf 512 28 41))) (QTree.node (QTree.leaf 513 36 46) (QTree.node (QTree.leaf 514 6 21) (QTree.leaf 517 89 69))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 518 34 45) (QTree.node (QTree.leaf 519 18 34) (QTree.leaf 523 19 35))) (QTree.node (QTree.leaf 524 23 38) (QTree.node (QTree.leaf 525 69 62) (QTree.leaf 527 8 24)))) (QTree.node (QTree.node (QTree.leaf 528 35 46) (QTree.node (QTree.leaf 531 24 39) (QTree.leaf 532 101 74))) (QTree.node (QTree.leaf 534 33 45) (QTree.node (QTree.leaf 535 86 69) (QTree.leaf 536 4 18)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 537 4 18) (QTree.node (QTree.leaf 538 4 18) (QTree.leaf 540 3 16))) (QTree.node (QTree.leaf 541 1 10) (QTree.node (QTree.leaf 542 1 10) (QTree.leaf 543 1 10)))) (QTree.node (QTree.node (QTree.leaf 544 1 10) (QTree.node (QTree.leaf 545 1 10) (QTree.leaf 546 1 10))) (QTree.node (QTree.leaf 548 22 38) (QTree.node (QTree.leaf 549 5 20) (QTree.leaf 551 89 71))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 552 10 27) (QTree.node (QTree.leaf 554 97 74) (QTree.leaf 558 40 50))) (QTree.node (QTree.leaf 560 33 46) (QTree.node (QTree.leaf 561 82 69) (QTree.leaf 562 9 26)))) (QTree.node (QTree.node (QTree.leaf 563 24 40) (QTree.node (QTree.leaf 566 45 53) (QTree.leaf 567 53 57))) (QTree.node (QTree.leaf 568 81 69) (QTree.node (QTree.leaf 569 41 51) (QTree.leaf 571 97 75)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 572 39 50) (QTree.node (QTree.leaf 574 21 38) (QTree.leaf 575 63 62))) (QTree.node (QTree.leaf 576 50 56) (QTree.node (QTree.leaf 577 6 22) (QTree.leaf 578 46 54)))) (QTree.node (QTree.node (QTree.leaf 580 42 52) (QTree.node (QTree.leaf 581 26 42) (QTree.leaf 583 14 32))) (QTree.node (QTree.leaf 586 64 63) (QTree.node (QTree.leaf 587 23 40) (QTree.leaf 589 66 64))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 590 11 29) (QTree.node (QTree.leaf 591 59 61) (QTree.leaf 596 19 37))) (QTree.node (QTree.leaf 597 2 14) (QTree.node (QTree.leaf 598 2 14) (QTree.leaf 599 2 14)))) (QTree.node (QTree.node (QTree.leaf 600 2 14) (QTree.node (QTree.leaf 601 10 28) (QTree.leaf 602 7 24))) (QTree.node (QTree.leaf 603 20 38) (QTree.node (QTree.leaf 604 44 54) (QTree.leaf 607 21 39))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 609 40 52) (QTree.node (QTree.leaf 610 4 19) (QTree.leaf 612 53 59))) (QTree.node (QTree.leaf 613 80 71) (QTree.node (QTree.leaf 614 22 40) (QTree.leaf 616 30 46)))) (QTree.node (QTree.node (QTree.leaf 617 5 21) (QTree.node (QTree.leaf 618 33 48) (QTree.leaf 619 65 65))) (QTree.node (QTree.leaf 620 36 50) (QTree.node (QTree.leaf 621 16 35) (QTree.leaf 623 23 41))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 624 81 72) (QTree.node (QTree.leaf 625 86 74) (QTree.leaf 626 46 56))) (QTree.node (QTree.leaf 627 3 17) (QTree.node (QTree.leaf 628 3 17) (QTree.leaf 629 3 17)))) (QTree.node (QTree.node (QTree.leaf 630 73 69) (QTree.node (QTree.leaf 631 66 66) (QTree.leaf 632 8 26))) (QTree.node (QTree.leaf 633 42 54) (QTree.node (QTree.leaf 634 6 23) (QTree.leaf 635 6 23)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 636 6 23) (QTree.node (QTree.leaf 637 29 46) (QTree.leaf 638 35 50))) (QTree.node (QTree.leaf 639 72 69) (QTree.node (QTree.leaf 640 45 56) (QTree.leaf 641 67 67)))) (QTree.node (QTree.node (QTree.leaf 643 21 40) (QTree.node (QTree.leaf 644 86 75) (QTree.leaf 648 36 51))) (QTree.node (QTree.leaf 649 10 29) (QTree.node (QTree.leaf 651 90 77) (QTree.leaf 657 34 50))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 658 31 48) (QTree.node (QTree.leaf 659 59 64) (QTree.leaf 660 28 46))) (QTree.node (QTree.leaf 661 1 11) (QTree.node (QTree.leaf 662 1 11) (QTree.leaf 663 1 11)))) (QTree.node (QTree.node (QTree.leaf 664 1 11) (QTree.node (QTree.leaf 665 1 11) (QTree.leaf 666 1 11))) (QTree.node (QTree.node (QTree.leaf 667 1 11) (QTree.leaf 668 1 11)) (QTree.node (QTree.leaf 669 1 11) (QTree.leaf 670 1 11))))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 671 1 11) (QTree.node (QTree.leaf 672 1 11) (QTree.leaf 675 20 40))) (QTree.node (QTree.leaf 676 33 50) (QTree.node (QTree.leaf 677 33 50) (QTree.leaf 678 84 76)))) (QTree.node (QTree.node (QTree.leaf 679 70 70) (QTree.node (QTree.leaf 682 57 64) (QTree.leaf 683 44 57))) (QTree.node (QTree.leaf 684 27 46) (QTree.node (QTree.leaf 686 4 20) (QTree.leaf 687 4 20))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 689 78 74) (QTree.node (QTree.leaf 690 8 27) (QTree.leaf 693 87 78))) (QTree.node (QTree.leaf 694 45 58) (QTree.node (QTree.leaf 695 75 73) (QTree.leaf 696 35 52)))) (QTree.node (QTree.node (QTree.leaf 697 50 61) (QTree.node (QTree.leaf 698 24 44) (QTree.leaf 699 43 57))) (QTree.node (QTree.leaf 700 10 30) (QTree.node (QTree.leaf 702 6 24) (QTree.leaf 704 61 67)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 705 46 59) (QTree.node (QTree.leaf 706 83 77) (QTree.leaf 707 33 51))) (QTree.node (QTree.leaf 708 16 37) (QTree.node (QTree.leaf 709 17 38) (QTree.leaf 710 14 35)))) (QTree.node (QTree.node (QTree.leaf 711 19 40) (QTree.node (QTree.leaf 714 2 15) (QTree.leaf 715 3 18))) (QTree.node (QTree.leaf 716 3 18) (QTree.node (QTree.leaf 717 3 18) (QTree.leaf 718 58 66))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 719 64 69) (QTree.node (QTree.leaf 720 31 50) (QTree.leaf 721 9 29))) (QTree.node (QTree.leaf 722 7 26) (QTree.node (QTree.leaf 728 59 67) (QTree.leaf 729 32 51)))) (QTree.node (QTree.node (QTree.leaf 730 38 55) (QTree.node (QTree.leaf 733 41 57) (QTree.leaf 734 24 45))) (QTree.node (QTree.leaf 739 25 46) (QTree.node (QTree.leaf 742 11 32) (QTree.leaf 743 66 71))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 744 30 50) (QTree.node (QTree.leaf 747 45 60) (QTree.leaf 748 83 79))) (QTree.node (QTree.leaf 749 26 47) (QTree.node (QTree.leaf 750 17 39) (QTree.leaf 751 8 28)))) (QTree.node (QTree.node (QTree.leaf 754 16 38) (QTree.node (QTree.leaf 755 15 37) (QTree.leaf 757 71 74))) (QTree.node (QTree.leaf 758 38 56) (QTree.node (QTree.leaf 761 5 23) (QTree.leaf 762 5 23))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 763 5 23) (QTree.node (QTree.leaf 764 5 23) (QTree.leaf 766 23 45))) (QTree.node (QTree.leaf 767 56 67) (QTree.node (QTree.leaf 770 24 46) (QTree.leaf 771 4 21)))) (QTree.node (QTree.node (QTree.leaf 772 4 21) (QTree.node (QTree.leaf 773 6 25) (QTree.leaf 778 67 73))) (QTree.node (QTree.leaf 779 25 47) (QTree.node (QTree.leaf 780 59 69) (QTree.leaf 782 34 54)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 783 77 78) (QTree.node (QTree.leaf 786 31 52) (QTree.leaf 791 38 57))) (QTree.node (QTree.leaf 793 58 69) (QTree.node (QTree.leaf 794 20 43) (QTree.leaf 795 19 42)))) (QTree.node (QTree.node (QTree.leaf 796 18 41) (QTree.node (QTree.leaf 797 16 39) (QTree.leaf 798 21 44))) (QTree.node (QTree.leaf 800 36 56) (QTree.node (QTree.leaf 801 22 45) (QTree.leaf 802 67 74))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 803 23 46) (QTree.node (QTree.leaf 804 15 38) (QTree.leaf 805 45 62))) (QTree.node (QTree.leaf 807 57 69) (QTree.node (QTree.leaf 809 14 37) (QTree.leaf 810 2 16)))) (QTree.node (QTree.node (QTree.leaf 811 8 29) (QTree.node (QTree.leaf 812 30 52) (QTree.leaf 813 3 19))) (QTree.node (QTree.leaf 817 76 79) (QTree.node (QTree.leaf 823 35 56) (QTree.leaf 826 52 67)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 827 1 12) (QTree.node (QTree.leaf 828 1 12) (QTree.leaf 830 42 61))) (QTree.node (QTree.leaf 837 70 77) (QTree.node (QTree.leaf 839 18 42) (QTree.leaf 840 22 46)))) (QTree.node (QTree.node (QTree.leaf 842 6 26) (QTree.node (QTree.leaf 843 5 24) (QTree.leaf 844 16 40))) (QTree.node (QTree.leaf 847 34 56) (QTree.node (QTree.leaf 849 30 53) (QTree.leaf 850 15 39))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 852 54 69) (QTree.node (QTree.leaf 853 63 74) (QTree.leaf 856 47 65))) (QTree.node (QTree.leaf 858 26 50) (QTree.node (QTree.leaf 859 26 50) (QTree.leaf 861 14 38)))) (QTree.node (QTree.node (QTree.leaf 862 14 38) (QTree.node (QTree.leaf 864 27 51) (QTree.leaf 867 62 74))) (QTree.node (QTree.leaf 868 53 69) (QTree.node (QTree.leaf 870 28 52) (QTree.leaf 871 13 37)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 874 10 33) (QTree.node (QTree.leaf 875 8 30) (QTree.leaf 880 21 46))) (QTree.node (QTree.leaf 881 20 45) (QTree.node (QTree.leaf 882 19 44) (QTree.leaf 884 34 57)))) (QTree.node (QTree.node (QTree.leaf 885 52 69) (QTree.node (QTree.leaf 886 30 54) (QTree.leaf 887 70 79))) (QTree.node (QTree.leaf 890 50 68) (QTree.node (QTree.leaf 893 25 50) (QTree.leaf 894 39 61))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 896 16 41) (QTree.node (QTree.leaf 900 15 40) (QTree.leaf 901 36 59))) (QTree.node (QTree.leaf 902 51 69) (QTree.node (QTree.leaf 903 11 35) (QTree.leaf 904 63 76)))) (QTree.node (QTree.node (QTree.leaf 907 9 32) (QTree.node (QTree.leaf 908 61 75) (QTree.leaf 911 14 39))) (QTree.node (QTree.leaf 913 68 79) (QTree.node (QTree.leaf 914 3 20) (QTree.leaf 915 3 20))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 916 3 20) (QTree.node (QTree.leaf 919 55 72) (QTree.leaf 920 6 27))) (QTree.node (QTree.leaf 924 20 46) (QTree.node (QTree.leaf 926 7 29) (QTree.leaf 927 7 29)))) (QTree.node (QTree.node (QTree.leaf 928 13 38) (QTree.node (QTree.leaf 929 31 56) (QTree.leaf 930 24 50))) (QTree.node (QTree.leaf 931 18 44) (QTree.node (QTree.leaf 932 51 70) (QTree.leaf 934 17 43))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 936 54 72) (QTree.node (QTree.leaf 937 26 52) (QTree.leaf 939 32 57))) (QTree.node (QTree.leaf 940 2 17) (QTree.node (QTree.leaf 941 2 17) (QTree.leaf 942 2 17)))) (QTree.node (QTree.node (QTree.leaf 943 2 17) (QTree.node (QTree.leaf 944 2 17) (QTree.leaf 945 62 77))) (QTree.node (QTree.leaf 947 8 31) (QTree.node (QTree.leaf 951 4 23) (QTree.leaf 952 4 23)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 953 4 23) (QTree.node (QTree.leaf 954 4 23) (QTree.leaf 955 4 23))) (QTree.node (QTree.leaf 956 15 41) (QTree.node (QTree.leaf 957 63 78) (QTree.leaf 958 42 65)))) (QTree.node (QTree.node (QTree.leaf 960 30 56) (QTree.node (QTree.leaf 965 14 40) (QTree.leaf 967 66 80))) (QTree.node (QTree.leaf 970 23 50) (QTree.node (QTree.leaf 971 9 33) (QTree.leaf 972 19 46))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 976 44 67) (QTree.node (QTree.leaf 977 55 74) (QTree.leaf 979 18 45))) (QTree.node (QTree.leaf 981 13 39) (QTree.node (QTree.leaf 982 58 76) (QTree.leaf 983 33 59)))) (QTree.node (QTree.node (QTree.leaf 987 38 63) (QTree.node (QTree.leaf 989 56 75) (QTree.leaf 993 29 56))) (QTree.node (QTree.node (QTree.leaf 994 10 35) (QTree.leaf 996 35 61)) (QTree.node (QTree.leaf 997 39 64) (QTree.leaf 1000 7 30))))))))))
private def qSeg1 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 164 570 95) (QTree.leaf 275 317 92)) (QTree.node (QTree.leaf 296 323 96) (QTree.leaf 304 376 104))) (QTree.node (QTree.node (QTree.leaf 323 296 96) (QTree.leaf 328 285 95)) (QTree.node (QTree.leaf 369 198 85) (QTree.leaf 373 228 91)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 396 180 84) (QTree.leaf 403 163 81)) (QTree.node (QTree.leaf 408 161 81) (QTree.leaf 412 173 84))) (QTree.node (QTree.node (QTree.leaf 449 218 97) (QTree.leaf 456 205 95)) (QTree.node (QTree.leaf 484 155 86) (QTree.node (QTree.leaf 487 179 92) (QTree.leaf 492 190 95)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 495 144 84) (QTree.leaf 501 174 92)) (QTree.node (QTree.leaf 502 142 84) (QTree.leaf 508 225 104))) (QTree.node (QTree.node (QTree.leaf 521 144 86) (QTree.leaf 522 167 92)) (QTree.node (QTree.leaf 529 198 100) (QTree.node (QTree.leaf 530 189 98) (QTree.leaf 533 192 99))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 550 199 102) (QTree.leaf 553 177 97)) (QTree.node (QTree.leaf 570 164 95) (QTree.leaf 573 191 102))) (QTree.node (QTree.node (QTree.leaf 584 217 109) (QTree.leaf 585 149 92)) (QTree.node (QTree.leaf 593 147 92) (QTree.node (QTree.leaf 594 120 84) (QTree.leaf 605 124 86))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 608 188 104) (QTree.leaf 615 152 95)) (QTree.node (QTree.leaf 646 148 96) (QTree.leaf 654 109 84))) (QTree.node (QTree.node (QTree.leaf 656 156 99) (QTree.leaf 674 123 90)) (QTree.node (QTree.leaf 681 128 92) (QTree.node (QTree.leaf 685 185 109) (QTree.leaf 692 103 84))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 703 124 92) (QTree.leaf 724 168 107)) (QTree.node (QTree.leaf 732 122 93) (QTree.leaf 738 99 85))) (QTree.node (QTree.node (QTree.leaf 745 117 92) (QTree.leaf 746 114 91)) (QTree.node (QTree.leaf 752 152 104) (QTree.node (QTree.leaf 759 138 100) (QTree.leaf 760 123 95)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 765 169 110) (QTree.leaf 768 165 109)) (QTree.node (QTree.leaf 792 90 84) (QTree.leaf 820 114 95))) (QTree.node (QTree.node (QTree.leaf 829 100 90) (QTree.leaf 832 123 99)) (QTree.node (QTree.leaf 838 104 92) (QTree.node (QTree.leaf 845 153 110) (QTree.leaf 863 101 92))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 891 80 84) (QTree.leaf 898 109 97)) (QTree.node (QTree.leaf 925 137 109) (QTree.leaf 948 118 103))) (QTree.node (QTree.node (QTree.leaf 966 68 81) (QTree.leaf 984 95 95)) (QTree.node (QTree.leaf 986 111 102) (QTree.node (QTree.leaf 990 72 84) (QTree.leaf 995 110 102)))))))
private def qSeg2 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 247 634 120) (QTree.leaf 321 411 111)) (QTree.node (QTree.leaf 340 568 132) (QTree.node (QTree.leaf 363 532 132) (QTree.leaf 370 480 127)))) (QTree.node (QTree.node (QTree.leaf 387 499 132) (QTree.leaf 395 334 111)) (QTree.node (QTree.leaf 411 321 111) (QTree.node (QTree.leaf 433 446 132) (QTree.leaf 436 414 128))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 444 400 127) (QTree.leaf 446 433 132)) (QTree.node (QTree.leaf 455 377 125) (QTree.node (QTree.leaf 494 317 120) (QTree.leaf 515 375 132)))) (QTree.node (QTree.node (QTree.leaf 539 285 119) (QTree.node (QTree.leaf 547 330 128) (QTree.leaf 555 320 127))) (QTree.node (QTree.leaf 588 323 131) (QTree.node (QTree.leaf 592 300 127) (QTree.leaf 653 286 130)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 680 284 132) (QTree.leaf 725 216 120)) (QTree.node (QTree.leaf 726 266 132) (QTree.node (QTree.leaf 735 209 119) (QTree.leaf 737 262 132)))) (QTree.node (QTree.node (QTree.leaf 740 240 127) (QTree.node (QTree.leaf 753 204 119) (QTree.leaf 785 207 122))) (QTree.node (QTree.leaf 790 167 111) (QTree.node (QTree.leaf 808 239 132) (QTree.leaf 833 228 131))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 835 158 111) (QTree.leaf 836 231 132)) (QTree.node (QTree.leaf 866 223 132) (QTree.node (QTree.leaf 872 207 128) (QTree.leaf 888 200 127)))) (QTree.node (QTree.node (QTree.leaf 909 169 119) (QTree.node (QTree.leaf 933 207 132) (QTree.leaf 961 166 121))) (QTree.node (QTree.leaf 963 137 111) (QTree.node (QTree.leaf 969 196 131) (QTree.leaf 985 142 114))))))
private def qSeg3 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 291 709 136) (QTree.leaf 325 764 148)) (QTree.node (QTree.leaf 427 507 139) (QTree.leaf 439 470 136))) (QTree.node (QTree.node (QTree.leaf 461 462 138) (QTree.leaf 481 494 145)) (QTree.node (QTree.leaf 503 516 151) (QTree.leaf 516 446 143)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 557 433 146) (QTree.leaf 582 446 151)) (QTree.node (QTree.leaf 611 343 137) (QTree.leaf 650 382 148))) (QTree.node (QTree.node (QTree.leaf 655 315 136) (QTree.leaf 723 359 151)) (QTree.node (QTree.leaf 774 293 142) (QTree.leaf 806 256 136))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 815 245 134) (QTree.leaf 822 251 136)) (QTree.node (QTree.leaf 824 315 151) (QTree.leaf 851 305 151))) (QTree.node (QTree.node (QTree.leaf 878 235 136) (QTree.leaf 879 254 141)) (QTree.node (QTree.leaf 892 258 143) (QTree.leaf 895 290 151)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 897 230 136) (QTree.leaf 905 228 136)) (QTree.node (QTree.leaf 906 254 143) (QTree.leaf 910 281 150))) (QTree.node (QTree.node (QTree.leaf 917 225 136) (QTree.leaf 921 224 136)) (QTree.node (QTree.leaf 922 231 138) (QTree.node (QTree.leaf 962 247 145) (QTree.leaf 992 208 136))))))
private def qSeg4 : QTree := QTree.node (QTree.node (QTree.node (QTree.leaf 642 504 167) (QTree.node (QTree.leaf 701 444 164) (QTree.leaf 712 370 152))) (QTree.node (QTree.node (QTree.leaf 736 368 154) (QTree.leaf 741 409 162)) (QTree.node (QTree.leaf 756 428 167) (QTree.leaf 784 397 164)))) (QTree.node (QTree.node (QTree.leaf 788 395 164) (QTree.node (QTree.leaf 818 336 155) (QTree.leaf 854 374 166))) (QTree.node (QTree.node (QTree.leaf 877 350 163) (QTree.leaf 949 328 164)) (QTree.node (QTree.leaf 973 303 160) (QTree.leaf 974 307 161))))
private def qSeg5 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 278 1355 179) (QTree.leaf 469 745 173)) (QTree.node (QTree.leaf 520 698 176) (QTree.node (QTree.leaf 526 623 168) (QTree.leaf 564 660 178)))) (QTree.node (QTree.node (QTree.leaf 565 580 168) (QTree.node (QTree.leaf 606 555 170) (QTree.leaf 647 561 176))) (QTree.node (QTree.leaf 727 512 178) (QTree.node (QTree.leaf 731 472 172) (QTree.leaf 769 472 176))))) (QTree.node (QTree.node (QTree.node (QTree.leaf 775 434 170) (QTree.leaf 799 489 182)) (QTree.node (QTree.leaf 814 480 182) (QTree.node (QTree.leaf 819 432 174) (QTree.leaf 825 413 171)))) (QTree.node (QTree.node (QTree.leaf 831 442 177) (QTree.node (QTree.leaf 846 440 178) (QTree.leaf 959 383 177))) (QTree.node (QTree.leaf 964 381 177) (QTree.node (QTree.leaf 968 352 171) (QTree.leaf 998 337 170)))))
private def qSeg6 : QTree := QTree.node (QTree.node (QTree.leaf 559 794 193) (QTree.node (QTree.leaf 622 643 184) (QTree.leaf 691 607 188))) (QTree.node (QTree.leaf 889 461 186) (QTree.node (QTree.leaf 950 421 184) (QTree.leaf 980 428 188)))
private def qSeg7 : QTree := QTree.node (QTree.node (QTree.node (QTree.leaf 579 820 199) (QTree.node (QTree.leaf 673 698 198) (QTree.leaf 713 733 208))) (QTree.node (QTree.leaf 821 566 197) (QTree.node (QTree.leaf 848 610 207) (QTree.leaf 857 560 200)))) (QTree.node (QTree.node (QTree.leaf 865 561 201) (QTree.node (QTree.leaf 876 554 201) (QTree.leaf 883 532 198))) (QTree.node (QTree.node (QTree.leaf 935 519 201) (QTree.leaf 946 513 201)) (QTree.node (QTree.leaf 975 525 206) (QTree.leaf 999 491 202))))
private def qSeg8 : QTree := QTree.node (QTree.node (QTree.leaf 556 1011 215) (QTree.node (QTree.leaf 645 898 218) (QTree.leaf 777 694 211))) (QTree.node (QTree.node (QTree.leaf 787 736 218) (QTree.leaf 834 674 215)) (QTree.node (QTree.leaf 912 579 209) (QTree.leaf 923 609 215)))
private def qSeg9 : QTree := QTree.node (QTree.leaf 595 1063 227) (QTree.leaf 855 747 228)
private def qSeg10 : QTree := QTree.node (QTree.leaf 776 847 231) (QTree.leaf 899 745 233)
private def qSeg11 : QTree := QTree.node (QTree.leaf 816 899 243) (QTree.leaf 860 853 243)
private def qSeg12 : QTree := QTree.node (QTree.leaf 789 1077 260) (QTree.node (QTree.leaf 841 985 257) (QTree.leaf 873 957 258))
private def qSeg13 : QTree := QTree.node (QTree.leaf 869 1019 265) (QTree.leaf 988 926 269)
private def qSeg15 : QTree := QTree.leaf 652 1591 285
private def qSeg17 : QTree := QTree.node (QTree.leaf 459 2544 301) (QTree.leaf 918 1272 301)
private def qSeg18 : QTree := QTree.leaf 978 1246 307
private def qSeg20 : QTree := QTree.leaf 781 1719 321
private def qSeg21 : QTree := QTree.node (QTree.leaf 688 2018 326) (QTree.leaf 991 1401 326)
private def qSeg58 : QTree := QTree.leaf 938 4108 523

private def segQTree : ℕ → QTree
  | 0 => qSeg0
  | 1 => qSeg1
  | 2 => qSeg2
  | 3 => qSeg3
  | 4 => qSeg4
  | 5 => qSeg5
  | 6 => qSeg6
  | 7 => qSeg7
  | 8 => qSeg8
  | 9 => qSeg9
  | 10 => qSeg10
  | 11 => qSeg11
  | 12 => qSeg12
  | 13 => qSeg13
  | 15 => qSeg15
  | 17 => qSeg17
  | 18 => qSeg18
  | 20 => qSeg20
  | 21 => qSeg21
  | 58 => qSeg58
  | _ => QTree.empty

private structure SegState where
  acc : ℕ
  cov : ℕ

private def oneSeg (ms : Masks) (st : STree) (pm0 : ℕ) (seg : ℕ) (s : SegState) : SegState :=
  if seg ≥ 59 then s
  else
    forceNat (seg * 32768) fun lo =>
    let initComp := if seg == 0 then 1 else 0
    forceNat (sieveSTree st lo initComp) fun comp =>
    forceNat (ms.allM ^^^ (comp &&& ms.allM)) fun pm =>
    forceNat (runQTree ms pm0 pm lo s.acc (segQTree seg) s.cov) fun cov' =>
    forceNat (s.acc + pop15 ms pm) fun acc' =>
      ⟨acc', cov'⟩

private def segTree (ms : Masks) (st : STree) (pm0 : ℕ) : ℕ → ℕ → SegState → SegState
  | 0, seg, s => oneSeg ms st pm0 seg s
  | d + 1, seg, s =>
    match segTree ms st pm0 d seg s with
    | ⟨acc1, cov1⟩ =>
      forceNat (seg + (1 <<< d)) fun seg2 =>
        segTree ms st pm0 d seg2 ⟨acc1, cov1⟩

private def SegInv (seg : ℕ) (s : SegState) : Prop :=
  (seg ≤ 59 → s.acc = 1 + ∑ i ∈ Finset.range (seg * 32768), (if (2 * i + 1).Prime then 1 else 0)) ∧
  (∀ m, s.cov.testBit m = true → GoodN m)

private theorem oneSeg_sound (pm0 : ℕ)
    (hpm0 : ∀ t < 32768, pm0.testBit t = true ↔ (2 * t + 1).Prime)
    (seg : ℕ) (s : SegState) (hinv : SegInv seg s) :
    SegInv (seg + 1) (oneSeg stdMasks (buildSTree oddPTree) pm0 seg s) := by
  unfold oneSeg
  by_cases hge : seg ≥ 59
  · rw [if_pos hge]
    exact ⟨fun h => by omega, hinv.2⟩
  · rw [if_neg hge]
    simp only [forceNat_eq]
    have hlt59 : seg < 59 := by omega
    have hacc := hinv.1 (by omega)
    set lo := seg * 32768
    set initComp := if seg == 0 then 1 else 0
    set comp := sieveSTree (buildSTree oddPTree) lo initComp
    set pm := stdMasks.allM ^^^ (comp &&& stdMasks.allM)
    have hpm : ∀ t < 32768, pm.testBit t = true ↔ (2 * (lo + t) + 1).Prime :=
      fun t ht => seg_primeMask_iff hlt59 ht
    have hcov' := runQTree_sound pm0 pm lo s.acc hpm0 hpm hacc (segQTree seg) s.cov hinv.2
    dsimp only [SegInv]
    refine ⟨fun _ => ?_, hcov'⟩
    have hhi : pm >>> (2 ^ 15) = 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      dsimp only [pm, stdMasks]
      rw [Nat.zero_testBit, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_and,
          testBit_one_shiftLeft_sub_one]
      simp
    rw [hacc, pop15_sound pm hhi]
    have hsplit : (seg + 1) * 32768 = lo + 32768 := by dsimp only [lo]; ring
    rw [hsplit, Finset.sum_range_add]
    have hsum_eq : ∑ t ∈ Finset.range 32768, (pm.testBit t).toNat =
        ∑ t ∈ Finset.range 32768, (if (2 * (lo + t) + 1).Prime then 1 else 0) := by
      apply Finset.sum_congr rfl; intro t ht
      have ht' : t < 32768 := Finset.mem_range.mp ht
      by_cases hp : (2 * (lo + t) + 1).Prime
      · rw [if_pos hp, (hpm t ht').mpr hp]; rfl
      · have hf : pm.testBit t = false :=
          Bool.eq_false_iff.mpr (fun h => hp ((hpm t ht').mp h))
        rw [if_neg hp, hf]; rfl
    rw [hsum_eq]
    omega

private theorem segTree_sound (pm0 : ℕ)
    (hpm0 : ∀ t < 32768, pm0.testBit t = true ↔ (2 * t + 1).Prime) :
    ∀ d seg s, SegInv seg s →
      SegInv (seg + 2 ^ d) (segTree stdMasks (buildSTree oddPTree) pm0 d seg s)
  | 0, seg, s, hinv => by
    simpa [segTree] using oneSeg_sound pm0 hpm0 seg s hinv
  | d + 1, seg, s, hinv => by
    unfold segTree
    have hhalf : (1 <<< d) = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
    have hinv1 := segTree_sound pm0 hpm0 d seg s hinv
    cases hst : segTree stdMasks (buildSTree oddPTree) pm0 d seg s with
    | mk acc1 cov1 =>
      rw [hst] at hinv1
      simp only [forceNat_eq, hhalf]
      have hinv2 := segTree_sound pm0 hpm0 d (seg + 2 ^ d) ⟨acc1, cov1⟩ hinv1
      have hspan : seg + 2 ^ d + 2 ^ d = seg + 2 ^ (d + 1) := by ring
      rwa [hspan] at hinv2

private def targetMask : ℕ := ((1 <<< 1001) - 1) - 3

private def runAll : ℕ :=
  forceNat ((1 <<< 32768) - 1) fun allM =>
  forceNat (swarMask 0) fun m0 =>
  forceNat (swarMask 1) fun m1 =>
  forceNat (swarMask 2) fun m2 =>
  forceNat (swarMask 3) fun m3 =>
  forceNat (swarMask 4) fun m4 =>
  forceNat (swarMask 5) fun m5 =>
  forceNat (swarMask 6) fun m6 =>
  forceNat (swarMask 7) fun m7 =>
  forceNat (swarMask 8) fun m8 =>
  forceNat (swarMask 9) fun m9 =>
  forceNat (swarMask 10) fun m10 =>
  forceNat (swarMask 11) fun m11 =>
  forceNat (swarMask 12) fun m12 =>
  forceNat (swarMask 13) fun m13 =>
  forceNat (swarMask 14) fun m14 =>
  let ms : Masks := ⟨allM, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩
  match buildSTree oddPTree with
  | st =>
    forceNat (sieveSTree st 0 1) fun comp0 =>
    forceNat (allM ^^^ (comp0 &&& allM)) fun pm0 =>
      (segTree ms st pm0 6 0 ⟨1, 0⟩).cov

private theorem runAll_covers : (runAll &&& targetMask) = targetMask := by rfl

private theorem targetMask_testBit {n : ℕ} (h2 : 2 ≤ n) (hle : n ≤ 1000) :
    targetMask.testBit n = true := by
  have hsub : targetMask = (((1 <<< 1001) - 1) ^^^ 3) := by rfl
  rw [hsub, Nat.testBit_xor, testBit_one_shiftLeft_sub_one]
  have hlt : n < 1001 := by omega
  have h3 : (3 : ℕ).testBit n = false := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [Nat.testBit_succ, Nat.testBit_succ]
    simp
  simp [hlt, h3]

private theorem good_one : GoodN 1 := by
  refine ⟨1, Nat.one_pos, ?_, ⟨0, by decide⟩⟩
  have hp : (pr 1).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
  have := hp.two_le
  omega

private theorem h1_proof : OMA.R_oeis_a237612_R1.H1 := by
  have hpm0 : ∀ t < 32768,
      (stdMasks.allM ^^^ (sieveSTree (buildSTree oddPTree) 0 1 &&& stdMasks.allM)).testBit t = true ↔
        (2 * t + 1).Prime := by
    intro t ht
    simpa using seg_primeMask_iff (seg := 0) (by decide) ht
  have hinit : SegInv 0 ⟨1, 0⟩ := ⟨fun _ => by simp, fun _ h => by simp at h⟩
  have hfinal := segTree_sound
    (stdMasks.allM ^^^ (sieveSTree (buildSTree oddPTree) 0 1 &&& stdMasks.allM))
    hpm0 6 0 ⟨1, 0⟩ hinit
  have hrun_eq : runAll =
      (segTree stdMasks (buildSTree oddPTree)
        (stdMasks.allM ^^^ (sieveSTree (buildSTree oddPTree) 0 1 &&& stdMasks.allM))
        6 0 ⟨1, 0⟩).cov := by
    unfold runAll
    simp only [forceNat_eq]
    rfl
  intro n h1 h2
  by_cases hn1 : n = 1
  · subst hn1; exact good_one
  · have ht : targetMask.testBit n = true := targetMask_testBit (by omega) h2
    have hbit : (runAll &&& targetMask).testBit n = true := by
      rw [runAll_covers]; exact ht
    rw [Nat.testBit_and, Bool.and_eq_true] at hbit
    rw [hrun_eq] at hbit
    exact hfinal.2 n hbit.1

end OMA.P_oeis_a237612_R1_H1

theorem OMA.solution : OMA.R_oeis_a237612_R1.H1 :=
  OMA.P_oeis_a237612_R1_H1.h1_proof
