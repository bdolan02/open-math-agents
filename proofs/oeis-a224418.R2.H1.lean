import OMAReductions.R_oeis_a224418_R2

-- Step oeis-a224418.R2.H1: hypothesis H1 of reduction oeis-a224418.R2
-- Credit: @bdolan02 (solver)
-- Statement credit: @JeremyDevs (OEIS A224418, Zhi-Wei Sun, Apr 06 2013; b-file b224418.txt)
-- Reduction & Rabin criterion credit: @perturbedmuffin (PR #135277, irreducible_of_frobenius_tests)
-- Partition-table Euler-product bridge adapted from verified oeis-a236439.R1.H1 (@bdolan02)
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 400 → ∃ q : ℕ, q.Prime ∧ q < n ^ 2 ∧
--   Irreducible (∑ k ∈ Finset.range (n + 1), C (p k : ZMod q) * X ^ (n - k))

/-!
# Finite Modular Irreducibility Certificate for OEIS A224418 (`2 ≤ n ≤ 400`)

Proves `OMA.R_oeis_a224418_R2.H1`: for every `n` with `1 < n` and `n ≤ 400`, there exists a prime
`q < n ^ 2` such that the degree-`n` partition polynomial
`f_n(X) = ∑ k ∈ Finset.range (n + 1), C (p k : ZMod q) * X ^ (n - k)` is irreducible over `ZMod q`.

## Scope
This proves only the registered finite range `H1` (`2 ≤ n ≤ 400`) using the 399 candidate primes
from OEIS A224418. The open tail `H2` (`n > 400`) remains unproved.

## Proof outline
1. **Partition table (`pTree_eq_pt`, adapted from `oeis-a236439.R1.H1` by `@bdolan02`):**
   Certifies all partition numbers `p(0)..p(400)` via finite restricted-partition bijections,
   the Kronecker Euler-product identity for `E 559`, and the sparse pentagonal recurrence.
2. **SWAR 96-bit packed-`Nat` polynomial arithmetic (`reduceVec`, `reduceExact`, `mulModF`):**
   Packs polynomials over `ZMod q` (`q < 16384`) into 96-bit lanes (`B96 = 2^96`), performing
   vectorized two-pass Barrett reduction mod `q` in `O(1)` GMP calls via `Nat.land` with
   `HI48 * mkOnes len`, and verified Barrett modular multiplication mod `f_n` using an untrusted
   Newton reciprocal hint `mu` checked via `R / B96^n = 0`.
3. **BSGS Frobenius composition & combined Bezout inverse (`compModF`, `prodDiffs`, `checkRow`):**
   Computes `X ^ q mod f_n`, doubles Frobenius compositions `X ^ (q ^ (2 ^ k)) mod f_n` via
   baby-step giant-step, checks `X ^ (q ^ n) ≡ X (mod f_n)`, multiplies all `X ^ (q ^ (n / r)) - X`
   (`r ∣ n` prime) mod `f_n` into a single residue `gAll`, and verifies one base-`q`-packed modular
   inverse `V` with `V * gAll ≡ 1 (mod f_n)`, establishing `IsCoprime f_n (X ^ (q ^ (n / r)) - X)`
   for every prime `r ∣ n` and closing via `@perturbedmuffin`s `irreducible_of_frobenius_tests`.
-/

namespace OMA.Proof_oeis_a224418_R2_H1

open OMA.S_oeis_a224418

/-! ### Kernel primitive bridge lemmas -/

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl
private lemma nat_beq_true (a b : Nat) : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
private lemma nat_ble_true (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
private lemma int_add_eq (a b : Int) : Int.add a b = a + b := rfl
private lemma int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl

private lemma bool_if_eq_true {c t : Bool} (h : (if c = true then t else false) = true) :
    c = true ∧ t = true := by
  cases c <;> simp_all

private def intEq (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

private lemma intEq_true {a b : Int} (h : intEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [intEq] at h
  · rw [(nat_beq_true _ _).mp h]
  · exact absurd h Bool.false_ne_true
  · exact absurd h Bool.false_ne_true
  · rw [(nat_beq_true _ _).mp h]

private def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memNat x ys

private lemma memNat_sound (x : Nat) (xs : List Nat) (h : memNat x xs = true) : x ∈ xs := by
  induction xs with
  | nil => exact absurd h Bool.false_ne_true
  | cons y ys ih =>
    unfold memNat at h
    split at h
    · rename_i heq
      rw [(nat_beq_true x y).mp heq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih h)

private def allRangeFuel (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, hi => Nat.ble hi lo
  | Nat.succ fuel, lo, hi =>
    if Nat.ble hi lo then true
    else if Nat.beq (Nat.add lo 1) hi then f lo
    else
      let mid := Nat.div (Nat.add lo hi) 2
      if allRangeFuel f fuel lo mid then allRangeFuel f fuel mid hi else false

private lemma allRangeFuel_sound (f : Nat → Bool) (fuel lo hi : Nat)
    (h : allRangeFuel f fuel lo hi = true) :
    ∀ s, lo ≤ s → s < hi → f s = true := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold allRangeFuel at h
    have := (nat_ble_true hi lo).mp h
    intro s hs1 hs2; omega
  | succ fuel ih =>
    intro s hs1 hs2
    unfold allRangeFuel at h
    split at h
    · rename_i hle
      have := (nat_ble_true hi lo).mp hle; omega
    · split at h
      · rename_i _ h1
        have h1' : lo + 1 = hi := by simpa [nat_add_eq] using (nat_beq_true _ hi).mp h1
        have : s = lo := by omega
        subst this; exact h
      · dsimp only at h
        split at h
        · rename_i _ _ hl
          by_cases hsm : s < (lo + hi) / 2
          · exact ih lo ((lo + hi) / 2) (by simpa [nat_add_eq, nat_div_eq] using hl) s hs1 hsm
          · exact ih ((lo + hi) / 2) hi (by simpa [nat_add_eq, nat_div_eq] using h) s (by omega) hs2
        · exact absurd h Bool.false_ne_true

/-! ### Part 1: Finite bijections for restricted ordinary and distinct partitions -/

private lemma card_split {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    s.card = (s.filter (fun x => ¬ p x)).card + (s.filter p).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact h1 h2

private def P (k n : ℕ) : ℕ :=
  (Nat.Partition.restricted n (· ≤ k)).card

private def Q (k n : ℕ) : ℕ :=
  (Nat.Partition.restricted n (· ≤ k) ∩ Nat.Partition.distincts n).card

private lemma P_zero (n : ℕ) : P 0 n = if n = 0 then 1 else 0 := by
  unfold P Nat.Partition.restricted
  cases n with
  | zero =>
    have : (Finset.univ.filter fun x : Nat.Partition 0 => ∀ i ∈ x.parts, i ≤ 0) = Finset.univ := by
      ext x; simp
    rw [this]; decide
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hle
    have hne : x.parts ≠ 0 := by
      intro h0
      have := x.parts_sum
      rw [h0, Multiset.sum_zero] at this
      omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := x.parts_pos ha
    have ha0 := hle a ha
    omega

private lemma Q_zero (n : ℕ) : Q 0 n = if n = 0 then 1 else 0 := by
  unfold Q Nat.Partition.restricted Nat.Partition.distincts
  cases n with
  | zero =>
    have : (Finset.univ.filter fun x : Nat.Partition 0 => ∀ i ∈ x.parts, i ≤ 0) ∩
        (Finset.univ.filter fun x : Nat.Partition 0 => x.parts.Nodup) = Finset.univ := by
      ext x; simp
    rw [this]; decide
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
    have hne : x.parts ≠ 0 := by
      intro h0
      have := x.parts_sum
      rw [h0, Multiset.sum_zero] at this
      omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := x.parts_pos ha
    have hle := h1 a ha
    omega

private lemma P_of_le (k n : ℕ) (h : n ≤ k) : P k n = OMA.S_oeis_a224418.p n := by
  unfold P OMA.S_oeis_a224418.p Nat.Partition.restricted
  have : (Finset.univ.filter fun x : Nat.Partition n => ∀ i ∈ x.parts, i ≤ k) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i hi
    exact le_trans (Multiset.le_sum_of_mem hi |>.trans_eq x.parts_sum) h
  rw [this, Finset.card_univ]

private lemma P_succ (k n : ℕ) :
    P (k + 1) n = P k n + if k + 1 ≤ n then P (k + 1) (n - (k + 1)) else 0 := by
  unfold P
  let S := Nat.Partition.restricted n (· ≤ k + 1)
  rw [show S.card = (S.filter (fun x => ¬ (k + 1 ∈ x.parts))).card +
      (S.filter (fun x => k + 1 ∈ x.parts)).card from card_split S (fun x => k + 1 ∈ x.parts)]
  congr 1
  · congr 1
    ext x
    simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨h1, h2⟩ i hi
      have hle := h1 i hi
      have hne : i ≠ k + 1 := fun heq => h2 (heq ▸ hi)
      omega
    · intro h1
      exact ⟨fun i hi => Nat.le_succ_of_le (h1 i hi), fun hmem => by have := h1 (k + 1) hmem; omega⟩
  · by_cases hkn : k + 1 ≤ n
    · rw [if_pos hkn]
      refine Finset.card_bij (fun x hx => Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ k + 1) hkn
          ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro x hx
        simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hx.1 i (Multiset.mem_of_mem_erase hi)
      · intro x₁ hx₁ x₂ hx₂ heq
        have := (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ k + 1) hkn).injective heq
        exact congrArg Subtype.val this
      · intro y hy
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        let x := (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ k + 1) hkn).symm y
        refine ⟨x.1, ?_, by simp [x]⟩
        simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, x.2⟩
        intro i hi
        have hxparts : x.1.parts = (k + 1) ::ₘ y.parts :=
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts (by omega) hkn y
        rw [hxparts, Multiset.mem_cons] at hi
        rcases hi with rfl | hiy
        · exact le_rfl
        · exact hy i hiy
    · rw [if_neg hkn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hmem
      have hle : k + 1 ≤ n := (Multiset.le_sum_of_mem hmem).trans_eq x.parts_sum
      omega

private lemma Q_succ (k n : ℕ) :
    Q (k + 1) n = Q k n + if k + 1 ≤ n then Q k (n - (k + 1)) else 0 := by
  unfold Q
  let S := Nat.Partition.restricted n (· ≤ k + 1) ∩ Nat.Partition.distincts n
  rw [show S.card = (S.filter (fun x => ¬ (k + 1 ∈ x.parts))).card +
      (S.filter (fun x => k + 1 ∈ x.parts)).card from card_split S (fun x => k + 1 ∈ x.parts)]
  congr 1
  · congr 1
    ext x
    simp only [S, Nat.Partition.restricted, Nat.Partition.distincts,
      Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨⟨h1, hnd⟩, h2⟩
      refine ⟨fun i hi => ?_, hnd⟩
      have hle := h1 i hi
      have hne : i ≠ k + 1 := fun heq => h2 (heq ▸ hi)
      omega
    · intro ⟨h1, hnd⟩
      exact ⟨⟨fun i hi => Nat.le_succ_of_le (h1 i hi), hnd⟩,
        fun hmem => by have := h1 (k + 1) hmem; omega⟩
  · by_cases hkn : k + 1 ≤ n
    · rw [if_pos hkn]
      refine Finset.card_bij (fun x hx => Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ k + 1) hkn
          ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro x hx
        simp only [S, Nat.Partition.restricted, Nat.Partition.distincts,
          Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and] at hx ⊢
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts]
        refine ⟨fun i hi => ?_, hx.1.2.erase (k + 1)⟩
        have hle := hx.1.1 i (Multiset.mem_of_mem_erase hi)
        have hne : i ≠ k + 1 := by
          intro heq
          subst heq
          have hcnt : Multiset.count (k + 1) x.parts ≤ 1 :=
            Multiset.nodup_iff_count_le_one.mp hx.1.2 (k + 1)
          have hcnt2 : 1 ≤ Multiset.count (k + 1) (x.parts.erase (k + 1)) :=
            Multiset.one_le_count_iff_mem.mpr hi
          rw [Multiset.count_erase_self] at hcnt2
          omega
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have := (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ k + 1) hkn).injective heq
        exact congrArg Subtype.val this
      · intro y hy
        simp only [Nat.Partition.restricted, Nat.Partition.distincts,
          Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and] at hy
        let x := (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ k + 1) hkn).symm y
        refine ⟨x.1, ?_, by simp [x]⟩
        simp only [S, Nat.Partition.restricted, Nat.Partition.distincts,
          Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
        have hxparts : x.1.parts = (k + 1) ::ₘ y.parts :=
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts (by omega) hkn y
        refine ⟨⟨fun i hi => ?_, ?_⟩, x.2⟩
        · rw [hxparts, Multiset.mem_cons] at hi
          rcases hi with rfl | hiy
          · exact le_rfl
          · exact Nat.le_succ_of_le (hy.1 i hiy)
        · rw [hxparts, Multiset.nodup_cons]
          exact ⟨fun hmem => by have := hy.1 (k + 1) hmem; omega, hy.2⟩
    · rw [if_neg hkn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hmem
      have hle : k + 1 ≤ n := (Multiset.le_sum_of_mem hmem).trans_eq x.parts_sum
      omega

/-! ### Part 2: Polynomial generating-function identities mod `X ^ 560` -/

private noncomputable def E (M : ℕ) : Polynomial ℤ :=
  ∏ m ∈ Finset.range M, (1 - (Polynomial.X : Polynomial ℤ) ^ (m + 1))

private noncomputable def Qpoly (M : ℕ) : Polynomial ℤ :=
  ∏ m ∈ Finset.range M, (1 + (Polynomial.X : Polynomial ℤ) ^ (m + 1))

private noncomputable def Ppoly (k : ℕ) : Polynomial ℤ :=
  ∑ n ∈ Finset.range 560, (P k n : ℤ) • (Polynomial.X : Polynomial ℤ) ^ n

private lemma coeff_mul_one_sub_X_pow (F : Polynomial ℤ) (m j : ℕ) :
    (F * (1 - (Polynomial.X : Polynomial ℤ) ^ m)).coeff j =
      F.coeff j - if m ≤ j then F.coeff (j - m) else 0 := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']

private lemma coeff_mul_one_add_X_pow (F : Polynomial ℤ) (m j : ℕ) :
    (F * (1 + (Polynomial.X : Polynomial ℤ) ^ m)).coeff j =
      F.coeff j + if m ≤ j then F.coeff (j - m) else 0 := by
  rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']

private lemma Qpoly_coeff (M n : ℕ) : (Qpoly M).coeff n = (Q M n : ℤ) := by
  induction M generalizing n with
  | zero =>
    unfold Qpoly
    simp only [Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one, Q_zero]
    by_cases hn : n = 0 <;> simp [hn]
  | succ M ih =>
    unfold Qpoly
    rw [Finset.prod_range_succ]
    change (Qpoly M * (1 + (Polynomial.X : Polynomial ℤ) ^ (M + 1))).coeff n = (Q (M + 1) n : ℤ)
    rw [coeff_mul_one_add_X_pow, ih n, Q_succ]
    by_cases h : M + 1 ≤ n
    · rw [if_pos h, if_pos h, ih (n - (M + 1))]; push_cast; rfl
    · rw [if_neg h, if_neg h]; push_cast; simp

private lemma Ppoly_coeff (k n : ℕ) (hn : n < 560) : (Ppoly k).coeff n = (P k n : ℤ) := by
  unfold Ppoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range 560) n (fun i => (P k i : ℤ))]
  rw [if_pos (Finset.mem_range.mpr hn)]

private lemma mul_coeff_congr (F₁ F₂ G₁ G₂ : Polynomial ℤ) (d : ℕ)
    (hF : ∀ j ≤ d, F₁.coeff j = F₂.coeff j) (hG : ∀ j ≤ d, G₁.coeff j = G₂.coeff j) :
    ∀ j ≤ d, (F₁ * G₁).coeff j = (F₂ * G₂).coeff j := by
  intro j hj
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => F₁.coeff a * G₁.coeff b),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => F₂.coeff a * G₂.coeff b)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [hF i (by omega), hG (j - i) (by omega)]

private lemma Ppoly_mul_E (k : ℕ) :
    ∀ n < 560, (Ppoly k * E k).coeff n = if n = 0 then 1 else 0 := by
  induction k with
  | zero =>
    intro n hn
    unfold E
    simp [Ppoly_coeff 0 n hn, P_zero]
  | succ k ih =>
    intro n hn
    have hE : E (k + 1) = E k * (1 - (Polynomial.X : Polynomial ℤ) ^ (k + 1)) := by
      unfold E; rw [Finset.prod_range_succ]
    rw [hE, mul_comm (E k), ← mul_assoc]
    have hstep : ∀ j ≤ n, (Ppoly (k + 1) * (1 - (Polynomial.X : Polynomial ℤ) ^ (k + 1))).coeff j =
        (Ppoly k).coeff j := by
      intro j hj
      rw [coeff_mul_one_sub_X_pow, Ppoly_coeff (k + 1) j (by omega), Ppoly_coeff k j (by omega), P_succ]
      by_cases hkj : k + 1 ≤ j
      · rw [if_pos hkj, if_pos hkj, Ppoly_coeff (k + 1) (j - (k + 1)) (by omega)]
        push_cast; ring
      · rw [if_neg hkj, if_neg hkj]; push_cast; ring
    rw [mul_coeff_congr _ (Ppoly k) (E k) (E k) n hstep (fun _ _ => rfl) n le_rfl]
    exact ih n hn

/-! ### Part 3: Coefficient bound `|(E 559).coeff j| < 2^78` and Kronecker certification -/

private lemma abs_E_coeff_le_Qpoly (M j : ℕ) :
    |(E M).coeff j| ≤ (Qpoly M).coeff j := by
  induction M generalizing j with
  | zero =>
    unfold E Qpoly
    simp only [Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
    by_cases h : j = 0 <;> simp [h]
  | succ M ih =>
    have hE : E (M + 1) = E M * (1 - (Polynomial.X : Polynomial ℤ) ^ (M + 1)) := by
      unfold E; rw [Finset.prod_range_succ]
    have hQ : Qpoly (M + 1) = Qpoly M * (1 + (Polynomial.X : Polynomial ℤ) ^ (M + 1)) := by
      unfold Qpoly; rw [Finset.prod_range_succ]
    rw [hE, hQ, coeff_mul_one_sub_X_pow, coeff_mul_one_add_X_pow]
    by_cases h : M + 1 ≤ j
    · rw [if_pos h, if_pos h]
      calc |(E M).coeff j - (E M).coeff (j - (M + 1))|
          ≤ |(E M).coeff j| + |(E M).coeff (j - (M + 1))| := abs_sub _ _
        _ ≤ (Qpoly M).coeff j + (Qpoly M).coeff (j - (M + 1)) := add_le_add (ih j) (ih (j - (M + 1)))
    · rw [if_neg h, if_neg h, sub_zero, add_zero]
      exact ih j

private lemma pow559_split (a : Nat) : a ^ 559 = a ^ 200 * a ^ 200 * a ^ 159 := by
  rw [← pow_add, ← pow_add]

private lemma pow560_split (a : Nat) : a ^ 560 = a ^ 200 * a ^ 200 * a ^ 160 := by
  rw [← pow_add, ← pow_add]

private theorem nat_bound_78_check :
    Nat.ble (Nat.add (Nat.mul (Nat.pow 3 23)
      (Nat.mul (Nat.mul (Nat.pow 24 200) (Nat.pow 24 200)) (Nat.pow 24 159))) 1)
      (Nat.mul (Nat.pow 2 78)
      (Nat.mul (Nat.mul (Nat.pow 23 200) (Nat.pow 23 200)) (Nat.pow 23 159))) = true := rfl

private lemma nat_bound_78 : 3 ^ 23 * 24 ^ 559 < 2 ^ 78 * 23 ^ 559 := by
  have h := (nat_ble_true _ _).mp nat_bound_78_check
  simp only [nat_add_eq, nat_mul_eq, nat_pow_eq] at h
  rw [pow559_split 24, pow559_split 23]
  omega

private lemma Qpoly_term_le (M j : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ((Qpoly M).coeff j : ℝ) * r ^ j ≤ ∏ m ∈ Finset.range M, (1 + r ^ (m + 1)) := by
  have heval_prod :
      Polynomial.eval₂ (Int.castRingHom ℝ) r (Qpoly M) =
        ∏ m ∈ Finset.range M, (1 + r ^ (m + 1)) := by
    unfold Qpoly
    rw [Polynomial.eval₂_finsetProd]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp
  rw [← heval_prod]
  by_cases hj0 : (Qpoly M).coeff j = 0
  · rw [hj0, Int.cast_zero, zero_mul, heval_prod]
    exact Finset.prod_nonneg fun m _ => by positivity
  · have hjmem : j ∈ (Qpoly M).support := Polynomial.mem_support_iff.mpr hj0
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have hnonneg : ∀ i ∈ (Qpoly M).support,
        (0 : ℝ) ≤ (Int.castRingHom ℝ) ((Qpoly M).coeff i) * r ^ i := by
      intro i _
      simp only [Int.coe_castRingHom]
      have hqi : (0 : ℝ) ≤ ((Qpoly M).coeff i : ℝ) := by
        rw [Qpoly_coeff]; exact_mod_cast Nat.zero_le (Q M i)
      exact mul_nonneg hqi (pow_nonneg hr i)
    simpa using Finset.single_le_sum hnonneg hjmem

private lemma Qpoly_coeff_lt_2_pow_78 (j : ℕ) (hj : j < 560) :
    (Qpoly 559).coeff j < (2 : ℤ) ^ 78 := by
  let r : ℝ := 23 / 24
  have hr0 : (0 : ℝ) < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hterm_le : ((Qpoly 559).coeff j : ℝ) * r ^ j ≤ ∏ m ∈ Finset.range 559, (1 + r ^ (m + 1)) :=
    Qpoly_term_le 559 j r (le_of_lt hr0)
  have hr559 : r ^ 559 ≤ r ^ j :=
    pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (by omega)
  have hq_nonneg : (0 : ℝ) ≤ ((Qpoly 559).coeff j : ℝ) := by
    rw [Qpoly_coeff]; exact_mod_cast Nat.zero_le (Q 559 j)
  have hq_r559 : ((Qpoly 559).coeff j : ℝ) * r ^ 559 ≤ ∏ m ∈ Finset.range 559, (1 + r ^ (m + 1)) :=
    le_trans (mul_le_mul_of_nonneg_left hr559 hq_nonneg) hterm_le
  have hprod_exp :
      ∏ m ∈ Finset.range 559, (1 + r ^ (m + 1)) ≤
        Real.exp (∑ m ∈ Finset.range 559, r ^ (m + 1)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun m _ => by positivity) (fun m _ => ?_)
    linarith [Real.add_one_le_exp (r ^ (m + 1))]
  have hgeom : ∑ m ∈ Finset.range 559, r ^ (m + 1) ≤ 23 := by
    have hfac : ∑ m ∈ Finset.range 559, r ^ (m + 1) = r * ∑ m ∈ Finset.range 559, r ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hfac, geom_sum_eq (ne_of_lt hr1)]
    set p559 := (23 / 24 : ℝ) ^ 559
    have hrpow : (0 : ℝ) ≤ p559 := by positivity
    have hrew : (23 / 24 : ℝ) * ((p559 - 1) / (23 / 24 - 1)) =
        23 * (1 - p559) := by ring
    rw [show r = 23 / 24 from rfl, hrew]
    linarith
  have hexp_le : Real.exp (∑ m ∈ Finset.range 559, r ^ (m + 1)) ≤ (3 : ℝ) ^ 23 := by
    have h1 : Real.exp (∑ m ∈ Finset.range 559, r ^ (m + 1)) ≤ Real.exp ((23 : ℕ) : ℝ) :=
      Real.exp_le_exp.mpr (by simpa using hgeom)
    have h2 : Real.exp ((23 : ℕ) : ℝ) = (Real.exp 1) ^ 23 := by
      rw [← Real.exp_nat_mul, mul_one]
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp (∑ m ∈ Finset.range 559, r ^ (m + 1))
        ≤ (Real.exp 1) ^ 23 := h2 ▸ h1
      _ ≤ (3 : ℝ) ^ 23 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h3 23
  have hqr_le : ((Qpoly 559).coeff j : ℝ) * r ^ 559 ≤ (3 : ℝ) ^ 23 :=
    le_trans (le_trans hq_r559 hprod_exp) hexp_le
  have h24 : (r * 24) ^ 559 = (23 : ℝ) ^ 559 := by rw [show r * 24 = (23 : ℝ) by norm_num [r]]
  have hmul : ((Qpoly 559).coeff j : ℝ) * (23 : ℝ) ^ 559 ≤ (3 : ℝ) ^ 23 * (24 : ℝ) ^ 559 := by
    have hstep := mul_le_mul_of_nonneg_right hqr_le (by positivity : (0 : ℝ) ≤ (24 : ℝ) ^ 559)
    rwa [mul_assoc, ← mul_pow, h24] at hstep
  have hlt_real : (3 : ℝ) ^ 23 * (24 : ℝ) ^ 559 < (2 : ℝ) ^ 78 * (23 : ℝ) ^ 559 := by
    exact_mod_cast nat_bound_78
  have hlt2 : ((Qpoly 559).coeff j : ℝ) * (23 : ℝ) ^ 559 < (2 : ℝ) ^ 78 * (23 : ℝ) ^ 559 :=
    lt_of_le_of_lt hmul hlt_real
  have hlt3 : ((Qpoly 559).coeff j : ℝ) < (2 : ℝ) ^ 78 :=
    lt_of_mul_lt_mul_right hlt2 (by positivity)
  exact_mod_cast hlt3

/-! ### Base-16 modular exponentiation (`powMod16Aux`) shared by Kronecker and Pratt -/

private def powMod16Aux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | Nat.succ fuel, base, exp, m, acc =>
    if Nat.beq exp 0 then acc
    else
      let r := Nat.mod exp 16
      let acc' := Nat.mod (Nat.mul acc (Nat.pow base r)) m
      powMod16Aux fuel (Nat.mod (Nat.pow base 16) m) (Nat.div exp 16) m acc'

private lemma powMod16Aux_cast (fuel base exp m acc : Nat) (hexp : exp < 16 ^ fuel) :
    ((powMod16Aux fuel base exp m acc : Nat) : ZMod m) = (acc : ZMod m) * (base : ZMod m) ^ exp := by
  induction fuel generalizing base exp acc with
  | zero =>
    have he0 : exp = 0 := by simp at hexp; omega
    subst he0; simp [powMod16Aux]
  | succ fuel ih =>
    unfold powMod16Aux
    by_cases he0 : exp = 0
    · rw [if_pos ((nat_beq_true exp 0).mpr he0), he0, pow_zero, mul_one]
    · rw [if_neg (fun h => he0 ((nat_beq_true exp 0).mp h))]
      dsimp only
      have hdiv_lt : exp / 16 < 16 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 16)]
        simpa [Nat.pow_succ] using hexp
      have hrec := ih (Nat.mod (Nat.pow base 16) m) (Nat.div exp 16)
        (Nat.mod (Nat.mul acc (Nat.pow base (Nat.mod exp 16))) m)
        (by simpa [nat_div_eq] using hdiv_lt)
      rw [hrec]
      have hb16 : ((Nat.mod (Nat.pow base 16) m : Nat) : ZMod m) = (base : ZMod m) ^ 16 := by
        simp only [nat_mod_eq, nat_pow_eq, ZMod.natCast_mod, Nat.cast_pow]
      have hacc' : ((Nat.mod (Nat.mul acc (Nat.pow base (Nat.mod exp 16))) m : Nat) : ZMod m) =
          (acc : ZMod m) * (base : ZMod m) ^ (exp % 16) := by
        simp only [nat_mod_eq, nat_mul_eq, nat_pow_eq, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
      rw [hb16, hacc', nat_div_eq, ← pow_mul, mul_assoc, ← pow_add]
      congr 2
      omega

private lemma powMod16Aux_lt (fuel base exp m acc : Nat) (hm : 0 < m) (hacc : acc < m) :
    powMod16Aux fuel base exp m acc < m := by
  induction fuel generalizing base exp acc with
  | zero => exact hacc
  | succ fuel ih =>
    unfold powMod16Aux
    split
    · exact hacc
    · dsimp only
      apply ih
      rw [nat_mod_eq]; exact Nat.mod_lt _ hm

/-! ### Vector tree (`16` leaves of `35` = `560` entries), Kronecker `E_559`, and sparse DP checks -/

private inductive VTree
  | leaf (xs : List Int)
  | node (l r : VTree)

private def getList : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ i => getList xs i

private def vGetAux : Nat → VTree → Nat → Int
  | 0, VTree.leaf xs, idx => getList xs idx
  | Nat.succ d, VTree.node l r, idx =>
    let half := Nat.mul 35 (Nat.pow 2 d)
    if Nat.ble half idx then vGetAux d r (Nat.sub idx half)
    else vGetAux d l idx
  | _, _, _ => 0

private def vGet (t : VTree) (idx : Nat) : Int := vGetAux 4 t idx

private def nzE : List (Nat × Int) := [(0, 1), (1, (-1 : Int)), (2, (-1 : Int)), (5, 1), (7, 1), (12, (-1 : Int)), (15, (-1 : Int)), (22, 1), (26, 1), (35, (-1 : Int)), (40, (-1 : Int)), (51, 1), (57, 1), (70, (-1 : Int)), (77, (-1 : Int)), (92, 1), (100, 1), (117, (-1 : Int)), (126, (-1 : Int)), (145, 1), (155, 1), (176, (-1 : Int)), (187, (-1 : Int)), (210, 1), (222, 1), (247, (-1 : Int)), (260, (-1 : Int)), (287, 1), (301, 1), (330, (-1 : Int)), (345, (-1 : Int)), (376, 1), (392, 1), (425, (-1 : Int)), (442, (-1 : Int)), (477, 1), (495, 1), (532, (-1 : Int)), (551, (-1 : Int))]

private noncomputable def polyOfList (ls : List (Nat × Int)) : Polynomial ℤ :=
  (ls.map (fun ic => Polynomial.monomial ic.1 ic.2)).sum

private noncomputable def E_cert : Polynomial ℤ := polyOfList nzE

private def coeffNzE (j : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (i, c) :: rest => if Nat.beq i j then Int.add c (coeffNzE j rest) else coeffNzE j rest

private lemma coeffNzE_eq (j : Nat) (ls : List (Nat × Int)) :
    coeffNzE j ls = (polyOfList ls).coeff j := by
  induction ls with
  | nil => simp [coeffNzE, polyOfList]
  | cons ic rest ih =>
    obtain ⟨i, c⟩ := ic
    have hpoly : polyOfList ((i, c) :: rest) = Polynomial.monomial i c + polyOfList rest := by
      simp [polyOfList]
    rw [coeffNzE, hpoly, Polynomial.coeff_add, Polynomial.coeff_monomial, ← ih]
    by_cases hij : i = j
    · rw [if_pos ((nat_beq_true i j).mpr hij), if_pos hij, int_add_eq]
    · rw [if_neg (fun h => hij ((nat_beq_true i j).mp h)), if_neg hij, zero_add]

private lemma abs_polyOfList_coeff_le (ls : List (Nat × Int)) (j : Nat)
    (h1 : ∀ ic ∈ ls, |ic.2| ≤ 1) :
    |(polyOfList ls).coeff j| ≤ (ls.length : ℤ) := by
  induction ls with
  | nil => simp [polyOfList]
  | cons ic rest ih =>
    obtain ⟨i, c⟩ := ic
    have hpoly : polyOfList ((i, c) :: rest) = Polynomial.monomial i c + polyOfList rest := by
      simp [polyOfList]
    rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_monomial]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have hc : |c| ≤ 1 := h1 (i, c) (List.mem_cons_self)
    have hr := ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
    calc |(if i = j then c else 0) + (polyOfList rest).coeff j|
        ≤ |if i = j then c else 0| + |(polyOfList rest).coeff j| := abs_add_le _ _
      _ ≤ 1 + (rest.length : ℤ) := by
          refine add_le_add ?_ hr
          by_cases hij : i = j <;> simp [hij, hc]
      _ = (rest.length : ℤ) + 1 := add_comm _ _

private def B80 : Nat := 0x100000000000000000000
private def M560 : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def certVal : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffff00000000000000000001

private lemma B80_eq : B80 = 2 ^ 80 := rfl

private theorem M560_eq_check :
    Nat.beq M560 (Nat.mul (Nat.mul (Nat.pow B80 200) (Nat.pow B80 200)) (Nat.pow B80 160)) = true := rfl

private lemma M560_eq : M560 = B80 ^ 560 := by
  have h := (nat_beq_true _ _).mp M560_eq_check
  simp only [nat_mul_eq, nat_pow_eq] at h
  rw [pow560_split B80]
  exact h

private lemma M560_pos : 0 < M560 := by
  rw [M560_eq, B80_eq]; positivity

private lemma B80_lt_M560 : B80 < M560 := by
  rw [M560_eq]
  have hB : 1 < B80 := by rw [B80_eq]; norm_num
  simpa using Nat.pow_lt_pow_right hB (by decide : 1 < 560)

private def prodEFuel : Nat → Nat → Nat → Nat → (Nat × Nat)
  | 0, lo, hi, bm =>
    if Nat.ble hi lo then (1, bm)
    else (Nat.mod (Nat.sub (Nat.add M560 1) bm) M560, Nat.mod (Nat.mul bm B80) M560)
  | Nat.succ fuel, lo, hi, bm =>
    if Nat.ble hi lo then (1, bm)
    else if Nat.beq (Nat.add lo 1) hi then
      let f := Nat.mod (Nat.sub (Nat.add M560 1) bm) M560
      let bm' := Nat.mod (Nat.mul bm B80) M560
      (f, bm')
    else
      let mid := Nat.div (Nat.add lo hi) 2
      let (pL, bmMid) := prodEFuel fuel lo mid bm
      let (pR, bmHi) := prodEFuel fuel mid hi bmMid
      (Nat.mod (Nat.mul pL pR) M560, bmHi)

private theorem prodE559_ok : (prodEFuel 10 1 560 B80).1 = certVal := rfl

private lemma zmod_one_sub_cast (bm : Nat) (hbm : bm < M560) :
    ((Nat.mod (Nat.sub (Nat.add M560 1) bm) M560 : Nat) : ZMod M560) = 1 - (bm : ZMod M560) := by
  rw [nat_mod_eq, ZMod.natCast_mod, nat_sub_eq, nat_add_eq]
  apply eq_sub_of_add_eq
  rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : bm ≤ M560 + 1), Nat.cast_add,
      ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma prodEFuel_cast (fuel lo hi bm : Nat)
    (hbound : hi - lo ≤ 2 ^ fuel) (hbm_lt : bm < M560)
    (hbm : (bm : ZMod M560) = (B80 : ZMod M560) ^ lo) :
    (prodEFuel fuel lo hi bm).2 < M560 ∧
    ((prodEFuel fuel lo hi bm).1 : ZMod M560) =
      ∏ m ∈ Finset.Ico lo hi, (1 - (B80 : ZMod M560) ^ m) ∧
    ((prodEFuel fuel lo hi bm).2 : ZMod M560) = (B80 : ZMod M560) ^ (max lo hi) := by
  induction fuel generalizing lo hi bm with
  | zero =>
    unfold prodEFuel
    have hle1 : hi - lo ≤ 1 := by simpa using hbound
    by_cases h : hi ≤ lo
    · rw [if_pos ((nat_ble_true hi lo).mpr h)]
      refine ⟨hbm_lt, ?_, ?_⟩
      · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, Nat.cast_one]
      · rw [Nat.max_eq_left h]; exact hbm
    · rw [if_neg (fun hb => h ((nat_ble_true hi lo).mp hb))]
      have hhi : hi = lo + 1 := by omega
      subst hhi
      refine ⟨by rw [nat_mod_eq]; exact Nat.mod_lt _ M560_pos, ?_, ?_⟩
      · rw [zmod_one_sub_cast bm hbm_lt, hbm, Nat.Ico_succ_singleton, Finset.prod_singleton]
      · dsimp only
        rw [Nat.max_eq_right (by omega), nat_mod_eq, nat_mul_eq, ZMod.natCast_mod, Nat.cast_mul,
            hbm, pow_succ]
  | succ fuel ih =>
    unfold prodEFuel
    by_cases h : hi ≤ lo
    · rw [if_pos ((nat_ble_true hi lo).mpr h)]
      refine ⟨hbm_lt, ?_, ?_⟩
      · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, Nat.cast_one]
      · rw [Nat.max_eq_left h]; exact hbm
    · rw [if_neg (fun hb => h ((nat_ble_true hi lo).mp hb))]
      by_cases h1 : lo + 1 = hi
      · rw [if_pos ((nat_beq_true _ hi).mpr (by simpa [nat_add_eq] using h1))]
        subst h1
        dsimp only
        refine ⟨by rw [nat_mod_eq]; exact Nat.mod_lt _ M560_pos, ?_, ?_⟩
        · rw [zmod_one_sub_cast bm hbm_lt, hbm, Nat.Ico_succ_singleton, Finset.prod_singleton]
        · rw [Nat.max_eq_right (by omega), nat_mod_eq, nat_mul_eq, ZMod.natCast_mod, Nat.cast_mul,
              hbm, pow_succ]
      · rw [if_neg (fun hb => h1 (by simpa [nat_add_eq] using (nat_beq_true _ hi).mp hb))]
        dsimp only
        rw [nat_add_eq, nat_div_eq]
        set mid := (lo + hi) / 2
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        have hmid1 : mid - lo ≤ 2 ^ fuel := by omega
        have hmid2 : hi - mid ≤ 2 ^ fuel := by omega
        have hlm : lo ≤ mid := by omega
        have hmh : mid ≤ hi := by omega
        obtain ⟨hbmMid_lt, hpL, hbmMid⟩ := ih lo mid bm hmid1 hbm_lt hbm
        rw [Nat.max_eq_right hlm] at hbmMid
        obtain ⟨hbmHi_lt, hpR, hbmHi⟩ := ih mid hi (prodEFuel fuel lo mid bm).2 hmid2 hbmMid_lt hbmMid
        rw [Nat.max_eq_right hmh] at hbmHi
        refine ⟨hbmHi_lt, ?_, ?_⟩
        · rw [nat_mod_eq, nat_mul_eq, ZMod.natCast_mod, Nat.cast_mul, hpL, hpR]
          exact Finset.prod_Ico_consecutive (fun m => 1 - (B80 : ZMod M560) ^ m) hlm hmh
        · rw [Nat.max_eq_right (by omega)]; exact hbmHi

private def addTermMod (acc i : Nat) (c : Int) : Nat :=
  let bi := powMod16Aux 3 B80 i M560 1
  match c with
  | Int.ofNat n => Nat.mod (Nat.add acc (Nat.mul n bi)) M560
  | Int.negSucc n =>
    let t := Nat.mod (Nat.mul (Nat.add n 1) bi) M560
    Nat.mod (Nat.add acc (Nat.sub M560 t)) M560

private def evalNzE (acc : Nat) : List (Nat × Int) → Nat
  | [] => acc
  | (i, c) :: rest => evalNzE (addTermMod acc i c) rest

private theorem evalNzE_ok : evalNzE 0 nzE = certVal := rfl

private lemma addTermMod_cast (acc i : Nat) (c : Int) (hi : i < 16 ^ 3) :
    ((addTermMod acc i c : Nat) : ZMod M560) =
      (acc : ZMod M560) + (c : ZMod M560) * (B80 : ZMod M560) ^ i := by
  unfold addTermMod
  have hbi : ((powMod16Aux 3 B80 i M560 1 : Nat) : ZMod M560) = (B80 : ZMod M560) ^ i := by
    rw [powMod16Aux_cast 3 B80 i M560 1 hi, Nat.cast_one, one_mul]
  cases c with
  | ofNat n =>
    simp only [nat_mod_eq, nat_add_eq, nat_mul_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      Int.ofNat_eq_natCast, Int.cast_natCast, hbi]
  | negSucc n =>
    dsimp only
    set t := Nat.mod (Nat.mul (Nat.add n 1) (powMod16Aux 3 B80 i M560 1)) M560
    have ht_lt : t < M560 := by
      simpa [t, nat_mod_eq] using Nat.mod_lt _ M560_pos
    have ht_cast : ((M560 - t : Nat) : ZMod M560) = -(t : ZMod M560) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt ht_lt), ZMod.natCast_self]
    have ht_val : (t : ZMod M560) = ((n + 1 : Nat) : ZMod M560) * (B80 : ZMod M560) ^ i := by
      simp only [t, nat_mod_eq, nat_mul_eq, nat_add_eq, ZMod.natCast_mod, Nat.cast_mul, hbi]
    rw [nat_mod_eq, nat_add_eq, nat_sub_eq, ZMod.natCast_mod, Nat.cast_add, ht_cast, ht_val]
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    ring

private lemma evalNzE_cast (acc : Nat) (ls : List (Nat × Int)) (hhi : ∀ ic ∈ ls, ic.1 < 16 ^ 3) :
    ((evalNzE acc ls : Nat) : ZMod M560) =
      (acc : ZMod M560) + (((polyOfList ls).eval (B80 : ℤ) : ℤ) : ZMod M560) := by
  induction ls generalizing acc with
  | nil => simp [evalNzE, polyOfList]
  | cons ic rest ih =>
    obtain ⟨i, c⟩ := ic
    have hpoly : polyOfList ((i, c) :: rest) = Polynomial.monomial i c + polyOfList rest := by
      simp [polyOfList]
    rw [evalNzE, hpoly, Polynomial.eval_add, Polynomial.eval_monomial,
        ih (addTermMod acc i c) (fun x hx => hhi x (List.mem_cons_of_mem _ hx)),
        addTermMod_cast acc i c (hhi (i, c) List.mem_cons_self)]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring

private lemma E_559_eval_eq_E_cert_eval_zmod :
    (((E 559 - E_cert).eval (B80 : ℤ) : ℤ) : ZMod M560) = 0 := by
  have h1 : (((E 559).eval (B80 : ℤ) : ℤ) : ZMod M560) = (certVal : ZMod M560) := by
    have hpe := (prodEFuel_cast 10 1 560 B80 (by decide) B80_lt_M560 (by simp)).2.1
    rw [prodE559_ok] at hpe
    rw [hpe]
    unfold E
    rw [Polynomial.eval_prod, Int.cast_prod]
    rw [Finset.prod_Ico_eq_prod_range]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [add_comm 1 m]
  have h2 : ((E_cert.eval (B80 : ℤ) : ℤ) : ZMod M560) = (certVal : ZMod M560) := by
    have hhi : ∀ ic ∈ nzE, ic.1 < 16 ^ 3 := by
      have hall : nzE.all (fun ic => Nat.ble ic.1 559) = true := rfl
      intro ic hic
      have hle := (nat_ble_true ic.1 559).mp (List.all_eq_true.mp hall ic hic)
      omega
    have he := evalNzE_cast 0 nzE hhi
    rw [evalNzE_ok, Nat.cast_zero, zero_add] at he
    exact he.symm
  rw [Polynomial.eval_sub, Int.cast_sub, h1, h2, sub_self]

private lemma E_559_coeff_eq_E_cert (j : ℕ) (hj : j < 560) :
    (E 559).coeff j = E_cert.coeff j := by
  set D : Polynomial ℤ := E 559 - E_cert
  have hdvd560 : ((B80 : ℤ) ^ 560) ∣ D.eval (B80 : ℤ) := by
    have hz : ((D.eval (B80 : ℤ) : ℤ) : ZMod M560) = 0 := E_559_eval_eq_E_cert_eval_zmod
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (D.eval (B80 : ℤ)) M560).mp hz
    rw [M560_eq, Nat.cast_pow] at hdiv
    exact hdiv
  have habs_cert : ∀ i, |E_cert.coeff i| ≤ 39 := by
    have hall : nzE.all (fun ic => Nat.ble ic.2.natAbs 1) = true := rfl
    have hlen : nzE.length = 39 := rfl
    intro i
    have h1 : ∀ ic ∈ nzE, |ic.2| ≤ 1 := by
      intro ic hic
      have hb := (nat_ble_true ic.2.natAbs 1).mp (List.all_eq_true.mp hall ic hic)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hb
    simpa [E_cert, hlen] using abs_polyOfList_coeff_le nzE i h1
  have hD_zero : ∀ k < 560, D.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hdeg : D.natDegree < k
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
      · have hkle : k ≤ D.natDegree := by omega
        have hdvd_k1 : ((B80 : ℤ) ^ (k + 1)) ∣ D.eval (B80 : ℤ) :=
          dvd_trans (pow_dvd_pow (B80 : ℤ) (by omega : k + 1 ≤ 560)) hdvd560
        have heval : D.eval (B80 : ℤ) =
            ∑ i ∈ Finset.range (D.natDegree + 1), D.coeff i * (B80 : ℤ) ^ i :=
          Polynomial.eval_eq_sum_range (p := D) (B80 : ℤ)
        rw [heval] at hdvd_k1
        have hmem : k ∈ Finset.range (D.natDegree + 1) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ hmem] at hdvd_k1
        have hrest_dvd : ((B80 : ℤ) ^ (k + 1)) ∣
            ∑ i ∈ (Finset.range (D.natDegree + 1)).erase k, D.coeff i * (B80 : ℤ) ^ i := by
          refine Finset.dvd_sum fun i hi => ?_
          have hine : i ≠ k := (Finset.mem_erase.mp hi).1
          by_cases hil : i < k
          · rw [ih i hil (by omega), zero_mul]; exact dvd_zero _
          · have hge : k + 1 ≤ i := by omega
            exact dvd_mul_of_dvd_right (pow_dvd_pow (B80 : ℤ) hge) _
        have hterm_dvd : ((B80 : ℤ) ^ (k + 1)) ∣ D.coeff k * (B80 : ℤ) ^ k :=
          (dvd_add_left hrest_dvd).mp hdvd_k1
        rw [pow_succ, mul_comm ((B80 : ℤ) ^ k) (B80 : ℤ)] at hterm_dvd
        have hBpos : (0 : ℤ) < (B80 : ℤ) := by rw [B80_eq]; positivity
        have hBpow_ne : (B80 : ℤ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hBpos)
        have hB_dvd : (B80 : ℤ) ∣ D.coeff k := by
          rcases hterm_dvd with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have ht' : D.coeff k * (B80 : ℤ) ^ k = ((B80 : ℤ) * t) * (B80 : ℤ) ^ k := by
            linarith
          exact mul_right_cancel₀ hBpow_ne ht'
        have habs_D : |D.coeff k| < (B80 : ℤ) := by
          have hE_lt : |(E 559).coeff k| < (2 : ℤ) ^ 78 :=
            lt_of_le_of_lt (abs_E_coeff_le_Qpoly 559 k) (Qpoly_coeff_lt_2_pow_78 k hk)
          have hc_le : |E_cert.coeff k| ≤ 39 := habs_cert k
          have hsub : |D.coeff k| ≤ |(E 559).coeff k| + |E_cert.coeff k| := by
            simpa [D, Polynomial.coeff_sub] using abs_sub ((E 559).coeff k) (E_cert.coeff k)
          have hB80_val : (B80 : ℤ) = (2 : ℤ) ^ 80 := by exact_mod_cast B80_eq
          have h278 : (2 : ℤ) ^ 78 + 39 < (2 : ℤ) ^ 80 := by norm_num
          linarith
        exact Int.eq_zero_of_abs_lt_dvd hB_dvd habs_D
  have h0 := hD_zero j hj
  simp only [D, Polynomial.coeff_sub] at h0
  omega

private def dotSparse (t : VTree) (n : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (i, c) :: rest =>
    if Nat.ble i n then Int.add (Int.mul c (vGet t (Nat.sub n i))) (dotSparse t n rest)
    else dotSparse t n rest

private lemma dotSparse_eq_sum (t : VTree) (n : Nat) (ls : List (Nat × Int)) :
    dotSparse t n ls =
      ∑ j ∈ Finset.range (n + 1), (polyOfList ls).coeff j * vGet t (n - j) := by
  induction ls with
  | nil => simp [dotSparse, polyOfList]
  | cons ic rest ih =>
    obtain ⟨i, c⟩ := ic
    have hpoly : polyOfList ((i, c) :: rest) = Polynomial.monomial i c + polyOfList rest := by
      simp [polyOfList]
    rw [dotSparse, hpoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_monomial, add_mul, Finset.sum_add_distrib, ← ih]
    have hsingle :
        (∑ j ∈ Finset.range (n + 1), (if i = j then c else 0) * vGet t (n - j)) =
          if i ≤ n then c * vGet t (n - i) else 0 := by
      have hite : ∀ j, (if i = j then c else 0) * vGet t (n - j) =
          if i = j then c * vGet t (n - j) else 0 := fun j => by split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_ite_eq (Finset.range (n + 1)) i (fun j => c * vGet t (n - j))]
      by_cases hin : i ≤ n
      · rw [if_pos (Finset.mem_range.mpr (by omega)), if_pos hin]
      · rw [if_neg (fun h => hin (by have := Finset.mem_range.mp h; omega)), if_neg hin]
    rw [hsingle]
    by_cases hin : i ≤ n
    · rw [if_pos ((nat_ble_true i n).mpr hin), if_pos hin, int_add_eq, int_mul_eq, nat_sub_eq]
    · rw [if_neg (fun h => hin ((nat_ble_true i n).mp h)), if_neg hin, zero_add]

private def pTree : VTree := VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310]) (VTree.leaf [14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345])) (VTree.node (VTree.leaf [4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365]) (VTree.leaf [342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895]))) (VTree.node (VTree.node (VTree.leaf [15065878135, 16670689208, 18440293320, 20390982757, 22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582, 49686288421, 54770336324, 60356673280, 66493182097, 73232243759, 80630964769, 88751778802, 97662728555, 107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102, 228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750]) (VTree.leaf [435157697830, 476715857290, 522115831195, 571701605655, 625846753120, 684957390936, 749474411781, 819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652, 1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125, 3972999029388, 4328363658647, 4714566886083, 5134205287973, 5590088317495, 6085253859260, 6622987708040, 7206841706490, 7840656226137, 8528581302375])) (VTree.node (VTree.leaf [9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287, 15285151248481, 16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615, 29454549941750, 31946390696157, 34643126322519, 37561133582570, 40718063627362, 44132934884255, 47826239745920, 51820051838712, 56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585, 105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445]) (VTree.leaf [156618412527946, 169296722391554, 182973889854026, 197726516681672, 213636919820625, 230793554364681, 249291451168559, 269232701252579, 290726957916112, 313891991306665, 338854264248680, 365749566870782, 394723676655357, 425933084409356, 459545750448675, 495741934760846, 534715062908609, 576672674947168, 621837416509615, 670448123060170, 722760953690372, 779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606, 1218374349844333, 1312051800816215, 1412749565173450, 1520980492851175, 1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075])))) (VTree.node (VTree.node (VTree.node (VTree.leaf [2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773, 3652430836071053, 3925922161489422, 4219388528587095, 4534253126900886, 4872038056472084, 5234371069753672, 5622992691950605, 6039763882095515, 6486674127079088, 6965850144195831, 7479565078510584, 8030248384943040, 8620496275465025, 9253082936723602, 9930972392403501, 10657331232548839, 11435542077822104, 12269218019229465, 13162217895057704, 14118662665280005, 15142952738857194, 16239786535829663, 17414180133147295, 18671488299600364, 20017426762576945, 21458096037352891, 23000006655487337, 24650106150830490]) (VTree.leaf [26415807633566326, 28305020340996003, 30326181989842964, 32488293351466654, 34800954869440830, 37274405776748077, 39919565526999991, 42748078035954696, 45772358543578028, 49005643635237875, 52462044228828641, 56156602112874289, 60105349839666544, 64325374609114550, 68834885946073850, 73653287861850339, 78801255302666615, 84300815636225119, 90175434980549623, 96450110192202760, 103151466321735325, 110307860425292772, 117949491546113972, 126108517833796355, 134819180623301520, 144117936527873832, 154043597379576030, 164637479165761044, 175943559810422753, 188008647052292980, 200882556287683159, 214618299743286299, 229272286871217150, 244904537455382406, 261578907351144125])) (VTree.node (VTree.leaf [279363328483702152, 298330063062758076, 318555973788329084, 340122810048577428, 363117512048110005, 387632532919029223, 413766180933342362, 441622981929358437, 471314064268398780, 502957566506000020, 536679070310691121, 572612058898037559, 610898403751884101, 651688879997206959, 695143713458946040, 741433159884081684, 790738119649411319, 843250788562528427, 899175348396088349, 958728697912338045, 1022141228367345362, 1089657644424399782, 1161537834849962850, 1238057794119125085, 1319510599727473500, 1406207446561484054, 1498478743590581081, 1596675274490756791, 1701169427975813525, 1812356499739472950, 1930656072350465812, 2056513475336633805, 2190401332423765131, 2332821198543892336, 2484305294265418180]) (VTree.leaf [2645418340688763701, 2816759503217942792, 2998964447736452194, 3192707518433532826, 3398704041358160275, 3617712763867604423, 3850538434667429186, 4098034535626594791, 4361106170762284114, 4640713124699623515, 4937873096788191655, 5253665124416975163, 5589233202595404488, 5945790114707874597, 6324621482504294325, 6727090051741041926, 7154640222653942321, 7608802843339879269, 8091200276484465581, 8603551759348655060, 9147679068859117602, 9725512513742021729, 10339097267123947241, 10990600063775926994, 11682316277192317780, 12416677403151190382, 13196258966925435702, 14023788883518847344, 14902156290309948968, 15834420884488187770, 16823822787139235544, 17873792969689876004, 18987964267331664557, 20170183018805933659, 21424521360255636320]))) (VTree.node (VTree.node (VTree.leaf [22755290216580025259, 24167053021441363961, 25664640213837714846, 27253164546230421739, 28938037257084798150, 30724985147095051099, 32620068617410232189, 34629700713903575934, 36760667241831527309, 39020148000237259665, 41415739207102358378, 43955477170518116534, 46647863284229267991, 49501890409405150715, 52527070729108240605, 55733465144636286656, 59131714309169618645, 62733071376043079215, 66549436566966297367, 70593393646562135510, 74878248419470886233, 79418069346443402240, 84227730407729499781, 89322956321353645667, 94720370257893471820, 100437544171752847604, 106493051905239118581, 112906525199196103354, 119698712782720205954, 126891542690981418000, 134508188001572923840, 142573136155347404229, 151112262071917313678, 160152905244553715585, 169723951046458040965]) (VTree.leaf [179855916453958267598, 190581040442651931034, 201933379285114688629, 213948907032733069132, 226665621435831345565, 240123655613925192081, 254365395758574199975, 269435605212954994471, 285381555241961986287, 302253162872576636605, 320103136152993290544, 338987127249525432549, 358963893768162876613, 380095468763120598477, 402447339861711475160, 426088638015652413417, 451092336355096099864, 477535459708164115593, 505499305314204629558, 535069675351607262125, 566337121865805599675, 599397204782301852926, 634350763653787028583, 671304203896731807232, 710369798236628238005, 751666004194993125591, 795317798414758232180, 841457028742823649455, 890222784951928088294, 941761789114997698055, 996228806608573411012, 1053787078862455346513, 1114608778936426484248, 1178875491155735802646, 1246778716001272919665])) (VTree.node (VTree.leaf [1318520401612270233223, 1394313503224447816939, 1474382572040363953132, 1558964374994977806173, 1648308547066172438760, 1742678277747760981187, 1842351033503159891466, 1947619317987658064007, 2058791472042884901563, 2176192515439287461625, 2300165032574323995027, 2431070104309287327876, 2569288288377098289281, 2715220650772245313220, 2869289850802400662045, 3031941282464413132742, 3203644275096202070012, 3384893356244349844341, 3576209579998154653671, 3778141924035171537110, 3991268758958164118300, 4216199393504640098482, 4453575699570940947378, 4704073821002175842062, 4968405970488126319775, 5247322318923878793976, 5541612982013113936133, 5852110108921301661040, 6179690078238084808000, 6525275806549652788115, 6889839175409542385648, 7274403582551733377346, 7680046623716094332553, 8107902911527474124146, 8559167038437716736150]) (VTree.leaf [9035096690829005915201, 9537015921990240021538, 10066318591787500106586, 10624471981512075020731, 11213020592521695111580, 11833590138006300416410, 12487891737367521803652, 13177726323474524612308, 13904989273245567335012, 14671675272840783232475, 15479883428970761068959, 16331822638729701493803, 17229817230617210720599, 18176312890390861435034, 19173882885687454484110, 20225234604409151266221, 21333216422211708570598, 22500824915577356165493, 23731212437346370138355, 25027695072821279146420, 26393760995005382968154, 27833079238879849385687, 29349508915133986374841, 30947108885217475101876, 32630147920163234060900, 34403115367205050943160, 36270732348871285128752, 38237963520943177237554, 40310029416409244587122, 42492419404397720872600, 44790905293907018009131, 47211555614160398040338, 49760750604354432757376, 52445197947746313627407, 55271949286085137715955]))))
private theorem checkEP_ok :
    allRangeFuel (fun n => intEq (dotSparse pTree n nzE) (if Nat.beq n 0 then 1 else 0)) 11 0 560 = true := rfl

private lemma E_559_coeff_zero : (E 559).coeff 0 = 1 := by
  rw [E_559_coeff_eq_E_cert 0 (by decide)]
  unfold E_cert
  rw [← coeffNzE_eq]
  rfl

private lemma pTree_eq_pt (n : Nat) (hn : n < 560) : vGet pTree n = (OMA.S_oeis_a224418.p n : ℤ) := by
  have hP : ∀ k < 560, vGet pTree k = (P 559 k : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hdot := intEq_true (allRangeFuel_sound _ 11 0 560 checkEP_ok k (Nat.zero_le _) hk)
      rw [dotSparse_eq_sum] at hdot
      have h1 : (∑ j ∈ Finset.range (k + 1), (E 559).coeff j * vGet pTree (k - j)) =
          if k = 0 then 1 else 0 := by
        have hsum_eq : (∑ j ∈ Finset.range (k + 1), (E 559).coeff j * vGet pTree (k - j)) =
            ∑ j ∈ Finset.range (k + 1), E_cert.coeff j * vGet pTree (k - j) :=
          Finset.sum_congr rfl fun j hj => by
            rw [E_559_coeff_eq_E_cert j (by have := Finset.mem_range.mp hj; omega)]
        rw [hsum_eq]
        simpa [E_cert, nat_beq_true] using hdot
      have h2 : (∑ j ∈ Finset.range (k + 1), (E 559).coeff j * (P 559 (k - j) : ℤ)) =
          if k = 0 then 1 else 0 := by
        have hmul := Ppoly_mul_E 559 k hk
        rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (E 559).coeff a * (Ppoly 559).coeff b)] at hmul
        rw [← hmul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Ppoly_coeff 559 (k - j) (by omega)]
      have hmem0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
      rw [← Finset.add_sum_erase _ _ hmem0] at h1 h2
      have hrest :
          (∑ j ∈ (Finset.range (k + 1)).erase 0, (E 559).coeff j * vGet pTree (k - j)) =
            ∑ j ∈ (Finset.range (k + 1)).erase 0, (E 559).coeff j * (P 559 (k - j) : ℤ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hjlt : j < k + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        rw [ih (k - j) (by omega) (by omega)]
      rw [hrest, E_559_coeff_zero, Nat.sub_zero, one_mul] at h1
      rw [E_559_coeff_zero, Nat.sub_zero, one_mul] at h2
      linarith
  rw [hP n hn, P_of_le 559 n (by omega)]


/-! ### Part 4: Trial-division primality and prime-factor coverage -/

private def isPrimeTrialAux (q : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | Nat.succ fuel, d =>
    if Nat.ble (Nat.add q 1) (Nat.mul d d) then true
    else if Nat.beq (Nat.mod q d) 0 then false
    else isPrimeTrialAux q fuel (Nat.add d 1)

private def isPrimeTrial (q : Nat) : Bool :=
  if Nat.ble 2 q then isPrimeTrialAux q 130 2 else false

private lemma isPrimeTrialAux_sound (q : Nat) :
    ∀ fuel d, isPrimeTrialAux q fuel d = true →
      ∀ k, d ≤ k → k * k ≤ q → ¬ (k ∣ q)
  | 0, _, h => absurd h Bool.false_ne_true
  | Nat.succ fuel, d, h => by
    unfold isPrimeTrialAux at h
    by_cases hstop : q + 1 ≤ d * d
    · intro k hdk hkq
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hb1 : Nat.ble (Nat.add q 1) (Nat.mul d d) = false :=
        Bool.eq_false_iff.mpr fun ht => hstop (by simpa [nat_add_eq, nat_mul_eq] using (nat_ble_true _ _).mp ht)
      rw [hb1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hd0 : q % d = 0
      · have hb2 : Nat.beq (Nat.mod q d) 0 = true :=
          (nat_beq_true _ _).mpr (by simpa [nat_mod_eq] using hd0)
        rw [hb2] at h
        exact absurd h Bool.false_ne_true
      · have hb2 : Nat.beq (Nat.mod q d) 0 = false :=
          Bool.eq_false_iff.mpr fun ht => hd0 (by simpa [nat_mod_eq] using (nat_beq_true _ _).mp ht)
        rw [hb2] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have ih := isPrimeTrialAux_sound q fuel (d + 1) (by simpa [nat_add_eq] using h)
        intro k hdk hkq hkdvd
        by_cases heq : k = d
        · subst heq
          exact hd0 (Nat.mod_eq_zero_of_dvd hkdvd)
        · exact ih k (by omega) hkq hkdvd

private lemma isPrimeTrial_sound {q : Nat} (h : isPrimeTrial q = true) : q.Prime := by
  unfold isPrimeTrial at h
  by_cases hq2 : 2 ≤ q
  · rw [if_pos ((nat_ble_true 2 q).mpr hq2)] at h
    have hno := isPrimeTrialAux_sound q 130 2 h
    by_contra hnp
    have hmf_p : (Nat.minFac q).Prime := Nat.minFac_prime (by omega)
    have hmf_ge : 2 ≤ Nat.minFac q := hmf_p.two_le
    have hmf_sq : Nat.minFac q * Nat.minFac q ≤ q := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    exact hno (Nat.minFac q) hmf_ge hmf_sq (Nat.minFac_dvd q)
  · rw [if_neg (fun hb => hq2 ((nat_ble_true 2 q).mp hb))] at h
    exact absurd h Bool.false_ne_true

private def stripOne (p : Nat) : Nat → Nat → Nat
  | 0, m => m
  | Nat.succ fuel, m =>
    if Nat.beq (Nat.mod m p) 0 then stripOne p fuel (Nat.div m p) else m

private def stripFactors : Nat → List Nat → Nat
  | m, [] => m
  | m, p :: ps => stripFactors (stripOne p 10 m) ps

private lemma stripOne_dvd {p r : Nat} (hp : p.Prime) (hr : r.Prime) (hne : r ≠ p) :
    ∀ fuel m, r ∣ m → r ∣ stripOne p fuel m
  | 0, _, hrm => hrm
  | Nat.succ fuel, m, hrm => by
    unfold stripOne
    by_cases hdiv : m % p = 0
    · rw [if_pos ((nat_beq_true _ _).mpr (by simpa [nat_mod_eq] using hdiv))]
      apply stripOne_dvd hp hr hne fuel (Nat.div m p)
      have hp_dvd : p ∣ m := Nat.dvd_of_mod_eq_zero hdiv
      have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hp_dvd
      have hrm' : r ∣ p * (m / p) := by rwa [hm_eq]
      rcases hr.dvd_mul.mp hrm' with hrp | hrq
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp) hne
      · simpa [nat_div_eq] using hrq
    · rw [if_neg (fun hb => hdiv (by simpa [nat_mod_eq] using (nat_beq_true _ _).mp hb))]
      exact hrm

private lemma mem_of_stripFactors_eq_one {n r : Nat} {rs : List Nat}
    (hr : r.Prime) (hrn : r ∣ n)
    (hallP : ∀ p ∈ rs, p.Prime)
    (hstrip : stripFactors n rs = 1) :
    r ∈ rs := by
  by_contra hnot
  have hdvd : ∀ (m : Nat) (ls : List Nat),
      r ∣ m → (∀ p ∈ ls, p.Prime) → (∀ p ∈ ls, p ≠ r) →
      r ∣ stripFactors m ls := by
    intro m ls
    induction ls generalizing m with
    | nil => intro hrm _ _; exact hrm
    | cons p rest ih =>
      intro hrm hpall hneall
      unfold stripFactors
      have hp : p.Prime := hpall p List.mem_cons_self
      have hne : r ≠ p := Ne.symm (hneall p List.mem_cons_self)
      exact ih (stripOne p 10 m) (stripOne_dvd hp hr hne 10 m hrm)
        (fun x hx => hpall x (List.mem_cons_of_mem _ hx))
        (fun x hx => hneall x (List.mem_cons_of_mem _ hx))
  have hneall : ∀ p ∈ rs, p ≠ r := fun p hp heq => hnot (heq ▸ hp)
  have hr1 : r ∣ 1 := by
    have := hdvd n rs hrn hallP hneall
    rwa [hstrip] at this
  exact hr.not_dvd_one hr1

/-! ### Part 5: 96-bit packed-Nat polynomial representation and SWAR Barrett reduction -/

private def B96 : Nat := Nat.pow 2 96
private def TWO48 : Nat := Nat.pow 2 48
private def LO48 : Nat := Nat.sub TWO48 1
private def HI48 : Nat := Nat.mul LO48 TWO48

private lemma B96_eq : B96 = 2 ^ 96 := rfl
private lemma TWO48_eq : TWO48 = 2 ^ 48 := rfl
private lemma B96_pos : 0 < B96 := by rw [B96_eq]; positivity
private lemma TWO48_pos : 0 < TWO48 := by rw [TWO48_eq]; positivity
private lemma HI48_eq : HI48 = (2 ^ 48 - 1) * 2 ^ 48 := rfl
private lemma HI48_lt_B96 : HI48 < B96 := by
  rw [HI48_eq, B96_eq]
  have h96 : (2 : ℕ) ^ 96 = 2 ^ 48 * 2 ^ 48 := by rw [← pow_add]
  have h48 : 0 < (2 : ℕ) ^ 48 := by positivity
  rw [h96, Nat.sub_mul, one_mul]
  have : 2 ^ 48 ≤ 2 ^ 48 * 2 ^ 48 := Nat.le_mul_of_pos_left _ h48
  omega

private def mkOnes (k : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow B96 k) 1) (Nat.sub B96 1)

private lemma mkOnes_eq_sum (k : Nat) : mkOnes k = ∑ i ∈ Finset.range k, B96 ^ i := by
  unfold mkOnes
  rw [nat_div_eq, nat_sub_eq, nat_sub_eq, nat_pow_eq]
  have h1 : 1 ≤ B96 := by rw [B96_eq]; norm_num
  have hpos : 0 < B96 - 1 := by rw [B96_eq]; norm_num
  have hmul : (∑ i ∈ Finset.range k, B96 ^ i) * (B96 - 1) = B96 ^ k - 1 :=
    geom_sum_mul_of_one_le h1 k
  rw [← hmul, Nat.mul_div_cancel _ hpos]

private def coeff96 (A i : Nat) : Nat := (A / B96 ^ i) % B96

private noncomputable def toPoly (q len A : Nat) : Polynomial (ZMod q) :=
  ∑ i ∈ Finset.range len, Polynomial.C ((coeff96 A i : ℕ) : ZMod q) * Polynomial.X ^ i

private def LanesLt (bound len A : Nat) : Prop :=
  A < B96 ^ len ∧ ∀ i < len, coeff96 A i < bound

private lemma coeff96_lt_B96 (A i : Nat) : coeff96 A i < B96 :=
  Nat.mod_lt _ B96_pos

private lemma coeff96_zero (i : Nat) : coeff96 0 i = 0 := by
  simp [coeff96]

private lemma toPoly_zero (q len : Nat) : toPoly q len 0 = 0 := by
  simp [toPoly, coeff96_zero]

private lemma toPoly_coeff (q len A i : Nat) :
    (toPoly q len A).coeff i = if i < len then ((coeff96 A i : ℕ) : ZMod q) else 0 := by
  unfold toPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range len) i (fun j => ((coeff96 A j : ℕ) : ZMod q))]
  by_cases hi : i < len
  · rw [if_pos (Finset.mem_range.mpr hi), if_pos hi]
  · rw [if_neg (fun h => hi (Finset.mem_range.mp h)), if_neg hi]

private lemma coeff96_div_pow (A k i : Nat) : coeff96 (A / B96 ^ k) i = coeff96 A (k + i) := by
  unfold coeff96
  rw [Nat.div_div_eq_div_mul, ← pow_add]

private lemma coeff96_eq_zero_of_lt {A len i : Nat} (hA : A < B96 ^ len) (hi : len ≤ i) :
    coeff96 A i = 0 := by
  unfold coeff96
  have hle : B96 ^ len ≤ B96 ^ i := Nat.pow_le_pow_right B96_pos hi
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hA hle), Nat.zero_mod]

private lemma toPoly_of_le {q len1 len2 A : Nat} (hA : A < B96 ^ len1) (hle : len1 ≤ len2) :
    toPoly q len2 A = toPoly q len1 A := by
  ext i
  rw [toPoly_coeff, toPoly_coeff]
  by_cases h1 : i < len1
  · rw [if_pos (by omega), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : i < len2
    · rw [if_pos h2, coeff96_eq_zero_of_lt hA (by omega), Nat.cast_zero]
    · rw [if_neg h2]

private lemma nat_eq_sum_coeff96 : ∀ (len A : Nat), A < B96 ^ len →
    A = ∑ i ∈ Finset.range len, coeff96 A i * B96 ^ i
  | 0, A, hA => by
    simp only [pow_zero, Nat.lt_one_iff] at hA
    subst hA; simp
  | len + 1, A, hA => by
    have hdiv : A / B96 < B96 ^ len := by
      rw [Nat.div_lt_iff_lt_mul B96_pos, mul_comm, ← pow_succ']
      exact hA
    have ih := nat_eq_sum_coeff96 len (A / B96) hdiv
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have hshift :
        (∑ i ∈ Finset.range len, coeff96 A (i + 1) * B96 ^ (i + 1)) =
          B96 * ∑ i ∈ Finset.range len, coeff96 (A / B96) i * B96 ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : coeff96 (A / B96) i = coeff96 A (i + 1) := by
        have := coeff96_div_pow A 1 i
        simpa [pow_one, add_comm 1 i] using this
      rw [hc, pow_succ']
      ring
    rw [hshift, ← ih]
    have h0 : coeff96 A 0 = A % B96 := by simp [coeff96]
    rw [h0]
    exact (Nat.div_add_mod A B96).symm

private lemma sum_coeff96_lt_and_coeff (c : Nat → Nat) :
    ∀ len, (∀ i < len, c i < B96) →
      (∑ i ∈ Finset.range len, c i * B96 ^ i) < B96 ^ len ∧
      ∀ j < len, coeff96 (∑ i ∈ Finset.range len, c i * B96 ^ i) j = c j
  | 0, _ => ⟨by simp, fun j hj => by omega⟩
  | len + 1, hc => by
    have ih := sum_coeff96_lt_and_coeff (fun i => c (i + 1)) len
      (fun i hi => hc (i + 1) (by omega))
    have hrew : (∑ i ∈ Finset.range (len + 1), c i * B96 ^ i) =
        B96 * (∑ i ∈ Finset.range len, c (i + 1) * B96 ^ i) + c 0 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']; ring
    have hc0 : c 0 < B96 := hc 0 (by omega)
    constructor
    · rw [hrew, pow_succ']
      have hle : (∑ i ∈ Finset.range len, c (i + 1) * B96 ^ i) + 1 ≤ B96 ^ len := ih.1
      have hmul := Nat.mul_le_mul_left B96 hle
      rw [mul_add, mul_one] at hmul
      omega
    · intro j hj
      cases j with
      | zero =>
        unfold coeff96
        rw [pow_zero, Nat.div_one, hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hc0]
      | succ j =>
        have hc1 : coeff96 (B96 * (∑ i ∈ Finset.range len, c (i + 1) * B96 ^ i) + c 0) (j + 1) =
            coeff96 (∑ i ∈ Finset.range len, c (i + 1) * B96 ^ i) j := by
          have hdiv : (B96 * (∑ i ∈ Finset.range len, c (i + 1) * B96 ^ i) + c 0) / B96 =
              ∑ i ∈ Finset.range len, c (i + 1) * B96 ^ i := by
            rw [Nat.mul_add_div B96_pos, Nat.div_eq_of_lt hc0, add_zero]
          have := coeff96_div_pow (B96 * (∑ i ∈ Finset.range len, c (i + 1) * B96 ^ i) + c 0) 1 j
          rw [pow_one, hdiv, add_comm 1 j] at this
          exact this.symm
        rw [hrew, hc1, ih.2 j (by omega)]

private lemma LanesLt_mono {b1 b2 len A : Nat} (hb : b1 ≤ b2) (h : LanesLt b1 len A) :
    LanesLt b2 len A :=
  ⟨h.1, fun i hi => lt_of_lt_of_le (h.2 i hi) hb⟩

private lemma LanesLt_len_mono {b len1 len2 A : Nat} (hlen : len1 ≤ len2) (hb : 0 < b)
    (h : LanesLt b len1 A) : LanesLt b len2 A := by
  refine ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right B96_pos hlen), fun i hi => ?_⟩
  by_cases h1 : i < len1
  · exact h.2 i h1
  · rw [coeff96_eq_zero_of_lt h.1 (by omega)]; exact hb

private lemma LanesLt_add {b1 b2 len A C : Nat} (hb : b1 + b2 ≤ B96)
    (hA : LanesLt b1 len A) (hC : LanesLt b2 len C) :
    LanesLt (b1 + b2) len (A + C) ∧
    ∀ i < len, coeff96 (A + C) i = coeff96 A i + coeff96 C i := by
  have hsum : A + C = ∑ i ∈ Finset.range len, (coeff96 A i + coeff96 C i) * B96 ^ i := by
    conv_lhs => rw [nat_eq_sum_coeff96 len A hA.1, nat_eq_sum_coeff96 len C hC.1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hlt : ∀ i < len, coeff96 A i + coeff96 C i < B96 := fun i hi => by
    have := hA.2 i hi; have := hC.2 i hi; omega
  have hres := sum_coeff96_lt_and_coeff (fun i => coeff96 A i + coeff96 C i) len hlt
  rw [← hsum] at hres
  refine ⟨⟨hres.1, fun i hi => ?_⟩, hres.2⟩
  rw [hres.2 i hi]
  have := hA.2 i hi; have := hC.2 i hi; omega

private lemma toPoly_add {q b1 b2 len A C : Nat} (hb : b1 + b2 ≤ B96)
    (hA : LanesLt b1 len A) (hC : LanesLt b2 len C) :
    toPoly q len (A + C) = toPoly q len A + toPoly q len C := by
  have h := (LanesLt_add hb hA hC).2
  ext i
  rw [Polynomial.coeff_add, toPoly_coeff, toPoly_coeff, toPoly_coeff]
  by_cases hi : i < len
  · simp only [if_pos hi, h i hi, Nat.cast_add]
  · simp only [if_neg hi, add_zero]

private lemma LanesLt_sub {b1 b2 len A C : Nat} (hb : b1 ≤ B96)
    (hA : LanesLt b1 len A) (hC : LanesLt b2 len C)
    (hle : ∀ i < len, coeff96 C i ≤ coeff96 A i) :
    LanesLt b1 len (A - C) ∧
    ∀ i < len, coeff96 (A - C) i = coeff96 A i - coeff96 C i := by
  let D := ∑ i ∈ Finset.range len, (coeff96 A i - coeff96 C i) * B96 ^ i
  have hDlt : ∀ i < len, coeff96 A i - coeff96 C i < B96 := fun i hi => by
    have := hA.2 i hi; omega
  have hD := sum_coeff96_lt_and_coeff (fun i => coeff96 A i - coeff96 C i) len hDlt
  have hDC : D + C = A := by
    rw [nat_eq_sum_coeff96 len C hC.1, nat_eq_sum_coeff96 len A hA.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [← add_mul, Nat.sub_add_cancel (hle i hi')]
  have heq : A - C = D := by omega
  rw [heq]
  refine ⟨⟨hD.1, fun i hi => ?_⟩, hD.2⟩
  rw [hD.2 i hi]
  have := hA.2 i hi; omega

private lemma toPoly_sub {q b1 b2 len A C : Nat} (hb : b1 ≤ B96)
    (hA : LanesLt b1 len A) (hC : LanesLt b2 len C)
    (hle : ∀ i < len, coeff96 C i ≤ coeff96 A i) :
    toPoly q len (A - C) = toPoly q len A - toPoly q len C := by
  have h := (LanesLt_sub hb hA hC hle).2
  ext i
  rw [Polynomial.coeff_sub, toPoly_coeff, toPoly_coeff, toPoly_coeff]
  by_cases hi : i < len
  · simp only [if_pos hi, h i hi]
    rw [Nat.cast_sub (hle i hi)]
  · simp only [if_neg hi, sub_zero]

private lemma LanesLt_scalar_mul {c bc ba len A : Nat} (hc : c ≤ bc) (hb : bc * ba ≤ B96)
    (hA : LanesLt ba len A) :
    LanesLt (bc * ba + 1) len (c * A) ∧
    ∀ i < len, coeff96 (c * A) i = c * coeff96 A i := by
  have hsum : c * A = ∑ i ∈ Finset.range len, (c * coeff96 A i) * B96 ^ i := by
    conv_lhs => rw [nat_eq_sum_coeff96 len A hA.1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hlt : ∀ i < len, c * coeff96 A i < B96 := fun i hi => by
    have ha := hA.2 i hi
    have h1 : c * coeff96 A i ≤ bc * coeff96 A i := Nat.mul_le_mul_right _ hc
    by_cases hbc0 : bc = 0
    · rw [hbc0, zero_mul] at h1; exact lt_of_le_of_lt h1 B96_pos
    · have h2 : bc * coeff96 A i < bc * ba := Nat.mul_lt_mul_of_pos_left ha (by omega)
      omega
  have hres := sum_coeff96_lt_and_coeff (fun i => c * coeff96 A i) len hlt
  rw [← hsum] at hres
  refine ⟨⟨hres.1, fun i hi => ?_⟩, hres.2⟩
  rw [hres.2 i hi]
  have ha := hA.2 i hi
  have h1 : c * coeff96 A i ≤ bc * coeff96 A i := Nat.mul_le_mul_right _ hc
  have h2 : bc * coeff96 A i ≤ bc * ba := Nat.mul_le_mul_left _ (le_of_lt ha)
  omega

private lemma toPoly_scalar_mul {q c bc ba len A : Nat} (hc : c ≤ bc) (hb : bc * ba ≤ B96)
    (hA : LanesLt ba len A) :
    toPoly q len (c * A) = Polynomial.C (c : ZMod q) * toPoly q len A := by
  have h := (LanesLt_scalar_mul hc hb hA).2
  ext i
  rw [Polynomial.coeff_C_mul, toPoly_coeff, toPoly_coeff]
  by_cases hi : i < len
  · simp only [if_pos hi, h i hi, Nat.cast_mul]
  · simp only [if_neg hi, mul_zero]

private lemma LanesLt_mul {b1 b2 d1 d2 A C : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hb : d1 * b1 * b2 ≤ B96)
    (hA : LanesLt b1 d1 A) (hC : LanesLt b2 d2 C) :
    LanesLt (d1 * b1 * b2) (d1 + d2 - 1) (A * C) ∧
    ∀ k < d1 + d2 - 1, coeff96 (A * C) k =
      ∑ i ∈ Finset.range (k + 1), coeff96 A i * coeff96 C (k - i) := by
  let S : Nat → Nat := fun k => ∑ i ∈ Finset.range (k + 1), coeff96 A i * coeff96 C (k - i)
  have hS_lt : ∀ k < d1 + d2 - 1, S k < d1 * b1 * b2 := by
    intro k hk
    have hsplit : S k = ∑ i ∈ Finset.range d1,
        if i ≤ k then coeff96 A i * coeff96 C (k - i) else 0 := by
      unfold S
      have h1 : ∑ i ∈ Finset.range (k + 1), coeff96 A i * coeff96 C (k - i) =
          ∑ i ∈ Finset.range (max (k + 1) d1),
            if i ≤ k then coeff96 A i * coeff96 C (k - i) else 0 := by
        rw [← Finset.sum_filter]
        have hflt : (Finset.range (max (k + 1) d1)).filter (fun i => i ≤ k) = Finset.range (k + 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hflt]
      have h2 : ∑ i ∈ Finset.range d1, (if i ≤ k then coeff96 A i * coeff96 C (k - i) else 0) =
          ∑ i ∈ Finset.range (max (k + 1) d1),
            if i ≤ k then coeff96 A i * coeff96 C (k - i) else 0 := by
        apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
        intro i _ hi
        have hge : d1 ≤ i := by simpa [Finset.mem_range] using hi
        simp [coeff96_eq_zero_of_lt hA.1 hge]
      rw [h1, ← h2]
    rw [hsplit]
    have hterm : ∀ i ∈ Finset.range d1,
        (if i ≤ k then coeff96 A i * coeff96 C (k - i) else 0) < b1 * b2 := by
      intro i hi
      have hi1 := Finset.mem_range.mp hi
      have ha := hA.2 i hi1
      have hb1pos : 0 < b1 := lt_of_le_of_lt (Nat.zero_le _) ha
      have hb2pos : 0 < b2 := lt_of_le_of_lt (Nat.zero_le _) (hC.2 0 hd2)
      split_ifs with hik
      · by_cases hki : k - i < d2
        · exact Nat.mul_lt_mul'' ha (hC.2 (k - i) hki)
        · rw [coeff96_eq_zero_of_lt hC.1 (by omega), mul_zero]
          exact Nat.mul_pos hb1pos hb2pos
      · exact Nat.mul_pos hb1pos hb2pos
    have hsum_lt : (∑ i ∈ Finset.range d1,
        if i ≤ k then coeff96 A i * coeff96 C (k - i) else 0) <
        ∑ _i ∈ Finset.range d1, b1 * b2 :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
    simpa [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc] using hsum_lt
  have hAC : A * C = ∑ k ∈ Finset.range (d1 + d2 - 1), S k * B96 ^ k := by
    rw [nat_eq_sum_coeff96 d1 A hA.1, nat_eq_sum_coeff96 d2 C hC.1, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hbij :
        (∑ x ∈ Finset.range d1 ×ˢ Finset.range d2, coeff96 A x.1 * B96 ^ x.1 * (coeff96 C x.2 * B96 ^ x.2)) =
        ∑ k ∈ Finset.range (d1 + d2 - 1),
          ∑ x ∈ (Finset.range d1 ×ˢ Finset.range d2).filter (fun x => x.1 + x.2 = k),
            coeff96 A x.1 * coeff96 C x.2 * B96 ^ k := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)
            (t := Finset.range (d1 + d2 - 1))]
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x hx => ?_
        have hxk := (Finset.mem_filter.mp hx).2
        rw [← hxk, pow_add]; ring
      · intro x hx
        rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
        rw [Finset.mem_range] at h1 h2 ⊢; omega
    rw [hbij]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    unfold S
    have hsub : (Finset.range d1 ×ˢ Finset.range d2).filter (fun x => x.1 + x.2 = k) =
        ((Finset.range (k + 1)).filter (fun i => i < d1 ∧ k - i < d2)).image (fun i => (i, k - i)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb'⟩, hab⟩
        exact ⟨a, ⟨by omega, ha, by omega⟩, Prod.ext rfl (by omega)⟩
      · rintro ⟨i, ⟨hik, hid1, hkid2⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨hid1, hkid2⟩, by omega⟩
    rw [hsub, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
    dsimp only
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hni
    by_cases hid1 : i < d1
    · have hge : d2 ≤ k - i := by have := hni hi hid1; omega
      rw [coeff96_eq_zero_of_lt hC.1 hge, mul_zero]
    · rw [coeff96_eq_zero_of_lt hA.1 (by omega), zero_mul]
  have hres := sum_coeff96_lt_and_coeff S (d1 + d2 - 1)
    (fun k hk => lt_of_lt_of_le (hS_lt k hk) hb)
  rw [← hAC] at hres
  refine ⟨⟨hres.1, fun k hk => ?_⟩, hres.2⟩
  rw [hres.2 k hk]
  exact hS_lt k hk

private lemma toPoly_mul {q b1 b2 d1 d2 A C : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hb : d1 * b1 * b2 ≤ B96)
    (hA : LanesLt b1 d1 A) (hC : LanesLt b2 d2 C) :
    toPoly q (d1 + d2 - 1) (A * C) = toPoly q d1 A * toPoly q d2 C := by
  have hm := LanesLt_mul hd1 hd2 hb hA hC
  ext k
  rw [toPoly_coeff, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (toPoly q d1 A).coeff a * (toPoly q d2 C).coeff b)]
  by_cases hk : k < d1 + d2 - 1
  · rw [if_pos hk, hm.2 k hk, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [toPoly_coeff, toPoly_coeff, Nat.cast_mul]
    by_cases hi1 : i < d1 <;> by_cases hki2 : k - i < d2
    · simp [hi1, hki2]
    · have hge : d2 ≤ k - i := by omega
      simp [hi1, hki2, coeff96_eq_zero_of_lt hC.1 hge]
    · have hge : d1 ≤ i := by omega
      simp [hi1, hki2, coeff96_eq_zero_of_lt hA.1 hge]
    · have hge : d1 ≤ i := by omega
      simp [hi1, hki2, coeff96_eq_zero_of_lt hA.1 hge]
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [toPoly_coeff, toPoly_coeff]
    by_cases hi1 : i < d1
    · have hki2 : ¬ (k - i < d2) := by omega
      simp [hi1, hki2]
    · simp [hi1]

private lemma coeff96_testBit (X i r : Nat) (hr : r < 96) :
    (coeff96 X i).testBit r = X.testBit (96 * i + r) := by
  unfold coeff96
  rw [B96_eq, ← pow_mul, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

private lemma testBit_eq_false_of_lt_B96_pow {X len k : Nat} (hX : X < B96 ^ len)
    (hk : 96 * len ≤ k) : X.testBit k = false := by
  rw [B96_eq, ← pow_mul] at hX
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) hk))

private lemma HI48_testBit (r : Nat) (hr : r < 96) :
    HI48.testBit r = decide (48 ≤ r) := by
  rw [HI48_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h48 : 48 ≤ r
  · simp [h48, show r - 48 < 48 by omega]
  · simp [h48]

private lemma swar_hi48 (len Y : Nat) (_hY : Y < B96 ^ len) :
    Nat.div (Nat.land Y (Nat.mul HI48 (mkOnes len))) TWO48 < B96 ^ len ∧
    ∀ i < len, coeff96 (Nat.div (Nat.land Y (Nat.mul HI48 (mkOnes len))) TWO48) i =
      coeff96 Y i / TWO48 := by
  set M := Nat.mul HI48 (mkOnes len)
  have hM_sum : M = ∑ i ∈ Finset.range len, HI48 * B96 ^ i := by
    simp only [M, nat_mul_eq, mkOnes_eq_sum, Finset.mul_sum]
  have hM := sum_coeff96_lt_and_coeff (fun _ => HI48) len (fun _ _ => HI48_lt_B96)
  rw [← hM_sum] at hM
  let W := ∑ i ∈ Finset.range len, (coeff96 Y i / TWO48) * B96 ^ i
  have hW_lt : ∀ i < len, coeff96 Y i / TWO48 < B96 := fun i _ =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (coeff96_lt_B96 Y i)
  have hW := sum_coeff96_lt_and_coeff (fun i => coeff96 Y i / TWO48) len hW_lt
  have hZW : Nat.div (Nat.land Y M) TWO48 = W := by
    apply Nat.eq_of_testBit_eq
    intro k
    have hk_eq : k = 96 * (k / 96) + k % 96 := (Nat.div_add_mod k 96).symm
    set j := k / 96
    set r := k % 96
    have hr : r < 96 := Nat.mod_lt k (by decide)
    have hland : Nat.land Y M = Y &&& M := rfl
    rw [hk_eq, nat_div_eq, TWO48_eq, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        hland, Nat.testBit_and]
    by_cases hr48 : r < 48
    · have hidx : 48 + (96 * j + r) = 96 * j + (48 + r) := by omega
      rw [hidx]
      by_cases hj : j < len
      · rw [← coeff96_testBit M j (48 + r) (by omega), hM.2 j hj, HI48_testBit (48 + r) (by omega),
            decide_eq_true (by omega : 48 ≤ 48 + r), Bool.and_true]
        rw [← coeff96_testBit Y j (48 + r) (by omega), ← coeff96_testBit W j r hr, hW.2 j hj,
            TWO48_eq, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      · rw [testBit_eq_false_of_lt_B96_pow hM.1 (by omega), Bool.and_false,
            testBit_eq_false_of_lt_B96_pow hW.1 (by omega)]
    · have hidx : 48 + (96 * j + r) = 96 * (j + 1) + (r - 48) := by omega
      rw [hidx]
      have hMf : M.testBit (96 * (j + 1) + (r - 48)) = false := by
        by_cases hj1 : j + 1 < len
        · rw [← coeff96_testBit M (j + 1) (r - 48) (by omega), hM.2 (j + 1) hj1,
              HI48_testBit (r - 48) (by omega), decide_eq_false (by omega)]
        · exact testBit_eq_false_of_lt_B96_pow hM.1 (by omega)
      have hWf : W.testBit (96 * j + r) = false := by
        by_cases hj : j < len
        · rw [← coeff96_testBit W j r hr, hW.2 j hj]
          have hdiv_lt : coeff96 Y j / TWO48 < 2 ^ r := by
            have hc := coeff96_lt_B96 Y j
            rw [B96_eq] at hc
            have hdiv48 : coeff96 Y j / TWO48 < 2 ^ 48 := by
              rw [TWO48_eq, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
              exact hc
            exact lt_of_lt_of_le hdiv48 (Nat.pow_le_pow_right (by decide) (by omega))
          exact Nat.testBit_lt_two_pow hdiv_lt
        · exact testBit_eq_false_of_lt_B96_pow hW.1 (by omega)
      rw [hMf, Bool.and_false, hWf]
  rw [hZW]
  exact hW

private def reduceExact (q Mq1 hiMask : Nat) (X : Nat) : Nat :=
  let Q2 := Nat.div (Nat.land (Nat.mul X Mq1) hiMask) TWO48
  Nat.sub X (Nat.mul q Q2)

private def reduceVec (q Mq Mq1 hiMask : Nat) (X : Nat) : Nat :=
  let Q1 := Nat.div (Nat.land (Nat.mul X Mq) hiMask) TWO48
  let R1 := Nat.sub X (Nat.mul q Q1)
  reduceExact q Mq1 hiMask R1

private lemma scalar_barrett1 {q x : Nat} (hq : 0 < q) (hx : x < TWO48) :
    let t := (x * (TWO48 / q)) / TWO48
    q * t ≤ x ∧ x - q * t < 2 * q := by
  intro t
  have hdm := Nat.div_add_mod TWO48 q
  have hmod : TWO48 % q < q := Nat.mod_lt TWO48 hq
  have h1 : q * (TWO48 / q) ≤ TWO48 := by omega
  have hle : q * t ≤ x := by
    have hmul : q * (x * (TWO48 / q)) ≤ x * TWO48 := by
      calc q * (x * (TWO48 / q)) = x * (q * (TWO48 / q)) := by ring
        _ ≤ x * TWO48 := Nat.mul_le_mul_left x h1
    have hdiv : q * t * TWO48 ≤ q * (x * (TWO48 / q)) := by
      calc q * t * TWO48 = q * (t * TWO48) := by ring
        _ ≤ q * (x * (TWO48 / q)) := Nat.mul_le_mul_left q (Nat.div_mul_le_self _ _)
    have htot : q * t * TWO48 ≤ x * TWO48 := le_trans hdiv hmul
    exact Nat.le_of_mul_le_mul_right htot TWO48_pos
  have hlt : x - q * t < 2 * q := by
    by_cases hx0 : x = 0
    · subst hx0; omega
    have h2 : TWO48 < q * (TWO48 / q) + q := by omega
    have hdiv_gt : x * (TWO48 / q) < (t + 1) * TWO48 := by
      have := Nat.lt_div_mul_add (a := x * (TWO48 / q)) TWO48_pos
      simpa [t, add_mul, one_mul] using this
    have hmul_gt : q * (x * (TWO48 / q)) < q * ((t + 1) * TWO48) :=
      Nat.mul_lt_mul_of_pos_left hdiv_gt hq
    have h3 : x * TWO48 < q * (x * (TWO48 / q)) + x * q := by
      have hmul := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < x)
      linarith
    have h4 : x * TWO48 < (q * t + 2 * q) * TWO48 := by
      have hxq : x * q < q * TWO48 := by
        rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left hx hq
      linarith
    have h5 : x < q * t + 2 * q := Nat.lt_of_mul_lt_mul_right h4
    omega
  exact ⟨hle, hlt⟩

private lemma scalar_barrett2 {q r : Nat} (hq : 0 < q) (hq2 : 2 * q * q < TWO48) (hr : r < 2 * q) :
    let t := (r * (TWO48 / q + 1)) / TWO48
    q * t ≤ r ∧ r - q * t < q := by
  intro t
  have hdm := Nat.div_add_mod TWO48 q
  have hmod : TWO48 % q < q := Nat.mod_lt TWO48 hq
  by_cases hrq : r < q
  · have ht0 : t = 0 := by
      apply Nat.div_eq_of_lt
      have hle : r * (TWO48 / q + 1) ≤ (q - 1) * (TWO48 / q + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hdiv_gt : q + 1 ≤ TWO48 / q := by
        rw [Nat.le_div_iff_mul_le hq]
        have : q * q + q ≤ 2 * q * q := by nlinarith
        nlinarith
      have hstep : q * (TWO48 / q) ≤ TWO48 := by omega
      have hq1 : (q - 1) * (TWO48 / q + 1) < TWO48 := by
        have hsub : (q - 1) * (TWO48 / q + 1) + (TWO48 / q + 1) = q * (TWO48 / q) + q := by
          have hq1' : (q - 1) + 1 = q := by omega
          calc (q - 1) * (TWO48 / q + 1) + (TWO48 / q + 1)
              = ((q - 1) + 1) * (TWO48 / q + 1) := by ring
            _ = q * (TWO48 / q + 1) := by rw [hq1']
            _ = q * (TWO48 / q) + q := by ring
        omega
      omega
    rw [ht0, mul_zero, Nat.sub_zero]
    exact ⟨Nat.zero_le r, hrq⟩
  · have ht1 : t = 1 := by
      have hge : TWO48 ≤ r * (TWO48 / q + 1) := by
        have h1 : q * (TWO48 / q + 1) ≤ r * (TWO48 / q + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : TWO48 < q * (TWO48 / q + 1) := by
          rw [mul_add, mul_one]; omega
        omega
      have hlt : r * (TWO48 / q + 1) < 2 * TWO48 := by
        have h1 : r * (TWO48 / q + 1) ≤ (2 * q - 1) * (TWO48 / q + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : q * (TWO48 / q) ≤ TWO48 := by omega
        have h3 : 2 * q ≤ TWO48 / q := by
          rw [Nat.le_div_iff_mul_le hq]; linarith
        have hsub : (2 * q - 1) * (TWO48 / q + 1) + (TWO48 / q + 1) =
            2 * (q * (TWO48 / q)) + 2 * q := by
          have hq2' : (2 * q - 1) + 1 = 2 * q := by omega
          calc (2 * q - 1) * (TWO48 / q + 1) + (TWO48 / q + 1)
              = ((2 * q - 1) + 1) * (TWO48 / q + 1) := by ring
            _ = (2 * q) * (TWO48 / q + 1) := by rw [hq2']
            _ = 2 * (q * (TWO48 / q)) + 2 * q := by ring
        omega
      have hge1 : 1 ≤ t := by
        rw [Nat.le_div_iff_mul_le TWO48_pos, one_mul]; exact hge
      have hlt2 : t < 2 := by
        rw [Nat.div_lt_iff_lt_mul TWO48_pos]; exact hlt
      omega
    rw [ht1, mul_one]
    exact ⟨by omega, by omega⟩

private lemma reduceExact_sound {q len X : Nat}
    (hq : 0 < q) (hq2 : 2 * q * q < TWO48) (hX : LanesLt (2 * q) len X) :
    let R := reduceExact q (Nat.add (Nat.div TWO48 q) 1) (Nat.mul HI48 (mkOnes len)) X
    LanesLt q len R ∧ toPoly q len R = toPoly q len X := by
  dsimp only
  set Mq1 := Nat.add (Nat.div TWO48 q) 1
  have hMq1_eq : Mq1 = TWO48 / q + 1 := rfl
  have hmul_b : (TWO48 + 1) * (2 * q) ≤ B96 := by
    have hq_lt : 2 * q ≤ TWO48 - 1 := by
      have : 2 * q ≤ 2 * q * q := by nlinarith
      omega
    have hsq : (TWO48 + 1) * (TWO48 - 1) ≤ B96 := by rw [TWO48_eq, B96_eq]; norm_num
    exact le_trans (Nat.mul_le_mul_left _ hq_lt) hsq
  have hMq1_le' : Mq1 ≤ TWO48 + 1 := by
    rw [hMq1_eq]
    have : TWO48 / q ≤ TWO48 := Nat.div_le_self _ _
    omega
  have hXM := LanesLt_scalar_mul hMq1_le' hmul_b hX
  have hQ2 := swar_hi48 len (Nat.mul X Mq1) (by rw [nat_mul_eq, mul_comm]; exact hXM.1.1)
  set Q2 := Nat.div (Nat.land (Nat.mul X Mq1) (Nat.mul HI48 (mkOnes len))) TWO48
  have hQ2_lanes : LanesLt TWO48 len Q2 := by
    refine ⟨hQ2.1, fun i hi => ?_⟩
    rw [hQ2.2 i hi]
    have hc := coeff96_lt_B96 (Nat.mul X Mq1) i
    rw [B96_eq] at hc
    rw [TWO48_eq, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact hc
  have hqQ2_b : q * TWO48 ≤ B96 := by
    have hq_le : q ≤ TWO48 := by nlinarith
    have hsq : TWO48 * TWO48 ≤ B96 := by rw [TWO48_eq, B96_eq]; norm_num
    exact le_trans (Nat.mul_le_mul_right _ hq_le) hsq
  have hqQ2 := LanesLt_scalar_mul (le_refl q) hqQ2_b hQ2_lanes
  have hcoeff : ∀ i < len, coeff96 (q * Q2) i ≤ coeff96 X i ∧
      coeff96 X i - coeff96 (q * Q2) i < q := by
    intro i hi
    rw [hqQ2.2 i hi, hQ2.2 i hi, nat_mul_eq, mul_comm X Mq1, hXM.2 i hi, mul_comm Mq1, hMq1_eq]
    exact scalar_barrett2 hq hq2 (hX.2 i hi)
  have h2qB : 2 * q ≤ B96 := by
    have : 2 * q ≤ TWO48 := by nlinarith
    have : TWO48 ≤ B96 := by rw [TWO48_eq, B96_eq]; norm_num
    omega
  have hsub := LanesLt_sub h2qB hX hqQ2.1 (fun i hi => (hcoeff i hi).1)
  have hpoly_sub := toPoly_sub (q := q) h2qB hX hqQ2.1 (fun i hi => (hcoeff i hi).1)
  have hq0 : toPoly q len (q * Q2) = 0 := by
    rw [toPoly_scalar_mul (le_refl q) hqQ2_b hQ2_lanes, ZMod.natCast_self, Polynomial.C_0, zero_mul]
  unfold reduceExact
  dsimp only
  change LanesLt q len (Nat.sub X (Nat.mul q Q2)) ∧
    toPoly q len (Nat.sub X (Nat.mul q Q2)) = toPoly q len X
  rw [nat_sub_eq, nat_mul_eq]
  exact ⟨⟨hsub.1.1, fun i hi => by rw [hsub.2 i hi]; exact (hcoeff i hi).2⟩,
    by rw [hpoly_sub, hq0, sub_zero]⟩

private lemma reduceVec_sound {q len X : Nat}
    (hq : 0 < q) (hq2 : 2 * q * q < TWO48) (hX : LanesLt TWO48 len X) :
    let R := reduceVec q (Nat.div TWO48 q) (Nat.add (Nat.div TWO48 q) 1) (Nat.mul HI48 (mkOnes len)) X
    LanesLt q len R ∧ toPoly q len R = toPoly q len X := by
  dsimp only
  set Mq := Nat.div TWO48 q
  have hMq_le : Mq ≤ TWO48 := Nat.div_le_self _ _
  have hmul_b : TWO48 * TWO48 ≤ B96 := by rw [TWO48_eq, B96_eq]; norm_num
  have hXM := LanesLt_scalar_mul hMq_le hmul_b hX
  have hQ1 := swar_hi48 len (Nat.mul X Mq) (by rw [nat_mul_eq, mul_comm]; exact hXM.1.1)
  set Q1 := Nat.div (Nat.land (Nat.mul X Mq) (Nat.mul HI48 (mkOnes len))) TWO48
  have hQ1_lanes : LanesLt TWO48 len Q1 := by
    refine ⟨hQ1.1, fun i hi => ?_⟩
    rw [hQ1.2 i hi]
    have hc := coeff96_lt_B96 (Nat.mul X Mq) i
    rw [B96_eq] at hc
    rw [TWO48_eq, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact hc
  have hqQ1_b : q * TWO48 ≤ B96 := by
    have hq_le : q ≤ TWO48 := by nlinarith
    exact le_trans (Nat.mul_le_mul_right _ hq_le) hmul_b
  have hqQ1 := LanesLt_scalar_mul (le_refl q) hqQ1_b hQ1_lanes
  have hcoeff : ∀ i < len, coeff96 (q * Q1) i ≤ coeff96 X i ∧
      coeff96 X i - coeff96 (q * Q1) i < 2 * q := by
    intro i hi
    rw [hqQ1.2 i hi, hQ1.2 i hi, nat_mul_eq, mul_comm X Mq, hXM.2 i hi, mul_comm Mq]
    exact scalar_barrett1 hq (hX.2 i hi)
  have hTWO48_le : TWO48 ≤ B96 := by rw [TWO48_eq, B96_eq]; norm_num
  have hsub := LanesLt_sub hTWO48_le hX hqQ1.1 (fun i hi => (hcoeff i hi).1)
  have hpoly_sub := toPoly_sub (q := q) hTWO48_le hX hqQ1.1 (fun i hi => (hcoeff i hi).1)
  have hq0 : toPoly q len (q * Q1) = 0 := by
    rw [toPoly_scalar_mul (le_refl q) hqQ1_b hQ1_lanes, ZMod.natCast_self, Polynomial.C_0, zero_mul]
  set R1 := Nat.sub X (Nat.mul q Q1)
  have hR1_lanes : LanesLt (2 * q) len R1 := by
    refine ⟨by simpa [R1, nat_sub_eq, nat_mul_eq] using hsub.1.1, fun i hi => ?_⟩
    simpa [R1, nat_sub_eq, nat_mul_eq, hsub.2 i hi] using (hcoeff i hi).2
  have hR1_poly : toPoly q len R1 = toPoly q len X := by
    simpa [R1, nat_sub_eq, nat_mul_eq, hq0] using hpoly_sub
  have h2 := reduceExact_sound hq hq2 hR1_lanes
  unfold reduceVec
  exact ⟨h2.1, h2.2.trans hR1_poly⟩

/-! ### Part 6: Modular polynomial arithmetic, BSGS Frobenius composition, and Rabin soundness -/

private structure Ctx where
  q : Nat
  n : Nat
  m : Nat
  Bn : Nat
  Bm : Nat
  Mq : Nat
  Mq1 : Nat
  hiN : Nat
  hi2N : Nat
  qVec2N : Nat
  F : Nat
  mu : Nat

private def CtxValid (ctx : Ctx) : Prop :=
  ctx.q.Prime ∧ ctx.q < 16384 ∧ 2 ≤ ctx.n ∧ ctx.n ≤ 400 ∧
  1 ≤ ctx.m ∧ ctx.m ≤ 20 ∧ ctx.n ≤ ctx.m * ctx.m ∧
  ctx.Bn = B96 ^ ctx.n ∧ ctx.Bm = B96 ^ ctx.m ∧
  ctx.Mq = Nat.div TWO48 ctx.q ∧ ctx.Mq1 = Nat.add ctx.Mq 1 ∧
  ctx.hiN = Nat.mul HI48 (mkOnes ctx.n) ∧
  ctx.hi2N = Nat.mul HI48 (mkOnes (2 * ctx.n)) ∧
  ctx.qVec2N = Nat.mul ctx.q (mkOnes (2 * ctx.n)) ∧
  LanesLt ctx.q (ctx.n + 1) ctx.F ∧
  LanesLt ctx.q (ctx.n + 1) ctx.mu

private lemma ctx_bounds {ctx : Ctx} (h : CtxValid ctx) :
    0 < ctx.q ∧ 2 * ctx.q * ctx.q < TWO48 ∧
    ctx.n * ctx.q * ctx.q < TWO48 ∧ ctx.m * ctx.q * ctx.q < TWO48 ∧
    TWO48 ≤ B96 := by
  rcases h with ⟨hq, hq14, hn2, hn400, hm1, hm20, _⟩
  have hq0 : 0 < ctx.q := hq.pos
  have hqq : ctx.q * ctx.q < 16384 * 16384 := Nat.mul_lt_mul'' hq14 hq14
  have h2qq : 2 * ctx.q * ctx.q < 2 * (16384 * 16384) := by
    rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hqq (by decide)
  have hnqq : ctx.n * ctx.q * ctx.q ≤ 400 * (16384 * 16384) := by
    rw [mul_assoc]; exact Nat.mul_le_mul hn400 (le_of_lt hqq)
  have hmqq : ctx.m * ctx.q * ctx.q ≤ 20 * (16384 * 16384) := by
    rw [mul_assoc]; exact Nat.mul_le_mul hm20 (le_of_lt hqq)
  have hT : 400 * (16384 * 16384) < TWO48 := by rw [TWO48_eq]; norm_num
  have hB : TWO48 ≤ B96 := by rw [TWO48_eq, B96_eq]; norm_num
  exact ⟨hq0, by omega, by omega, by omega, hB⟩

private def mulModF (ctx : Ctx) (A C : Nat) : Option Nat :=
  let prod := reduceVec ctx.q ctx.Mq ctx.Mq1 ctx.hi2N (Nat.mul A C)
  let hi := Nat.div prod ctx.Bn
  let Q := reduceVec ctx.q ctx.Mq ctx.Mq1 ctx.hiN (Nat.div (Nat.mul hi ctx.mu) ctx.Bn)
  let QF := reduceVec ctx.q ctx.Mq ctx.Mq1 ctx.hi2N (Nat.mul Q ctx.F)
  let diff := Nat.sub (Nat.add prod ctx.qVec2N) QF
  let R := reduceExact ctx.q ctx.Mq1 ctx.hi2N diff
  if Nat.beq (Nat.div R ctx.Bn) 0 then some R else none

private lemma lanesLt_div_pow {b k len A : Nat} (hA : LanesLt b (k + len) A) :
    LanesLt b len (A / B96 ^ k) := by
  constructor
  · rw [Nat.div_lt_iff_lt_mul (pow_pos B96_pos k), ← pow_add, add_comm len k]
    exact hA.1
  · intro i hi
    rw [coeff96_div_pow]
    exact hA.2 (k + i) (by omega)

private lemma mulModF_sound {ctx : Ctx} (hc : CtxValid ctx) {A C R : Nat}
    (hA : LanesLt ctx.q ctx.n A) (hC : LanesLt ctx.q ctx.n C)
    (hmul : mulModF ctx A C = some R) :
    LanesLt ctx.q ctx.n R ∧
    toPoly ctx.q (ctx.n + 1) ctx.F ∣
      toPoly ctx.q ctx.n A * toPoly ctx.q ctx.n C - toPoly ctx.q ctx.n R := by
  obtain ⟨hq0, hq2, hnq2, _, hTB⟩ := ctx_bounds hc
  rcases hc with ⟨_, _, hn2, _, _, _, _, hBn, _, hMq, hMq1, hhiN, hhi2N, hqVec2N, hF, hmu⟩
  have hhi2N' : ctx.hi2N = Nat.mul HI48 (mkOnes (2 * ctx.n)) := hhi2N
  have hMq1' : ctx.Mq1 = Nat.add (Nat.div TWO48 ctx.q) 1 := by rw [hMq1, hMq]
  unfold mulModF at hmul
  dsimp only at hmul
  -- Step 1: prod = reduceVec (A * C)
  generalize hprod_def : reduceVec ctx.q ctx.Mq ctx.Mq1 ctx.hi2N (Nat.mul A C) = prod at hmul
  have hAC_mul := LanesLt_mul (by omega) (by omega) (by omega) hA hC
  have hAC_len : ctx.n + ctx.n - 1 ≤ 2 * ctx.n := by omega
  have hAC_lanes : LanesLt TWO48 (2 * ctx.n) (Nat.mul A C) := by
    rw [nat_mul_eq]
    exact LanesLt_len_mono hAC_len TWO48_pos (LanesLt_mono (by omega) hAC_mul.1)
  have hprod_red := reduceVec_sound hq0 hq2 hAC_lanes
  have hprod_eq : prod = reduceVec ctx.q (Nat.div TWO48 ctx.q) (Nat.add (Nat.div TWO48 ctx.q) 1)
      (Nat.mul HI48 (mkOnes (2 * ctx.n))) (Nat.mul A C) := by
    rw [← hprod_def, hMq, hMq1', hhi2N']
  have hprod_lanes : LanesLt ctx.q (2 * ctx.n) prod := by
    rw [hprod_eq]; exact hprod_red.1
  have hprod_poly : toPoly ctx.q (2 * ctx.n) prod = toPoly ctx.q ctx.n A * toPoly ctx.q ctx.n C := by
    rw [hprod_eq, hprod_red.2, nat_mul_eq, toPoly_of_le hAC_mul.1.1 hAC_len,
        toPoly_mul (by omega) (by omega) (by omega) hA hC]
  -- Step 2: hi = prod / Bn, Q = reduceVec ((hi * mu) / Bn)
  generalize hhi_def : Nat.div prod ctx.Bn = hi at hmul
  have hhi_lanes : LanesLt ctx.q ctx.n hi := by
    rw [← hhi_def, nat_div_eq, hBn]
    exact lanesLt_div_pow (k := ctx.n) (len := ctx.n) (by rw [← two_mul]; exact hprod_lanes)
  have hhimu := LanesLt_mul (by omega) (by omega) (by omega) hhi_lanes hmu
  have hhimu_len : ctx.n + (ctx.n + 1) - 1 = ctx.n + ctx.n := by omega
  have hhimu_lanes : LanesLt TWO48 (ctx.n + ctx.n) (Nat.mul hi ctx.mu) := by
    rw [nat_mul_eq, ← hhimu_len]
    exact LanesLt_mono (by omega) hhimu.1
  have hQ_raw : LanesLt TWO48 ctx.n (Nat.div (Nat.mul hi ctx.mu) ctx.Bn) := by
    rw [nat_div_eq, hBn]; exact lanesLt_div_pow hhimu_lanes
  have hQ_red := reduceVec_sound hq0 hq2 hQ_raw
  generalize hQ_def : reduceVec ctx.q ctx.Mq ctx.Mq1 ctx.hiN (Nat.div (Nat.mul hi ctx.mu) ctx.Bn) = Q at hmul
  have hQ_eq : Q = reduceVec ctx.q (Nat.div TWO48 ctx.q) (Nat.add (Nat.div TWO48 ctx.q) 1)
      (Nat.mul HI48 (mkOnes ctx.n)) (Nat.div (Nat.mul hi ctx.mu) ctx.Bn) := by
    rw [← hQ_def, hMq, hMq1', hhiN]
  have hQ_lanes : LanesLt ctx.q ctx.n Q := by
    rw [hQ_eq]; exact hQ_red.1
  -- Step 3: QF = reduceVec (Q * F)
  have hQF_mul := LanesLt_mul (by omega) (by omega) (by omega) hQ_lanes hF
  have hQF_len : ctx.n + (ctx.n + 1) - 1 = 2 * ctx.n := by omega
  have hQF_raw : LanesLt TWO48 (2 * ctx.n) (Nat.mul Q ctx.F) := by
    rw [nat_mul_eq, ← hQF_len]
    exact LanesLt_mono (by omega) hQF_mul.1
  have hQF_red := reduceVec_sound hq0 hq2 hQF_raw
  generalize hQF_def : reduceVec ctx.q ctx.Mq ctx.Mq1 ctx.hi2N (Nat.mul Q ctx.F) = QF at hmul
  have hQF_eq : QF = reduceVec ctx.q (Nat.div TWO48 ctx.q) (Nat.add (Nat.div TWO48 ctx.q) 1)
      (Nat.mul HI48 (mkOnes (2 * ctx.n))) (Nat.mul Q ctx.F) := by
    rw [← hQF_def, hMq, hMq1', hhi2N']
  have hQF_lanes : LanesLt ctx.q (2 * ctx.n) QF := by
    rw [hQF_eq]; exact hQF_red.1
  have hQF_poly : toPoly ctx.q (2 * ctx.n) QF = toPoly ctx.q ctx.n Q * toPoly ctx.q (ctx.n + 1) ctx.F := by
    rw [hQF_eq, hQF_red.2, nat_mul_eq, ← hQF_len, toPoly_mul (by omega) (by omega) (by omega) hQ_lanes hF]
  -- Step 4: diff = prod + qVec2N - QF
  have hq_lt_B : 2 * ctx.q + 1 ≤ B96 := by
    have h1 : ctx.q ≤ ctx.q * ctx.q := Nat.le_mul_self ctx.q
    have h2 : 2 * ctx.q ≤ 2 * ctx.q * ctx.q := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h1
    omega
  have hqVec_sum : ctx.qVec2N = ∑ i ∈ Finset.range (2 * ctx.n), ctx.q * B96 ^ i := by
    rw [hqVec2N, nat_mul_eq, mkOnes_eq_sum, Finset.mul_sum]
  have hqVec_c := sum_coeff96_lt_and_coeff (fun _ => ctx.q) (2 * ctx.n)
    (fun _ _ => by omega)
  rw [← hqVec_sum] at hqVec_c
  have hqVec_lanes : LanesLt (ctx.q + 1) (2 * ctx.n) ctx.qVec2N :=
    ⟨hqVec_c.1, fun i hi => by rw [hqVec_c.2 i hi]; omega⟩
  have hqVec_poly : toPoly ctx.q (2 * ctx.n) ctx.qVec2N = 0 := by
    ext i; rw [toPoly_coeff, Polynomial.coeff_zero]
    by_cases hi : i < 2 * ctx.n
    · rw [if_pos hi, hqVec_c.2 i hi, ZMod.natCast_self]
    · rw [if_neg hi]
  have hadd := LanesLt_add (by omega : ctx.q + (ctx.q + 1) ≤ B96) hprod_lanes hqVec_lanes
  have hadd_poly := toPoly_add (q := ctx.q) (by omega : ctx.q + (ctx.q + 1) ≤ B96) hprod_lanes hqVec_lanes
  have hle_sub : ∀ i < 2 * ctx.n, coeff96 QF i ≤ coeff96 (prod + ctx.qVec2N) i := by
    intro i hi
    rw [hadd.2 i hi, hqVec_c.2 i hi]
    have := hQF_lanes.2 i hi; omega
  have hsub := LanesLt_sub (by omega : ctx.q + (ctx.q + 1) ≤ B96) hadd.1 hQF_lanes hle_sub
  have hsub_poly := toPoly_sub (q := ctx.q) (by omega : ctx.q + (ctx.q + 1) ≤ B96) hadd.1 hQF_lanes hle_sub
  generalize hdiff_def : Nat.sub (Nat.add prod ctx.qVec2N) QF = diff at hmul
  have hdiff_eq : diff = prod + ctx.qVec2N - QF := by rw [← hdiff_def]; rfl
  have hdiff_lanes : LanesLt (2 * ctx.q) (2 * ctx.n) diff := by
    rw [hdiff_eq]
    refine ⟨hsub.1.1, fun i hi => ?_⟩
    have := hsub.2 i hi
    have := hadd.2 i hi
    have := hprod_lanes.2 i hi
    have := hqVec_c.2 i hi
    have := hQF_lanes.2 i hi
    omega
  have hdiff_poly : toPoly ctx.q (2 * ctx.n) diff =
      toPoly ctx.q ctx.n A * toPoly ctx.q ctx.n C - toPoly ctx.q ctx.n Q * toPoly ctx.q (ctx.n + 1) ctx.F := by
    rw [hdiff_eq, hsub_poly, hadd_poly, hqVec_poly, add_zero, hprod_poly, hQF_poly]
  -- Step 5: R0 = reduceExact diff, and R0 / Bn = 0
  have hR_red := reduceExact_sound hq0 hq2 hdiff_lanes
  generalize hR0_def : reduceExact ctx.q ctx.Mq1 ctx.hi2N diff = R0 at hmul
  have hR0_eq : R0 = reduceExact ctx.q (Nat.add (Nat.div TWO48 ctx.q) 1)
      (Nat.mul HI48 (mkOnes (2 * ctx.n))) diff := by
    rw [← hR0_def, hMq1', hhi2N']
  have hR0_lanes : LanesLt ctx.q (2 * ctx.n) R0 := by
    rw [hR0_eq]; exact hR_red.1
  have hR0_poly : toPoly ctx.q (2 * ctx.n) R0 =
      toPoly ctx.q ctx.n A * toPoly ctx.q ctx.n C - toPoly ctx.q ctx.n Q * toPoly ctx.q (ctx.n + 1) ctx.F := by
    rw [hR0_eq, hR_red.2, hdiff_poly]
  by_cases hdiv0 : R0 / ctx.Bn = 0
  · rw [if_pos ((nat_beq_true _ 0).mpr (by rw [nat_div_eq]; exact hdiv0))] at hmul
    have hR_eq : R0 = R := Option.some.inj hmul
    subst hR_eq
    have hR_lt : R0 < B96 ^ ctx.n := by
      rw [← hBn]
      by_contra hge
      have hpos : 0 < ctx.Bn := by rw [hBn]; exact pow_pos B96_pos ctx.n
      have : 1 ≤ R0 / ctx.Bn := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      omega
    have hR_lanes : LanesLt ctx.q ctx.n R0 := ⟨hR_lt, fun i hi => hR0_lanes.2 i (by omega)⟩
    have hR_poly : toPoly ctx.q ctx.n R0 =
        toPoly ctx.q ctx.n A * toPoly ctx.q ctx.n C - toPoly ctx.q ctx.n Q * toPoly ctx.q (ctx.n + 1) ctx.F := by
      rw [← toPoly_of_le hR_lt (by omega : ctx.n ≤ 2 * ctx.n), hR0_poly]
    refine ⟨hR_lanes, ⟨toPoly ctx.q ctx.n Q, ?_⟩⟩
    rw [hR_poly]
    ring
  · rw [if_neg (fun hb => hdiv0 (by rw [← nat_div_eq]; exact (nat_beq_true _ 0).mp hb))] at hmul
    cases hmul

private def powModFAux (ctx : Ctx) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, acc => some acc
  | Nat.succ fuel, base, exp, acc =>
    if Nat.beq exp 0 then some acc
    else
      let acc1 := if Nat.beq (Nat.mod exp 2) 1 then mulModF ctx acc base else some acc
      match acc1 with
      | none => none
      | some a1 =>
        let exp1 := Nat.div exp 2
        if Nat.beq exp1 0 then some a1
        else
          match mulModF ctx base base with
          | none => none
          | some b1 => powModFAux ctx fuel b1 exp1 a1

private lemma powModFAux_sound {ctx : Ctx} (hc : CtxValid ctx) :
    ∀ fuel base exp acc R,
      exp < 2 ^ fuel →
      LanesLt ctx.q ctx.n base →
      LanesLt ctx.q ctx.n acc →
      powModFAux ctx fuel base exp acc = some R →
      LanesLt ctx.q ctx.n R ∧
      toPoly ctx.q (ctx.n + 1) ctx.F ∣
        toPoly ctx.q ctx.n acc * (toPoly ctx.q ctx.n base) ^ exp - toPoly ctx.q ctx.n R
  | 0, base, exp, acc, R, hexp, _, hacc, h => by
    have he0 : exp = 0 := by simp at hexp; omega
    subst he0
    unfold powModFAux at h
    cases h
    exact ⟨hacc, by simp⟩
  | Nat.succ fuel, base, exp, acc, R, hexp, hbase, hacc, h => by
    unfold powModFAux at h
    by_cases he0 : exp = 0
    · rw [if_pos ((nat_beq_true _ 0).mpr he0)] at h
      cases h
      subst he0
      exact ⟨hacc, by simp⟩
    · rw [if_neg (fun hb => he0 ((nat_beq_true _ 0).mp hb))] at h
      dsimp only at h
      have hstep1 : ∃ a1,
          (if Nat.beq (Nat.mod exp 2) 1 then mulModF ctx acc base else some acc) = some a1 ∧
          LanesLt ctx.q ctx.n a1 ∧
          toPoly ctx.q (ctx.n + 1) ctx.F ∣
            toPoly ctx.q ctx.n acc * (toPoly ctx.q ctx.n base) ^ (exp % 2) - toPoly ctx.q ctx.n a1 := by
        by_cases hodd : exp % 2 = 1
        · rw [if_pos ((nat_beq_true _ 1).mpr (by simpa [nat_mod_eq] using hodd))] at h ⊢
          cases hm : mulModF ctx acc base with
          | none => rw [hm] at h; cases h
          | some a1 =>
            have hs := mulModF_sound hc hacc hbase hm
            exact ⟨a1, rfl, hs.1, by simpa [hodd] using hs.2⟩
        · have hmod0 : exp % 2 = 0 := by omega
          rw [if_neg (fun hb => hodd (by simpa [nat_mod_eq] using (nat_beq_true _ 1).mp hb))]
          exact ⟨acc, rfl, hacc, by simp [hmod0]⟩
      obtain ⟨a1, ha1_eq, ha1_l, ha1_dvd⟩ := hstep1
      rw [ha1_eq] at h
      dsimp only at h
      by_cases hd0 : exp / 2 = 0
      · rw [if_pos ((nat_beq_true _ 0).mpr (by simpa [nat_div_eq] using hd0))] at h
        cases h
        have hexp_eq : exp = exp % 2 := by omega
        rw [hexp_eq]
        exact ⟨ha1_l, ha1_dvd⟩
      · rw [if_neg (fun hb => hd0 (by simpa [nat_div_eq] using (nat_beq_true _ 0).mp hb))] at h
        cases hb : mulModF ctx base base with
        | none => rw [hb] at h; cases h
        | some b1 =>
          rw [hb] at h
          have hbs := mulModF_sound hc hbase hbase hb
          have hdiv_lt : exp / 2 < 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
            omega
          have hrec := powModFAux_sound hc fuel b1 (exp / 2) a1 R hdiv_lt hbs.1 ha1_l
            (by simpa [nat_div_eq] using h)
          refine ⟨hrec.1, ?_⟩
          set f := toPoly ctx.q (ctx.n + 1) ctx.F
          set B := toPoly ctx.q ctx.n base
          set A := toPoly ctx.q ctx.n acc
          have hsq : f ∣ B ^ 2 - toPoly ctx.q ctx.n b1 := by
            simpa [sq] using hbs.2
          have hpow : f ∣ (B ^ 2) ^ (exp / 2) - (toPoly ctx.q ctx.n b1) ^ (exp / 2) :=
            dvd_trans hsq (sub_dvd_pow_sub_pow (B ^ 2) (toPoly ctx.q ctx.n b1) (exp / 2))
          have h1 : f ∣ (A * B ^ (exp % 2) - toPoly ctx.q ctx.n a1) * (B ^ 2) ^ (exp / 2) :=
            dvd_mul_of_dvd_left ha1_dvd _
          have h2 : f ∣ toPoly ctx.q ctx.n a1 * ((B ^ 2) ^ (exp / 2) - (toPoly ctx.q ctx.n b1) ^ (exp / 2)) :=
            dvd_mul_of_dvd_right hpow _
          have hsum := dvd_add (dvd_add h1 h2) hrec.2
          have hexp_split : B ^ exp = B ^ (exp % 2) * (B ^ 2) ^ (exp / 2) := by
            rw [← pow_mul, ← pow_add]
            congr 1; omega
          have halg : (A * B ^ (exp % 2) - toPoly ctx.q ctx.n a1) * (B ^ 2) ^ (exp / 2) +
              toPoly ctx.q ctx.n a1 * ((B ^ 2) ^ (exp / 2) - (toPoly ctx.q ctx.n b1) ^ (exp / 2)) +
              (toPoly ctx.q ctx.n a1 * (toPoly ctx.q ctx.n b1) ^ (exp / 2) - toPoly ctx.q ctx.n R) =
              A * B ^ exp - toPoly ctx.q ctx.n R := by
            rw [hexp_split]; ring
          rwa [halg] at hsum

private def babySteps (ctx : Ctx) (H : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, acc => some acc.reverse
  | Nat.succ k, cur, acc =>
    match mulModF ctx cur H with
    | none => none
    | some nxt => babySteps ctx H k nxt (nxt :: acc)

private lemma babySteps_sound {ctx : Ctx} (hc : CtxValid ctx) {H : Nat}
    (hH : LanesLt ctx.q ctx.n H) :
    ∀ k cur acc res,
      LanesLt ctx.q ctx.n cur →
      (toPoly ctx.q (ctx.n + 1) ctx.F ∣ toPoly ctx.q ctx.n cur - (toPoly ctx.q ctx.n H) ^ (acc.length - 1)) →
      acc.length > 0 →
      (∀ (j : Nat) (hj : j < acc.length),
        LanesLt ctx.q ctx.n (acc.reverse[j]'(by simpa using hj)) ∧
        toPoly ctx.q (ctx.n + 1) ctx.F ∣
          toPoly ctx.q ctx.n (acc.reverse[j]'(by simpa using hj)) - (toPoly ctx.q ctx.n H) ^ j) →
      babySteps ctx H k cur acc = some res →
      res.length = acc.length + k ∧
      ∀ (j : Nat) (hj : j < res.length),
        LanesLt ctx.q ctx.n (res[j]'hj) ∧
        toPoly ctx.q (ctx.n + 1) ctx.F ∣ toPoly ctx.q ctx.n (res[j]'hj) - (toPoly ctx.q ctx.n H) ^ j
  | 0, cur, acc, res, _, _, _, hacc, h => by
    unfold babySteps at h
    cases h
    exact ⟨by simp, fun j hj => hacc j (by simpa using hj)⟩
  | Nat.succ k, cur, acc, res, hcur_l, hcur_d, hacc_pos, hacc, h => by
    unfold babySteps at h
    cases hm : mulModF ctx cur H with
    | none => rw [hm] at h; cases h
    | some nxt =>
      rw [hm] at h
      have hms := mulModF_sound hc hcur_l hH hm
      have hlen_eq : (acc.length - 1) + 1 = acc.length := by omega
      have hnxt_d : toPoly ctx.q (ctx.n + 1) ctx.F ∣
          toPoly ctx.q ctx.n nxt - (toPoly ctx.q ctx.n H) ^ acc.length := by
        have h1 : toPoly ctx.q (ctx.n + 1) ctx.F ∣
            (toPoly ctx.q ctx.n cur - (toPoly ctx.q ctx.n H) ^ (acc.length - 1)) * toPoly ctx.q ctx.n H :=
          dvd_mul_of_dvd_left hcur_d _
        have h2 := dvd_sub h1 hms.2
        have halg : (toPoly ctx.q ctx.n cur - (toPoly ctx.q ctx.n H) ^ (acc.length - 1)) * toPoly ctx.q ctx.n H -
            (toPoly ctx.q ctx.n cur * toPoly ctx.q ctx.n H - toPoly ctx.q ctx.n nxt) =
            toPoly ctx.q ctx.n nxt - (toPoly ctx.q ctx.n H) ^ acc.length := by
          conv_rhs => rw [← hlen_eq, pow_succ]
          ring
        rwa [halg] at h2
      have hacc' : ∀ (j : Nat) (hj : j < (nxt :: acc).length),
          LanesLt ctx.q ctx.n ((nxt :: acc).reverse[j]'(by simpa using hj)) ∧
          toPoly ctx.q (ctx.n + 1) ctx.F ∣
            toPoly ctx.q ctx.n ((nxt :: acc).reverse[j]'(by simpa using hj)) - (toPoly ctx.q ctx.n H) ^ j := by
        intro j hj
        simp only [List.length_cons] at hj
        have hrev : (nxt :: acc).reverse = acc.reverse ++ [nxt] := List.reverse_cons
        by_cases hlt : j < acc.length
        · have hget : ((nxt :: acc).reverse[j]'(by simpa using hj)) =
              acc.reverse[j]'(by simpa using hlt) := by
            simp only [hrev]
            rw [List.getElem_append_left (by simpa using hlt)]
          rw [hget]
          exact hacc j hlt
        · have hj_eq : j = acc.length := by omega
          subst hj_eq
          have hget : ((nxt :: acc).reverse[acc.length]'(by simp)) = nxt := by
            simp only [hrev]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [hget]
          exact ⟨hms.1, hnxt_d⟩
      have ih := babySteps_sound hc hH k nxt (nxt :: acc) res hms.1
        (by simpa using hnxt_d) (by simp) hacc' h
      exact ⟨by simp [ih.1]; omega, ih.2⟩

private def evalBlockAux : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | g, h :: hs, acc =>
    let c := Nat.mod g B96
    let acc1 := if Nat.beq c 0 then acc else Nat.add acc (Nat.mul c h)
    evalBlockAux (Nat.div g B96) hs acc1

private lemma evalBlockAux_sound {q n : Nat} (hq : 0 < q) (hB : 20 * q * q + 1 ≤ B96)
    (f : Polynomial (ZMod q)) :
    ∀ (bs : List Nat) (P : Nat → Polynomial (ZMod q)) (k g acc : Nat),
      k + bs.length ≤ 20 →
      LanesLt q bs.length g →
      LanesLt (k * q * q + 1) n acc →
      (∀ (j : Nat) (hj : j < bs.length), LanesLt q n (bs[j]'hj) ∧ f ∣ toPoly q n (bs[j]'hj) - P j) →
      LanesLt ((k + bs.length) * q * q + 1) n (evalBlockAux g bs acc) ∧
      f ∣ toPoly q n (evalBlockAux g bs acc) -
        (toPoly q n acc + ∑ j ∈ Finset.range bs.length,
          Polynomial.C ((coeff96 g j : ℕ) : ZMod q) * P j)
  | [], P, k, g, acc, _, _, hacc, _ => by
    unfold evalBlockAux
    exact ⟨by simpa using hacc, by simp⟩
  | h :: hs, P, k, g, acc, hlen, hg, hacc, hbs => by
    unfold evalBlockAux
    dsimp only
    have hc_eq : Nat.mod g B96 = coeff96 g 0 := by simp [coeff96, nat_mod_eq]
    have hc_lt : coeff96 g 0 < q := hg.2 0 (by simp)
    have hh : LanesLt q n h ∧ f ∣ toPoly q n h - P 0 := hbs 0 (by simp)
    have hqqB : q * q ≤ B96 := by
      have : q * q ≤ 20 * q * q := by nlinarith
      omega
    have hsum_b : (k * q * q + 1) + (q * q) ≤ B96 := by
      have : k + 1 ≤ 20 := by simp at hlen; omega
      have : (k + 1) * q * q ≤ 20 * q * q := by nlinarith
      nlinarith
    have hch_lanes : LanesLt (q * q) n (coeff96 g 0 * h) := by
      have h1 := LanesLt_scalar_mul (le_of_lt hc_lt) hqqB hh.1
      refine ⟨h1.1.1, fun i hi => ?_⟩
      rw [h1.2 i hi]
      exact Nat.mul_lt_mul'' hc_lt (hh.1.2 i hi)
    have hch_poly : toPoly q n (coeff96 g 0 * h) =
        Polynomial.C ((coeff96 g 0 : ℕ) : ZMod q) * toPoly q n h :=
      toPoly_scalar_mul (le_of_lt hc_lt) hqqB hh.1
    set acc1 := if Nat.beq (Nat.mod g B96) 0 then acc else Nat.add acc (Nat.mul (Nat.mod g B96) h)
    have hacc1_l : LanesLt ((k + 1) * q * q + 1) n acc1 := by
      unfold acc1
      by_cases hc0 : coeff96 g 0 = 0
      · rw [if_pos ((nat_beq_true _ 0).mpr (by rw [hc_eq]; exact hc0))]
        exact LanesLt_mono (by nlinarith) hacc
      · rw [if_neg (fun hb => hc0 (by rw [← hc_eq]; exact (nat_beq_true _ 0).mp hb))]
        rw [nat_add_eq, nat_mul_eq, hc_eq]
        have ha := LanesLt_add hsum_b hacc hch_lanes
        exact LanesLt_mono (by nlinarith) ha.1
    have hacc1_p : toPoly q n acc1 =
        toPoly q n acc + Polynomial.C ((coeff96 g 0 : ℕ) : ZMod q) * toPoly q n h := by
      unfold acc1
      by_cases hc0 : coeff96 g 0 = 0
      · rw [if_pos ((nat_beq_true _ 0).mpr (by rw [hc_eq]; exact hc0)), hc0, Nat.cast_zero,
            Polynomial.C_0, zero_mul, add_zero]
      · rw [if_neg (fun hb => hc0 (by rw [← hc_eq]; exact (nat_beq_true _ 0).mp hb))]
        rw [nat_add_eq, nat_mul_eq, hc_eq]
        rw [toPoly_add hsum_b hacc hch_lanes, hch_poly]
    have hg_div : LanesLt q hs.length (Nat.div g B96) := by
      rw [nat_div_eq]
      have hg' : LanesLt q (1 + hs.length) g := by
        simpa [List.length_cons, add_comm 1 hs.length] using hg
      simpa [pow_one] using lanesLt_div_pow (k := 1) (len := hs.length) hg'
    have hbs' : ∀ (j : Nat) (hj : j < hs.length),
        LanesLt q n (hs[j]'hj) ∧ f ∣ toPoly q n (hs[j]'hj) - P (j + 1) :=
      fun j hj => hbs (j + 1) (by simp; omega)
    have ih := evalBlockAux_sound hq hB f hs (fun j => P (j + 1)) (k + 1) (Nat.div g B96) acc1
      (by simp at hlen; omega) hg_div hacc1_l hbs'
    refine ⟨by simpa [List.length_cons, add_assoc, add_comm 1 hs.length] using ih.1, ?_⟩
    have hdiv_coeff : ∀ j, coeff96 (Nat.div g B96) j = coeff96 g (j + 1) := fun j => by
      have := coeff96_div_pow g 1 j
      simpa [nat_div_eq, pow_one, add_comm 1 j] using this
    have hsum_eq :
        (∑ j ∈ Finset.range (h :: hs).length, Polynomial.C ((coeff96 g j : ℕ) : ZMod q) * P j) =
        Polynomial.C ((coeff96 g 0 : ℕ) : ZMod q) * P 0 +
        ∑ j ∈ Finset.range hs.length, Polynomial.C ((coeff96 (Nat.div g B96) j : ℕ) : ZMod q) * P (j + 1) := by
      rw [List.length_cons, Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [hdiv_coeff j]
    have h0_dvd : f ∣ Polynomial.C ((coeff96 g 0 : ℕ) : ZMod q) * (toPoly q n h - P 0) :=
      dvd_mul_of_dvd_right hh.2 _
    have hcomb := dvd_add ih.2 h0_dvd
    rw [hacc1_p] at hcomb
    rw [hsum_eq]
    have halg :
        toPoly q n (evalBlockAux (Nat.div g B96) hs acc1) -
          (toPoly q n acc + Polynomial.C ((coeff96 g 0 : ℕ) : ZMod q) * toPoly q n h +
            ∑ j ∈ Finset.range hs.length,
              Polynomial.C ((coeff96 (Nat.div g B96) j : ℕ) : ZMod q) * P (j + 1)) +
        Polynomial.C ((coeff96 g 0 : ℕ) : ZMod q) * (toPoly q n h - P 0) =
        toPoly q n (evalBlockAux (Nat.div g B96) hs acc1) -
          (toPoly q n acc +
            (Polynomial.C ((coeff96 g 0 : ℕ) : ZMod q) * P 0 +
              ∑ j ∈ Finset.range hs.length,
                Polynomial.C ((coeff96 (Nat.div g B96) j : ℕ) : ZMod q) * P (j + 1))) := by
      ring
    rwa [halg] at hcomb

private def sliceBlocks (Bm : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | Nat.succ k, g, acc => sliceBlocks Bm k (Nat.div g Bm) (Nat.mod g Bm :: acc)

private lemma sliceBlocks_spec (Bm : Nat) :
    ∀ k g acc, sliceBlocks Bm k g acc =
      (List.range k).reverse.map (fun j => (g / Bm ^ j) % Bm) ++ acc
  | 0, _, acc => by simp [sliceBlocks]
  | Nat.succ k, g, acc => by
    unfold sliceBlocks
    rw [sliceBlocks_spec Bm k (Nat.div g Bm) (Nat.mod g Bm :: acc)]
    rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
    congr 1
    · rw [List.map_reverse, List.map_reverse, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, nat_div_eq, Nat.div_div_eq_div_mul, ← pow_succ']
    · simp [nat_mod_eq]

private def giantLoopList (ctx : Ctx) (hm : Nat) (bs : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | blkG :: rest, acc =>
    let blkVal := reduceVec ctx.q ctx.Mq ctx.Mq1 ctx.hiN (evalBlockAux blkG bs 0)
    if Nat.beq acc 0 then giantLoopList ctx hm bs rest blkVal
    else
      match mulModF ctx acc hm with
      | none => none
      | some a1 =>
        let a2 := reduceExact ctx.q ctx.Mq1 ctx.hiN (Nat.add a1 blkVal)
        giantLoopList ctx hm bs rest a2

private lemma giantLoopList_sound {ctx : Ctx} (hc : CtxValid ctx) {hm : Nat} {bs : List Nat}
    {H : Polynomial (ZMod ctx.q)}
    (hbs_len : bs.length = ctx.m)
    (hhm_l : LanesLt ctx.q ctx.n hm)
    (hhm_d : toPoly ctx.q (ctx.n + 1) ctx.F ∣ toPoly ctx.q ctx.n hm - H ^ ctx.m)
    (hbs_ok : ∀ (j : Nat) (hj : j < bs.length),
      LanesLt ctx.q ctx.n (bs[j]'hj) ∧ toPoly ctx.q (ctx.n + 1) ctx.F ∣ toPoly ctx.q ctx.n (bs[j]'hj) - H ^ j) :
    ∀ blks acc R,
      (∀ b ∈ blks, LanesLt ctx.q ctx.m b) →
      LanesLt ctx.q ctx.n acc →
      giantLoopList ctx hm bs blks acc = some R →
      LanesLt ctx.q ctx.n R ∧
      toPoly ctx.q (ctx.n + 1) ctx.F ∣
        toPoly ctx.q ctx.n R -
          (toPoly ctx.q ctx.n acc * (H ^ ctx.m) ^ blks.length +
            ∑ t ∈ Finset.range blks.length,
              (∑ j ∈ Finset.range ctx.m,
                Polynomial.C ((coeff96 (blks.getD t 0) j : ℕ) : ZMod ctx.q) * H ^ j) *
                (H ^ ctx.m) ^ (blks.length - 1 - t))
  | [], acc, R, _, hacc, h => by
    unfold giantLoopList at h
    cases h
    exact ⟨hacc, by simp⟩
  | blkG :: rest, acc, R, hblks, hacc, h => by
    obtain ⟨hq0, hq2, _, hmq2, hTB⟩ := ctx_bounds hc
    have hq_lt14 : ctx.q < 16384 := hc.2.1
    have hm_le20 : ctx.m ≤ 20 := hc.2.2.2.2.2.1
    have hMq := hc.2.2.2.2.2.2.2.2.2.1
    have hMq1 := hc.2.2.2.2.2.2.2.2.2.2.1
    have hhiN := hc.2.2.2.2.2.2.2.2.2.2.2.1
    unfold giantLoopList at h
    dsimp only at h
    have hblk_l : LanesLt ctx.q ctx.m blkG := hblks blkG List.mem_cons_self
    have hzero_l : LanesLt (0 * ctx.q * ctx.q + 1) ctx.n 0 :=
      ⟨pow_pos B96_pos ctx.n, fun _ _ => by simp [coeff96_zero]⟩
    have hB20 : 20 * ctx.q * ctx.q + 1 ≤ B96 := by
      have hqq : ctx.q * ctx.q < 16384 * 16384 := Nat.mul_lt_mul'' hq_lt14 hq_lt14
      have h20 : 20 * ctx.q * ctx.q < 20 * (16384 * 16384) := by
        rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hqq (by decide)
      have h20T : 20 * (16384 * 16384) < TWO48 := by rw [TWO48_eq]; norm_num
      omega
    have heval := evalBlockAux_sound hq0 hB20 (toPoly ctx.q (ctx.n + 1) ctx.F)
      bs (fun j => H ^ j) 0 blkG 0 (by omega) (by simpa [hbs_len] using hblk_l) hzero_l hbs_ok
    have heval_lt : LanesLt TWO48 ctx.n (evalBlockAux blkG bs 0) :=
      LanesLt_mono (by simp only [zero_add, hbs_len]; omega) heval.1
    have hred := reduceVec_sound hq0 hq2 heval_lt
    set blkVal := reduceVec ctx.q ctx.Mq ctx.Mq1 ctx.hiN (evalBlockAux blkG bs 0)
    have hbv_l : LanesLt ctx.q ctx.n blkVal := by
      simpa [blkVal, hMq, hMq1, hhiN] using hred.1
    have hbv_d : toPoly ctx.q (ctx.n + 1) ctx.F ∣
        toPoly ctx.q ctx.n blkVal -
          ∑ j ∈ Finset.range ctx.m, Polynomial.C ((coeff96 blkG j : ℕ) : ZMod ctx.q) * H ^ j := by
      have hp : toPoly ctx.q ctx.n blkVal = toPoly ctx.q ctx.n (evalBlockAux blkG bs 0) := by
        simpa [blkVal, hMq, hMq1, hhiN] using hred.2
      rw [hp]
      simpa [toPoly_zero, zero_add, hbs_len] using heval.2
    have hstep : ∃ a2,
        giantLoopList ctx hm bs rest a2 = some R ∧
        LanesLt ctx.q ctx.n a2 ∧
        toPoly ctx.q (ctx.n + 1) ctx.F ∣
          toPoly ctx.q ctx.n a2 -
            (toPoly ctx.q ctx.n acc * H ^ ctx.m +
              ∑ j ∈ Finset.range ctx.m, Polynomial.C ((coeff96 blkG j : ℕ) : ZMod ctx.q) * H ^ j) := by
      by_cases hacc0 : acc = 0
      · rw [if_pos ((nat_beq_true _ 0).mpr hacc0)] at h
        refine ⟨blkVal, h, hbv_l, ?_⟩
        subst hacc0
        simpa [toPoly_zero, zero_mul, zero_add] using hbv_d
      · rw [if_neg (fun hb => hacc0 ((nat_beq_true _ 0).mp hb))] at h
        cases hm_res : mulModF ctx acc hm with
        | none => rw [hm_res] at h; cases h
        | some a1 =>
          rw [hm_res] at h
          have hms := mulModF_sound hc hacc hhm_l hm_res
          have h2qB : ctx.q + ctx.q ≤ B96 := by
            have : ctx.q ≤ ctx.q * ctx.q := Nat.le_mul_self ctx.q
            have : 2 * ctx.q ≤ 2 * ctx.q * ctx.q := by nlinarith
            omega
          have hsum_l := LanesLt_add h2qB hms.1 hbv_l
          have hsum_p := toPoly_add (q := ctx.q) h2qB hms.1 hbv_l
          have hred2 := reduceExact_sound hq0 hq2
            (by simpa [two_mul, nat_add_eq] using hsum_l.1)
          set a2 := reduceExact ctx.q ctx.Mq1 ctx.hiN (Nat.add a1 blkVal)
          have ha2_l : LanesLt ctx.q ctx.n a2 := by
            simpa [a2, hMq, hMq1, hhiN] using hred2.1
          have ha2_p : toPoly ctx.q ctx.n a2 = toPoly ctx.q ctx.n a1 + toPoly ctx.q ctx.n blkVal := by
            have h1 : toPoly ctx.q ctx.n a2 = toPoly ctx.q ctx.n (Nat.add a1 blkVal) := by
              simpa [a2, hMq, hMq1, hhiN] using hred2.2
            rw [h1, nat_add_eq, hsum_p]
          refine ⟨a2, h, ha2_l, ?_⟩
          have h1 : toPoly ctx.q (ctx.n + 1) ctx.F ∣
              toPoly ctx.q ctx.n acc * (toPoly ctx.q ctx.n hm - H ^ ctx.m) :=
            dvd_mul_of_dvd_right hhm_d _
          have hcomb := dvd_add (dvd_sub h1 hms.2) hbv_d
          rw [ha2_p]
          have halg :
              toPoly ctx.q ctx.n acc * (toPoly ctx.q ctx.n hm - H ^ ctx.m) -
                (toPoly ctx.q ctx.n acc * toPoly ctx.q ctx.n hm - toPoly ctx.q ctx.n a1) +
                (toPoly ctx.q ctx.n blkVal -
                  ∑ j ∈ Finset.range ctx.m, Polynomial.C ((coeff96 blkG j : ℕ) : ZMod ctx.q) * H ^ j) =
              toPoly ctx.q ctx.n a1 + toPoly ctx.q ctx.n blkVal -
                (toPoly ctx.q ctx.n acc * H ^ ctx.m +
                  ∑ j ∈ Finset.range ctx.m, Polynomial.C ((coeff96 blkG j : ℕ) : ZMod ctx.q) * H ^ j) := by
            ring
          rwa [halg] at hcomb
    obtain ⟨a2, ha2_rec, ha2_l, ha2_d⟩ := hstep
    have ih := giantLoopList_sound hc hbs_len hhm_l hhm_d hbs_ok rest a2 R
      (fun b hb => hblks b (List.mem_cons_of_mem _ hb)) ha2_l ha2_rec
    refine ⟨ih.1, ?_⟩
    have h1 := dvd_mul_of_dvd_left ha2_d ((H ^ ctx.m) ^ rest.length)
    have hcomb := dvd_add ih.2 h1
    have hsum_split :
        (∑ t ∈ Finset.range (blkG :: rest).length,
          (∑ j ∈ Finset.range ctx.m,
            Polynomial.C ((coeff96 ((blkG :: rest).getD t 0) j : ℕ) : ZMod ctx.q) * H ^ j) *
            (H ^ ctx.m) ^ ((blkG :: rest).length - 1 - t)) =
        (∑ j ∈ Finset.range ctx.m, Polynomial.C ((coeff96 blkG j : ℕ) : ZMod ctx.q) * H ^ j) *
          (H ^ ctx.m) ^ rest.length +
        ∑ t ∈ Finset.range rest.length,
          (∑ j ∈ Finset.range ctx.m,
            Polynomial.C ((coeff96 (rest.getD t 0) j : ℕ) : ZMod ctx.q) * H ^ j) *
            (H ^ ctx.m) ^ (rest.length - 1 - t) := by
      rw [List.length_cons, Finset.sum_range_succ', add_comm]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getD_cons_zero, List.getD_cons_succ]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Nat.sub_sub, add_comm 1 t]
    rw [hsum_split, List.length_cons, pow_succ']
    have halg :
        toPoly ctx.q ctx.n R -
          (toPoly ctx.q ctx.n a2 * (H ^ ctx.m) ^ rest.length +
            ∑ t ∈ Finset.range rest.length,
              (∑ j ∈ Finset.range ctx.m,
                Polynomial.C ((coeff96 (rest.getD t 0) j : ℕ) : ZMod ctx.q) * H ^ j) *
                (H ^ ctx.m) ^ (rest.length - 1 - t)) +
        (toPoly ctx.q ctx.n a2 -
          (toPoly ctx.q ctx.n acc * H ^ ctx.m +
            ∑ j ∈ Finset.range ctx.m, Polynomial.C ((coeff96 blkG j : ℕ) : ZMod ctx.q) * H ^ j)) *
          (H ^ ctx.m) ^ rest.length =
        toPoly ctx.q ctx.n R -
          (toPoly ctx.q ctx.n acc * (H ^ ctx.m * (H ^ ctx.m) ^ rest.length) +
            ((∑ j ∈ Finset.range ctx.m, Polynomial.C ((coeff96 blkG j : ℕ) : ZMod ctx.q) * H ^ j) *
              (H ^ ctx.m) ^ rest.length +
              ∑ t ∈ Finset.range rest.length,
                (∑ j ∈ Finset.range ctx.m,
                  Polynomial.C ((coeff96 (rest.getD t 0) j : ℕ) : ZMod ctx.q) * H ^ j) *
                  (H ^ ctx.m) ^ (rest.length - 1 - t))) := by
      ring
    rwa [halg] at hcomb

private def compModF (ctx : Ctx) (G H : Nat) : Option Nat :=
  match babySteps ctx H ctx.m 1 [1] with
  | none => none
  | some bsAll =>
    match bsAll.reverse with
    | [] => none
    | hm :: bsRev =>
      let bs := bsRev.reverse
      let numBlocks := Nat.div (Nat.sub (Nat.add ctx.n ctx.m) 1) ctx.m
      let blks := sliceBlocks ctx.Bm numBlocks G []
      giantLoopList ctx hm bs blks 0

private lemma lanesLt_one {q n : Nat} (hq : 1 < q) (hn : 0 < n) :
    LanesLt q n 1 ∧ toPoly q n 1 = 1 := by
  have h1 : 1 < B96 := by rw [B96_eq]; norm_num
  have hlt : 1 < B96 ^ n := lt_of_lt_of_le h1 (le_self_pow₀ (le_of_lt h1) (by omega))
  have hc0 : coeff96 1 0 = 1 := by simp [coeff96, Nat.mod_eq_of_lt h1]
  have hcs : ∀ i, 0 < i → coeff96 1 i = 0 := fun i hi => by
    unfold coeff96
    have : 1 < B96 ^ i := lt_of_lt_of_le h1 (le_self_pow₀ (le_of_lt h1) (by omega))
    rw [Nat.div_eq_of_lt this, Nat.zero_mod]
  constructor
  · refine ⟨hlt, fun i _ => ?_⟩
    cases i with
    | zero => rw [hc0]; exact hq
    | succ i => rw [hcs (i + 1) (by omega)]; omega
  · ext i
    rw [toPoly_coeff, Polynomial.coeff_one]
    cases i with
    | zero => simp [hn, hc0]
    | succ i =>
      by_cases hi : i + 1 < n
      · simp [hi, hcs (i + 1) (by omega)]
      · simp [hi]

private lemma lanesLt_X {q n : Nat} (hq : 1 < q) (hn : 2 ≤ n) :
    LanesLt q n B96 ∧ toPoly q n B96 = Polynomial.X := by
  have h1 : 1 < B96 := by rw [B96_eq]; norm_num
  have hlt : B96 < B96 ^ n := by
    calc B96 = B96 ^ 1 := (pow_one B96).symm
      _ < B96 ^ n := Nat.pow_lt_pow_right h1 (by omega)
  have hc0 : coeff96 B96 0 = 0 := by simp [coeff96]
  have hc1 : coeff96 B96 1 = 1 := by
    unfold coeff96
    rw [pow_one, Nat.div_self B96_pos, Nat.mod_eq_of_lt h1]
  have hc2 : ∀ i, 2 ≤ i → coeff96 B96 i = 0 := fun i hi => by
    unfold coeff96
    have : B96 < B96 ^ i := by
      calc B96 = B96 ^ 1 := (pow_one B96).symm
        _ < B96 ^ i := Nat.pow_lt_pow_right h1 (by omega)
    rw [Nat.div_eq_of_lt this, Nat.zero_mod]
  constructor
  · refine ⟨hlt, fun i _ => ?_⟩
    match i with
    | 0 => rw [hc0]; omega
    | 1 => rw [hc1]; exact hq
    | i + 2 => rw [hc2 (i + 2) (by omega)]; omega
  · ext i
    rw [toPoly_coeff, Polynomial.coeff_X]
    match i with
    | 0 => simp [show 0 < n by omega, hc0]
    | 1 => simp [show 1 < n by omega, hc1]
    | i + 2 =>
      by_cases hi : i + 2 < n
      · simp [hi, hc2 (i + 2) (by omega)]
      · simp [hi]

private lemma compModF_sound {ctx : Ctx} (hc : CtxValid ctx) {G H R : Nat}
    (hG : LanesLt ctx.q ctx.n G) (hH : LanesLt ctx.q ctx.n H)
    (hcomp : compModF ctx G H = some R) :
    LanesLt ctx.q ctx.n R ∧
    toPoly ctx.q (ctx.n + 1) ctx.F ∣
      (toPoly ctx.q ctx.n G).comp (toPoly ctx.q ctx.n H) - toPoly ctx.q ctx.n R := by
  have hq1 : 1 < ctx.q := hc.1.one_lt
  have hn2 : 2 ≤ ctx.n := hc.2.2.1
  have hm1 : 1 ≤ ctx.m := hc.2.2.2.2.1
  have hBm : ctx.Bm = B96 ^ ctx.m := hc.2.2.2.2.2.2.2.2.1
  have hone := lanesLt_one (n := ctx.n) hq1 (by omega)
  unfold compModF at hcomp
  cases hbs_res : babySteps ctx H ctx.m 1 [1] with
  | none => rw [hbs_res] at hcomp; cases hcomp
  | some bsAll =>
    rw [hbs_res] at hcomp
    dsimp only at hcomp
    have hbs_init : ∀ (j : Nat) (hj : j < ([1] : List Nat).length),
        LanesLt ctx.q ctx.n (([1] : List Nat).reverse[j]'(by simpa using hj)) ∧
        toPoly ctx.q (ctx.n + 1) ctx.F ∣
          toPoly ctx.q ctx.n (([1] : List Nat).reverse[j]'(by simpa using hj)) -
            (toPoly ctx.q ctx.n H) ^ j := by
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      exact ⟨hone.1, by simp [hone.2]⟩
    have hbs_s := babySteps_sound hc hH ctx.m 1 [1] bsAll hone.1
      (by simp [hone.2]) (by simp) hbs_init hbs_res
    cases hrev : bsAll.reverse with
    | nil => rw [hrev] at hcomp; cases hcomp
    | cons hm bsRev =>
      rw [hrev] at hcomp
      dsimp only at hcomp
      set bs := bsRev.reverse
      have hbsAll_eq : bsAll = bs ++ [hm] := by
        have := congrArg List.reverse hrev
        simpa [bs] using this
      have hbs_len : bs.length = ctx.m := by
        have := hbs_s.1
        rw [hbsAll_eq, List.length_append, List.length_singleton] at this
        simp at this
        omega
      have hhm_spec : LanesLt ctx.q ctx.n hm ∧
          toPoly ctx.q (ctx.n + 1) ctx.F ∣
            toPoly ctx.q ctx.n hm - (toPoly ctx.q ctx.n H) ^ ctx.m := by
        have hlt : ctx.m < bsAll.length := by rw [hbs_s.1]; simp
        have hs := hbs_s.2 ctx.m hlt
        have hget : bsAll[ctx.m]'hlt = hm := by
          simp [hbsAll_eq, hbs_len]
        rwa [hget] at hs
      have hbs_ok : ∀ (j : Nat) (hj : j < bs.length),
          LanesLt ctx.q ctx.n (bs[j]'hj) ∧
          toPoly ctx.q (ctx.n + 1) ctx.F ∣
            toPoly ctx.q ctx.n (bs[j]'hj) - (toPoly ctx.q ctx.n H) ^ j := by
        intro j hj
        have hlt : j < bsAll.length := by rw [hbsAll_eq, List.length_append]; omega
        have hs := hbs_s.2 j hlt
        have hget : bsAll[j]'hlt = bs[j]'hj := by
          simp [hbsAll_eq, List.getElem_append_left hj]
        rwa [hget] at hs
      set L := Nat.div (Nat.sub (Nat.add ctx.n ctx.m) 1) ctx.m
      have hL_ge : ctx.n ≤ L * ctx.m := by
        have h1 : L = (ctx.n + ctx.m - 1) / ctx.m := rfl
        have hdm := Nat.div_add_mod (ctx.n + ctx.m - 1) ctx.m
        have hmod : (ctx.n + ctx.m - 1) % ctx.m < ctx.m := Nat.mod_lt _ (by omega)
        rw [h1, mul_comm]; omega
      set blks := sliceBlocks ctx.Bm L G []
      have hblks_spec : blks = (List.range L).reverse.map (fun j => (G / ctx.Bm ^ j) % ctx.Bm) := by
        simpa [blks] using sliceBlocks_spec ctx.Bm L G []
      have hblks_len : blks.length = L := by simp [hblks_spec]
      have hblk_coeff : ∀ (u j : Nat), j < ctx.m →
          coeff96 ((G / ctx.Bm ^ u) % ctx.Bm) j = coeff96 G (u * ctx.m + j) := by
        intro u j hj
        unfold coeff96
        rw [hBm, ← pow_mul, mul_comm ctx.m u]
        have hmod_div : ∀ x, ((x % B96 ^ ctx.m) / B96 ^ j) % B96 = (x / B96 ^ j) % B96 := by
          intro x
          have hpow : B96 ^ ctx.m = B96 ^ j * (B96 * B96 ^ (ctx.m - 1 - j)) := by
            rw [← pow_succ', ← pow_add, show j + (ctx.m - 1 - j + 1) = ctx.m by omega]
          have h1 : (x % (B96 ^ j * (B96 * B96 ^ (ctx.m - 1 - j)))) / B96 ^ j =
              (x / B96 ^ j) % (B96 * B96 ^ (ctx.m - 1 - j)) := by
            rw [Nat.mod_mul_right_div_self]
          rw [hpow, h1, Nat.mod_mul_right_mod]
        rw [hmod_div, Nat.div_div_eq_div_mul, ← pow_add]
      have hblks_l : ∀ b ∈ blks, LanesLt ctx.q ctx.m b := by
        intro b hb
        rw [hblks_spec, List.mem_map] at hb
        obtain ⟨u, _, rfl⟩ := hb
        refine ⟨by rw [← hBm]; exact Nat.mod_lt _ (by rw [hBm]; exact pow_pos B96_pos ctx.m), fun j hj => ?_⟩
        rw [hblk_coeff u j hj]
        by_cases hlt : u * ctx.m + j < ctx.n
        · exact hG.2 _ hlt
        · rw [coeff96_eq_zero_of_lt hG.1 (by omega)]; exact hc.1.pos
      have hzero_l : LanesLt ctx.q ctx.n 0 :=
        ⟨pow_pos B96_pos ctx.n, fun _ _ => by simp [coeff96_zero, hc.1.pos]⟩
      have hgl := giantLoopList_sound hc hbs_len hhm_spec.1 hhm_spec.2 hbs_ok blks 0 R hblks_l hzero_l hcomp
      refine ⟨hgl.1, ?_⟩
      -- Show the giantLoopList sum equals (toPoly G).comp (toPoly H)
      have hcomp_eq :
          (∑ t ∈ Finset.range blks.length,
            (∑ j ∈ Finset.range ctx.m,
              Polynomial.C ((coeff96 (blks.getD t 0) j : ℕ) : ZMod ctx.q) * (toPoly ctx.q ctx.n H) ^ j) *
              ((toPoly ctx.q ctx.n H) ^ ctx.m) ^ (blks.length - 1 - t)) =
          (toPoly ctx.q ctx.n G).comp (toPoly ctx.q ctx.n H) := by
        have hgetD : ∀ t < L, blks.getD t 0 = (G / ctx.Bm ^ (L - 1 - t)) % ctx.Bm := by
          intro t ht
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          simp only [Option.getD_some, hblks_spec, List.getElem_map, List.getElem_reverse,
            List.length_range, List.getElem_range]
        rw [hblks_len]
        have hrev_sum :
            (∑ t ∈ Finset.range L,
              (∑ j ∈ Finset.range ctx.m,
                Polynomial.C ((coeff96 (blks.getD t 0) j : ℕ) : ZMod ctx.q) * (toPoly ctx.q ctx.n H) ^ j) *
                ((toPoly ctx.q ctx.n H) ^ ctx.m) ^ (L - 1 - t)) =
            ∑ u ∈ Finset.range L,
              (∑ j ∈ Finset.range ctx.m,
                Polynomial.C ((coeff96 G (u * ctx.m + j) : ℕ) : ZMod ctx.q) * (toPoly ctx.q ctx.n H) ^ j) *
                ((toPoly ctx.q ctx.n H) ^ ctx.m) ^ u := by
          refine Finset.sum_bij (fun t _ => L - 1 - t) ?_ ?_ ?_ ?_
          · intro t ht; rw [Finset.mem_range] at ht ⊢; omega
          · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_range] at ht1 ht2; omega
          · intro u hu; rw [Finset.mem_range] at hu; exact ⟨L - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t ht
            rw [Finset.mem_range] at ht
            rw [hgetD t ht]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [hblk_coeff (L - 1 - t) j (Finset.mem_range.mp hj)]
        rw [hrev_sum]
        have hflat :
            (∑ u ∈ Finset.range L,
              (∑ j ∈ Finset.range ctx.m,
                Polynomial.C ((coeff96 G (u * ctx.m + j) : ℕ) : ZMod ctx.q) * (toPoly ctx.q ctx.n H) ^ j) *
                ((toPoly ctx.q ctx.n H) ^ ctx.m) ^ u) =
            ∑ i ∈ Finset.range (L * ctx.m),
              Polynomial.C ((coeff96 G i : ℕ) : ZMod ctx.q) * (toPoly ctx.q ctx.n H) ^ i := by
          simp_rw [Finset.sum_mul]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun x _ => x.1 * ctx.m + x.2) ?_ ?_ ?_ ?_
          · intro x hx
            rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
            rw [Finset.mem_range] at h1 h2 ⊢
            have : (x.1 + 1) * ctx.m ≤ L * ctx.m := Nat.mul_le_mul_right ctx.m h1
            nlinarith
          · intro x1 hx1 x2 hx2 heq
            rcases Finset.mem_product.mp hx1 with ⟨_, h1b⟩
            rcases Finset.mem_product.mp hx2 with ⟨_, h2b⟩
            rw [Finset.mem_range] at h1b h2b
            have hq_eq : x1.1 = x2.1 := by
              have hdiv1 : (x1.1 * ctx.m + x1.2) / ctx.m = x1.1 := by
                rw [mul_comm x1.1 ctx.m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1b, add_zero]
              have hdiv2 : (x2.1 * ctx.m + x2.2) / ctx.m = x2.1 := by
                rw [mul_comm x2.1 ctx.m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2b, add_zero]
              rw [← hdiv1, ← hdiv2, heq]
            ext
            · exact hq_eq
            · rw [hq_eq] at heq; omega
          · intro i hi
            rw [Finset.mem_range] at hi
            refine ⟨(i / ctx.m, i % ctx.m), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
            · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by omega)]; exact hi
            · rw [Finset.mem_range]; exact Nat.mod_lt i (by omega)
            · dsimp only; rw [mul_comm]; exact Nat.div_add_mod i ctx.m
          · intro x _
            rw [mul_assoc, ← pow_mul, mul_comm ctx.m x.1, ← pow_add, add_comm x.2]
        rw [hflat]
        have htrim :
            (∑ i ∈ Finset.range (L * ctx.m),
              Polynomial.C ((coeff96 G i : ℕ) : ZMod ctx.q) * (toPoly ctx.q ctx.n H) ^ i) =
            ∑ i ∈ Finset.range ctx.n,
              Polynomial.C ((coeff96 G i : ℕ) : ZMod ctx.q) * (toPoly ctx.q ctx.n H) ^ i := by
          symm
          apply Finset.sum_subset (Finset.range_mono hL_ge)
          intro i _ hi
          have hge : ctx.n ≤ i := by simpa [Finset.mem_range] using hi
          rw [coeff96_eq_zero_of_lt hG.1 hge, Nat.cast_zero, Polynomial.C_0, zero_mul]
        rw [htrim]
        unfold toPoly
        rw [Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      have hd := hgl.2
      rw [toPoly_zero, zero_mul, zero_add, hcomp_eq] at hd
      simpa [neg_sub] using dvd_neg.mpr hd

/-! ### Part 7: Frobenius endomorphism lemma and addition-chain powering -/

private lemma sub_dvd_comp_sub {R : Type*} [CommRing R] (P u v : Polynomial R) :
    u - v ∣ P.comp u - P.comp v := by
  induction P using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    rw [Polynomial.add_comp, Polynomial.add_comp]
    have halg : p1.comp u + p2.comp u - (p1.comp v + p2.comp v) =
        (p1.comp u - p1.comp v) + (p2.comp u - p2.comp v) := by ring
    rw [halg]
    exact dvd_add ih1 ih2
  | monomial k c =>
    rw [Polynomial.monomial_comp, Polynomial.monomial_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow u v k) _

private lemma comp_X_pow_prime {q : Nat} (hq : q.Prime) (g : Polynomial (ZMod q)) :
    g.comp (Polynomial.X ^ q) = g ^ q := by
  have : Fact q.Prime := ⟨hq⟩
  induction g using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    rw [Polynomial.add_comp, ih1, ih2, add_pow_char]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow,
        ZMod.pow_card c, ← pow_mul, ← pow_mul, mul_comm q k]

private lemma comp_X_pow_prime_pow {q : Nat} (hq : q.Prime) (g : Polynomial (ZMod q)) :
    ∀ b : Nat, g.comp (Polynomial.X ^ (q ^ b)) = g ^ (q ^ b)
  | 0 => by simp
  | b + 1 => by
    have hX : (Polynomial.X : Polynomial (ZMod q)) ^ (q ^ (b + 1)) =
        (Polynomial.X ^ (q ^ b)).comp (Polynomial.X ^ q) := by
      rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm q (q ^ b), ← pow_succ]
    rw [hX, ← Polynomial.comp_assoc, comp_X_pow_prime_pow hq g b,
        comp_X_pow_prime hq (g ^ (q ^ b)), ← pow_mul, ← pow_succ]

private lemma comp_frob_dvd {q a b : Nat} (hq : q.Prime) {f g h : Polynomial (ZMod q)}
    (hga : f ∣ g - Polynomial.X ^ (q ^ a)) (hhb : f ∣ h - Polynomial.X ^ (q ^ b)) :
    f ∣ g.comp h - Polynomial.X ^ (q ^ (a + b)) := by
  have h1 : f ∣ g.comp h - g.comp (Polynomial.X ^ (q ^ b)) :=
    dvd_trans hhb (sub_dvd_comp_sub g h _)
  have h2 : g.comp (Polynomial.X ^ (q ^ b)) = g ^ (q ^ b) :=
    comp_X_pow_prime_pow hq g b
  have h3 : f ∣ g ^ (q ^ b) - Polynomial.X ^ (q ^ (a + b)) := by
    rw [pow_add, pow_mul]
    exact dvd_trans hga (sub_dvd_pow_sub_pow g (Polynomial.X ^ (q ^ a)) (q ^ b))
  rw [h2] at h1
  simpa [sub_add_sub_cancel] using dvd_add h1 h3

private def buildPows (ctx : Ctx) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, acc => some acc.reverse
  | Nat.succ k, cur, acc =>
    match compModF ctx cur cur with
    | none => none
    | some nxt => buildPows ctx k nxt (nxt :: acc)

private lemma buildPows_sound {ctx : Ctx} (hc : CtxValid ctx) :
    ∀ k cur acc res,
      LanesLt ctx.q ctx.n cur →
      acc.length > 0 →
      (toPoly ctx.q (ctx.n + 1) ctx.F ∣
        toPoly ctx.q ctx.n cur - Polynomial.X ^ (ctx.q ^ (2 ^ (acc.length - 1)))) →
      (∀ (j : Nat) (hj : j < acc.length),
        LanesLt ctx.q ctx.n (acc.reverse[j]'(by simpa using hj)) ∧
        toPoly ctx.q (ctx.n + 1) ctx.F ∣
          toPoly ctx.q ctx.n (acc.reverse[j]'(by simpa using hj)) - Polynomial.X ^ (ctx.q ^ (2 ^ j))) →
      buildPows ctx k cur acc = some res →
      res.length = acc.length + k ∧
      ∀ (j : Nat) (hj : j < res.length),
        LanesLt ctx.q ctx.n (res[j]'hj) ∧
        toPoly ctx.q (ctx.n + 1) ctx.F ∣
          toPoly ctx.q ctx.n (res[j]'hj) - Polynomial.X ^ (ctx.q ^ (2 ^ j))
  | 0, cur, acc, res, _, _, _, hacc, h => by
    unfold buildPows at h
    cases h
    exact ⟨by simp, fun j hj => hacc j (by simpa using hj)⟩
  | Nat.succ k, cur, acc, res, hcur_l, hacc_pos, hcur_d, hacc, h => by
    unfold buildPows at h
    cases hcm : compModF ctx cur cur with
    | none => rw [hcm] at h; cases h
    | some nxt =>
      rw [hcm] at h
      have hcs := compModF_sound hc hcur_l hcur_l hcm
      have hfrob := comp_frob_dvd hc.1 hcur_d hcur_d
      have h2eq : 2 ^ (acc.length - 1) + 2 ^ (acc.length - 1) = 2 ^ acc.length := by
        have hlen : (acc.length - 1) + 1 = acc.length := by omega
        conv_rhs => rw [← hlen, pow_succ]
        ring
      rw [h2eq] at hfrob
      have hnxt_d : toPoly ctx.q (ctx.n + 1) ctx.F ∣
          toPoly ctx.q ctx.n nxt - Polynomial.X ^ (ctx.q ^ (2 ^ acc.length)) := by
        have hsub := dvd_sub hfrob hcs.2
        have halg : (toPoly ctx.q ctx.n cur).comp (toPoly ctx.q ctx.n cur) -
              Polynomial.X ^ (ctx.q ^ (2 ^ acc.length)) -
              ((toPoly ctx.q ctx.n cur).comp (toPoly ctx.q ctx.n cur) - toPoly ctx.q ctx.n nxt) =
            toPoly ctx.q ctx.n nxt - Polynomial.X ^ (ctx.q ^ (2 ^ acc.length)) := by ring
        rwa [halg] at hsub
      have hacc' : ∀ (j : Nat) (hj : j < (nxt :: acc).length),
          LanesLt ctx.q ctx.n ((nxt :: acc).reverse[j]'(by simpa using hj)) ∧
          toPoly ctx.q (ctx.n + 1) ctx.F ∣
            toPoly ctx.q ctx.n ((nxt :: acc).reverse[j]'(by simpa using hj)) -
              Polynomial.X ^ (ctx.q ^ (2 ^ j)) := by
        intro j hj
        simp only [List.length_cons] at hj
        have hrev : (nxt :: acc).reverse = acc.reverse ++ [nxt] := List.reverse_cons
        by_cases hlt : j < acc.length
        · have hget : ((nxt :: acc).reverse[j]'(by simpa using hj)) =
              acc.reverse[j]'(by simpa using hlt) := by
            simp only [hrev]
            rw [List.getElem_append_left (by simpa using hlt)]
          rw [hget]
          exact hacc j hlt
        · have hj_eq : j = acc.length := by omega
          subst hj_eq
          have hget : ((nxt :: acc).reverse[acc.length]'(by simp)) = nxt := by
            simp only [hrev]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [hget]
          exact ⟨hcs.1, hnxt_d⟩
      have ih := buildPows_sound hc k nxt (nxt :: acc) res hcs.1 (by simp)
        (by simpa using hnxt_d) hacc' h
      exact ⟨by simp [ih.1]; omega, ih.2⟩

private def applyPows (ctx : Ctx) : List Nat → Nat → Option Nat → Option Nat
  | [], _, none => some B96
  | [], _, some acc => some acc
  | p0 :: ps, k, acc =>
    if Nat.beq k 0 then
      match acc with
      | none => some B96
      | some a => some a
    else if Nat.beq (Nat.mod k 2) 1 then
      match acc with
      | none => applyPows ctx ps (Nat.div k 2) (some p0)
      | some a =>
        match compModF ctx a p0 with
        | none => none
        | some nxt => applyPows ctx ps (Nat.div k 2) (some nxt)
    else applyPows ctx ps (Nat.div k 2) acc

private lemma applyPows_sound {ctx : Ctx} (hc : CtxValid ctx) :
    ∀ (ps : List Nat) (shift k a : Nat) (acc : Option Nat) (R : Nat),
      k < 2 ^ ps.length →
      (match acc with
       | none => a = 0
       | some A => LanesLt ctx.q ctx.n A ∧
           toPoly ctx.q (ctx.n + 1) ctx.F ∣ toPoly ctx.q ctx.n A - Polynomial.X ^ (ctx.q ^ a)) →
      (∀ (j : Nat) (hj : j < ps.length),
        LanesLt ctx.q ctx.n (ps[j]'hj) ∧
        toPoly ctx.q (ctx.n + 1) ctx.F ∣
          toPoly ctx.q ctx.n (ps[j]'hj) - Polynomial.X ^ (ctx.q ^ (2 ^ (shift + j)))) →
      applyPows ctx ps k acc = some R →
      LanesLt ctx.q ctx.n R ∧
      toPoly ctx.q (ctx.n + 1) ctx.F ∣
        toPoly ctx.q ctx.n R - Polynomial.X ^ (ctx.q ^ (a + k * 2 ^ shift))
  | [], shift, k, a, acc, R, hk, hacc, _, h => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    cases acc with
    | none =>
      unfold applyPows at h; cases h
      have hX := lanesLt_X (n := ctx.n) hc.1.one_lt hc.2.2.1
      rw [hacc]
      exact ⟨hX.1, by simp [hX.2]⟩
    | some A =>
      unfold applyPows at h; cases h
      exact ⟨hacc.1, by simpa using hacc.2⟩
  | p0 :: ps, shift, k, a, acc, R, hk, hacc, hps, h => by
    unfold applyPows at h
    by_cases hk0 : k = 0
    · rw [if_pos ((nat_beq_true _ 0).mpr hk0)] at h
      subst hk0
      cases acc with
      | none =>
        cases h
        have hX := lanesLt_X (n := ctx.n) hc.1.one_lt hc.2.2.1
        rw [hacc]
        exact ⟨hX.1, by simp [hX.2]⟩
      | some A =>
        cases h
        exact ⟨hacc.1, by simpa using hacc.2⟩
    · rw [if_neg (fun hb => hk0 ((nat_beq_true _ 0).mp hb))] at h
      have hdiv_lt : k / 2 < 2 ^ ps.length := by
        simp only [List.length_cons, pow_succ'] at hk; omega
      have hps' : ∀ (j : Nat) (hj : j < ps.length),
          LanesLt ctx.q ctx.n (ps[j]'hj) ∧
          toPoly ctx.q (ctx.n + 1) ctx.F ∣
            toPoly ctx.q ctx.n (ps[j]'hj) - Polynomial.X ^ (ctx.q ^ (2 ^ (shift + 1 + j))) := by
        intro j hj
        have hs := hps (j + 1) (by simp; omega)
        simpa [add_assoc, add_comm 1 j] using hs
      have hp0 := hps 0 (by simp)
      dsimp only [List.getElem_cons_zero] at hp0
      by_cases hodd : k % 2 = 1
      · rw [if_pos ((nat_beq_true _ 1).mpr (by simpa [nat_mod_eq] using hodd))] at h
        have hexp_eq : a + 2 ^ shift + (k / 2) * 2 ^ (shift + 1) = a + k * 2 ^ shift := by
          rw [pow_succ']
          have hdm : k = 2 * (k / 2) + 1 := by omega
          conv_rhs => rw [hdm]
          ring
        cases acc with
        | none =>
          have ha0 : a = 0 := hacc
          have hnext_d : toPoly ctx.q (ctx.n + 1) ctx.F ∣
              toPoly ctx.q ctx.n p0 - Polynomial.X ^ (ctx.q ^ (a + 2 ^ shift)) := by
            simpa [ha0] using hp0.2
          have hrec := applyPows_sound hc ps (shift + 1) (k / 2) (a + 2 ^ shift) (some p0) R
            hdiv_lt ⟨hp0.1, hnext_d⟩ hps' (by simpa [nat_div_eq] using h)
          rwa [hexp_eq] at hrec
        | some A =>
          dsimp only at h
          cases hcm : compModF ctx A p0 with
          | none => rw [hcm] at h; cases h
          | some nxt =>
            rw [hcm] at h
            have hcs := compModF_sound hc hacc.1 hp0.1 hcm
            have hfrob := comp_frob_dvd hc.1 hacc.2 (by simpa using hp0.2)
            have hnxt_d : toPoly ctx.q (ctx.n + 1) ctx.F ∣
                toPoly ctx.q ctx.n nxt - Polynomial.X ^ (ctx.q ^ (a + 2 ^ shift)) := by
              have hsub := dvd_sub hfrob hcs.2
              have halg : (toPoly ctx.q ctx.n A).comp (toPoly ctx.q ctx.n p0) -
                    Polynomial.X ^ (ctx.q ^ (a + 2 ^ shift)) -
                    ((toPoly ctx.q ctx.n A).comp (toPoly ctx.q ctx.n p0) - toPoly ctx.q ctx.n nxt) =
                  toPoly ctx.q ctx.n nxt - Polynomial.X ^ (ctx.q ^ (a + 2 ^ shift)) := by ring
              rwa [halg] at hsub
            have hrec := applyPows_sound hc ps (shift + 1) (k / 2) (a + 2 ^ shift) (some nxt) R
              hdiv_lt ⟨hcs.1, hnxt_d⟩ hps' (by simpa [nat_div_eq] using h)
            rwa [hexp_eq] at hrec
      · rw [if_neg (fun hb => hodd (by simpa [nat_mod_eq] using (nat_beq_true _ 1).mp hb))] at h
        have hexp_eq : a + (k / 2) * 2 ^ (shift + 1) = a + k * 2 ^ shift := by
          rw [pow_succ']
          have hdm : k = 2 * (k / 2) := by omega
          conv_rhs => rw [hdm]
          ring
        have hrec := applyPows_sound hc ps (shift + 1) (k / 2) a acc R
          hdiv_lt hacc hps' (by simpa [nat_div_eq] using h)
        rwa [hexp_eq] at hrec

/-! ### Part 8: Partition polynomial packing, Newton hint, unpacking, and row checker -/

private def pNat (k : Nat) : Nat := (vGet pTree k).toNat

private lemma pNat_eq_p (k : Nat) (hk : k < 560) : pNat k = OMA.S_oeis_a224418.p k := by
  unfold pNat
  rw [pTree_eq_pt k hk]
  exact Int.toNat_natCast (OMA.S_oeis_a224418.p k)

private def packFRec (q : Nat) : Nat → Nat
  | 0 => 0
  | Nat.succ k => Nat.add (Nat.mul (packFRec q k) B96) (Nat.mod (pNat k) q)

private lemma packFRec_sound (q : Nat) (hq : 0 < q) (hqB : q ≤ B96) :
    ∀ m, LanesLt q m (packFRec q m) ∧
      toPoly q m (packFRec q m) =
        ∑ k ∈ Finset.range m,
          Polynomial.C ((pNat k : ℕ) : ZMod q) * Polynomial.X ^ (m - 1 - k)
  | 0 => ⟨⟨by simp [packFRec], fun _ hi => by omega⟩, by simp [packFRec, toPoly]⟩
  | Nat.succ m => by
    have ih := packFRec_sound q hq hqB m
    unfold packFRec
    rw [nat_add_eq, nat_mul_eq, nat_mod_eq]
    have hmod_lt : pNat m % q < q := Nat.mod_lt _ hq
    have hmod_B : pNat m % q < B96 := lt_of_lt_of_le hmod_lt hqB
    have hlt_pow : packFRec q m * B96 + pNat m % q < B96 ^ (m + 1) := by
      rw [pow_succ]
      have h1 : packFRec q m + 1 ≤ B96 ^ m := ih.1.1
      have h2 := Nat.mul_le_mul_right B96 h1
      rw [add_mul, one_mul] at h2
      omega
    have hc0 : coeff96 (packFRec q m * B96 + pNat m % q) 0 = pNat m % q := by
      unfold coeff96
      rw [pow_zero, Nat.div_one, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_B]
    have hcs : ∀ i, coeff96 (packFRec q m * B96 + pNat m % q) (i + 1) = coeff96 (packFRec q m) i := by
      intro i
      have hdiv : (packFRec q m * B96 + pNat m % q) / B96 = packFRec q m := by
        rw [mul_comm, Nat.mul_add_div B96_pos, Nat.div_eq_of_lt hmod_B, add_zero]
      have := coeff96_div_pow (packFRec q m * B96 + pNat m % q) 1 i
      rw [pow_one, hdiv, add_comm 1 i] at this
      exact this.symm
    constructor
    · refine ⟨hlt_pow, fun i hi => ?_⟩
      cases i with
      | zero => rw [hc0]; exact hmod_lt
      | succ i => rw [hcs i]; exact ih.1.2 i (by omega)
    · unfold toPoly
      rw [Finset.sum_range_succ', pow_zero, mul_one, hc0, ZMod.natCast_mod]
      have hshift :
          (∑ i ∈ Finset.range m,
            Polynomial.C ((coeff96 (packFRec q m * B96 + pNat m % q) (i + 1) : ℕ) : ZMod q) *
              Polynomial.X ^ (i + 1)) =
          (toPoly q m (packFRec q m)) * Polynomial.X := by
        unfold toPoly
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcs i, pow_succ, mul_assoc]
      rw [hshift, ih.2, Finset.sum_mul, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
      · simp

private def rev96Mod (q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | Nat.succ k, x, acc =>
    rev96Mod q k (Nat.div x B96) (Nat.add (Nat.mul acc B96) (Nat.mod (Nat.mod x B96) q))

private lemma rev96Mod_lanes (q : Nat) (hq : 0 < q) (hqB : q ≤ B96) :
    ∀ k j x acc, LanesLt q j acc → LanesLt q (j + k) (rev96Mod q k x acc)
  | 0, j, _, acc, hacc => by simpa [rev96Mod] using hacc
  | Nat.succ k, j, x, acc, hacc => by
    unfold rev96Mod
    have hd_lt : (x % B96) % q < q := Nat.mod_lt _ hq
    have hd_B : (x % B96) % q < B96 := lt_of_lt_of_le hd_lt hqB
    have hacc' : LanesLt q (j + 1) (Nat.add (Nat.mul acc B96) (Nat.mod (Nat.mod x B96) q)) := by
      rw [nat_add_eq, nat_mul_eq, nat_mod_eq, nat_mod_eq]
      constructor
      · rw [pow_succ]
        have h1 : acc + 1 ≤ B96 ^ j := hacc.1
        have h2 := Nat.mul_le_mul_right B96 h1
        rw [add_mul, one_mul] at h2
        omega
      · intro i hi
        cases i with
        | zero =>
          unfold coeff96
          rw [pow_zero, Nat.div_one, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_B]
          exact hd_lt
        | succ i =>
          have hdiv : (acc * B96 + (x % B96) % q) / B96 = acc := by
            rw [mul_comm, Nat.mul_add_div B96_pos, Nat.div_eq_of_lt hd_B, add_zero]
          have := coeff96_div_pow (acc * B96 + (x % B96) % q) 1 i
          rw [pow_one, hdiv, add_comm 1 i] at this
          rw [← this]
          exact hacc.2 i (by omega)
    simpa [add_assoc, add_comm 1 k] using rev96Mod_lanes q hq hqB k (j + 1) (Nat.div x B96) _ hacc'

private def unpackBaseQ (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | Nat.succ k, x =>
    Nat.add (Nat.mod x q) (Nat.mul (unpackBaseQ q k (Nat.div x q)) B96)

private lemma unpackBaseQ_lanes (q : Nat) (hq : 0 < q) (hqB : q ≤ B96) :
    ∀ k x, LanesLt q k (unpackBaseQ q k x)
  | 0, _ => ⟨by simp [unpackBaseQ], fun _ hi => by omega⟩
  | Nat.succ k, x => by
    have ih := unpackBaseQ_lanes q hq hqB k (Nat.div x q)
    unfold unpackBaseQ
    rw [nat_add_eq, nat_mul_eq, nat_mod_eq]
    have hd_lt : x % q < q := Nat.mod_lt _ hq
    have hd_B : x % q < B96 := lt_of_lt_of_le hd_lt hqB
    constructor
    · rw [pow_succ]
      have h1 : unpackBaseQ q k (Nat.div x q) + 1 ≤ B96 ^ k := ih.1
      have h2 := Nat.mul_le_mul_right B96 h1
      rw [add_mul, one_mul] at h2
      omega
    · intro i hi
      cases i with
      | zero =>
        unfold coeff96
        rw [pow_zero, Nat.div_one, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_B]
        exact hd_lt
      | succ i =>
        have hdiv : (x % q + unpackBaseQ q k (Nat.div x q) * B96) / B96 =
            unpackBaseQ q k (Nat.div x q) := by
          rw [add_comm, mul_comm, Nat.mul_add_div B96_pos, Nat.div_eq_of_lt hd_B, add_zero]
        have := coeff96_div_pow (x % q + unpackBaseQ q k (Nat.div x q) * B96) 1 i
        rw [pow_one, hdiv, add_comm 1 i] at this
        rw [← this]
        exact ih.2 i (by omega)

private def newtonLoop (q Mq Mq1 revF target : Nat) : Nat → Nat → Nat → Nat
  | 0, _, G => G
  | Nat.succ fuel, prec, G =>
    if Nat.ble target prec then G
    else
      let prec2 := Nat.min (Nat.mul 2 prec) target
      let Bprec2 := Nat.pow B96 prec2
      let o := mkOnes prec2
      let hi := Nat.mul HI48 o
      let qv := Nat.mul q o
      let t1 := reduceVec q Mq Mq1 hi (Nat.mod (Nat.mul (Nat.mod revF Bprec2) G) Bprec2)
      let t2 := reduceVec q Mq Mq1 hi (Nat.sub (Nat.add 2 qv) t1)
      let G1 := reduceVec q Mq Mq1 hi (Nat.mod (Nat.mul G t2) Bprec2)
      newtonLoop q Mq Mq1 revF target fuel prec2 G1

private def makeMu (q Mq Mq1 F n : Nat) : Nat :=
  let revF := rev96Mod q (Nat.add n 1) F 0
  let G := newtonLoop q Mq Mq1 revF (Nat.add n 1) 10 1 1
  rev96Mod q (Nat.add n 1) G 0

private lemma makeMu_lanes {q Mq Mq1 F n : Nat} (hq : 0 < q) (hqB : q ≤ B96) :
    LanesLt q (n + 1) (makeMu q Mq Mq1 F n) := by
  unfold makeMu
  have h0 : LanesLt q 0 0 := ⟨by simp, fun _ hi => by omega⟩
  simpa [nat_add_eq] using rev96Mod_lanes q hq hqB (n + 1) 0 _ 0 h0

private lemma lt_B96_of_lt14 {q : Nat} (hq : q < 16384) :
    q ≤ B96 ∧ (q - 1) * q ≤ B96 ∧ q + q ≤ B96 := by
  have h1 : 16384 * 16384 ≤ B96 := by rw [B96_eq]; norm_num
  have h2 : (q - 1) * q ≤ 16384 * 16384 := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨by omega, le_trans h2 h1, by omega⟩

private def ceilSqrtAux (n : Nat) : Nat → Nat → Nat
  | 0, m => m
  | Nat.succ fuel, m =>
    if Nat.ble n (Nat.mul m m) then m else ceilSqrtAux n fuel (Nat.add m 1)

private def ceilSqrt (n : Nat) : Nat := ceilSqrtAux n 19 1

private lemma ceilSqrtAux_spec (n : Nat) :
    ∀ fuel m, 1 ≤ m → n ≤ (m + fuel) * (m + fuel) →
      1 ≤ ceilSqrtAux n fuel m ∧ ceilSqrtAux n fuel m ≤ m + fuel ∧
      n ≤ ceilSqrtAux n fuel m * ceilSqrtAux n fuel m
  | 0, m, hm, hle => by
    unfold ceilSqrtAux
    exact ⟨hm, by omega, by simpa using hle⟩
  | Nat.succ fuel, m, hm, hle => by
    unfold ceilSqrtAux
    by_cases h : n ≤ m * m
    · rw [if_pos ((nat_ble_true _ _).mpr (by simpa [nat_mul_eq] using h))]
      exact ⟨hm, by omega, h⟩
    · rw [if_neg (fun hb => h (by simpa [nat_mul_eq] using (nat_ble_true _ _).mp hb))]
      have ih := ceilSqrtAux_spec n fuel (m + 1) (by omega) (by simpa [add_assoc, add_comm 1 fuel] using hle)
      simpa [nat_add_eq, add_assoc, add_comm 1 fuel] using ih

private lemma ceilSqrt_spec {n : Nat} (hn : n ≤ 400) :
    1 ≤ ceilSqrt n ∧ ceilSqrt n ≤ 20 ∧ n ≤ ceilSqrt n * ceilSqrt n :=
  ceilSqrtAux_spec n 19 1 (by omega) (by omega)

private def log2FloorAux : Nat → Nat → Nat
  | 0, _ => 0
  | Nat.succ fuel, k =>
    if Nat.ble k 1 then 0 else Nat.add 1 (log2FloorAux fuel (Nat.div k 2))

private def log2Floor (n : Nat) : Nat := log2FloorAux 10 n

private lemma log2FloorAux_spec : ∀ fuel k, k < 2 ^ (fuel + 1) → k < 2 ^ (log2FloorAux fuel k + 1)
  | 0, k, hk => by simpa [log2FloorAux] using hk
  | Nat.succ fuel, k, hk => by
    unfold log2FloorAux
    by_cases hk1 : k ≤ 1
    · rw [if_pos ((nat_ble_true _ 1).mpr hk1)]; simp; omega
    · rw [if_neg (fun hb => hk1 ((nat_ble_true _ 1).mp hb))]
      have hdiv : k / 2 < 2 ^ (fuel + 1) := by
        have : 2 ^ (fuel + 2) = 2 * 2 ^ (fuel + 1) := by rw [pow_succ']
        omega
      have ih := log2FloorAux_spec fuel (k / 2) hdiv
      rw [nat_add_eq, nat_div_eq, show 1 + log2FloorAux fuel (k / 2) + 1 = (log2FloorAux fuel (k / 2) + 1) + 1 by omega,
          pow_succ']
      omega

private lemma log2Floor_spec {n : Nat} (hn : n ≤ 400) : n < 2 ^ (log2Floor n + 1) :=
  log2FloorAux_spec 10 n (by omega)

private lemma partitionPoly_monic_deg {q n : Nat} (hq : q.Prime) (hn : 1 < n) :
    let f : Polynomial (ZMod q) :=
      ∑ k ∈ Finset.range (n + 1), Polynomial.C ((OMA.S_oeis_a224418.p k : ℕ) : ZMod q) * Polynomial.X ^ (n - k)
    f.Monic ∧ f.natDegree = n := by
  intro f
  have : Fact q.Prime := ⟨hq⟩
  have hp0 : OMA.S_oeis_a224418.p 0 = 1 := by
    have := pNat_eq_p 0 (by decide)
    rw [← this]
    rfl
  have hmem0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hf_split : f = Polynomial.X ^ n +
      ∑ k ∈ (Finset.range (n + 1)).erase 0,
        Polynomial.C ((OMA.S_oeis_a224418.p k : ℕ) : ZMod q) * Polynomial.X ^ (n - k) := by
    unfold f
    rw [← Finset.add_sum_erase _ _ hmem0, hp0, Nat.cast_one, Polynomial.C_1, one_mul, Nat.sub_zero]
  set g := ∑ k ∈ (Finset.range (n + 1)).erase 0,
      Polynomial.C ((OMA.S_oeis_a224418.p k : ℕ) : ZMod q) * Polynomial.X ^ (n - k)
  have hg_deg : g.degree < (Polynomial.X ^ n : Polynomial (ZMod q)).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hlt : n - k < n := by omega
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le (n - k) _) (WithBot.coe_lt_coe.mpr hlt)
  rw [hf_split]
  have hmonic : (Polynomial.X ^ n + g).Monic := (Polynomial.monic_X_pow n).add_of_left hg_deg
  have hdeg_eq : (Polynomial.X ^ n + g).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hg_deg, Polynomial.degree_X_pow]
  exact ⟨hmonic, Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq⟩

private lemma coeff96_B96_le_one (i : Nat) : coeff96 B96 i ≤ 1 := by
  have h1 : 1 < B96 := by rw [B96_eq]; norm_num
  unfold coeff96
  match i with
  | 0 => rw [pow_zero, Nat.div_one, Nat.mod_self]; exact Nat.zero_le 1
  | 1 => rw [pow_one, Nat.div_self B96_pos, Nat.mod_eq_of_lt h1]
  | i + 2 =>
    have hlt : B96 < B96 ^ (i + 2) := by
      calc B96 = B96 ^ 1 := (pow_one B96).symm
        _ < B96 ^ (i + 2) := Nat.pow_lt_pow_right h1 (Nat.succ_lt_succ (Nat.zero_lt_succ i))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
    exact Nat.zero_le 1

private def prodDiffsStep (ctx : Ctx) (pows : List Nat) (n r acc : Nat) : Option Nat :=
  match applyPows ctx pows (Nat.div n r) none with
  | none => none
  | some hr =>
    let gr := reduceExact ctx.q ctx.Mq1 ctx.hiN (Nat.add hr (Nat.mul (Nat.sub ctx.q 1) B96))
    mulModF ctx acc gr

private def prodDiffs (ctx : Ctx) (pows : List Nat) (n : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | r :: rest, acc =>
    match prodDiffsStep ctx pows n r acc with
    | none => none
    | some acc1 => prodDiffs ctx pows n rest acc1

private lemma prodDiffs_step_alg {R : Type*} [CommRing R] {f A D G A1 Pr P : R}
    (h1 : f ∣ D - G) (h2 : f ∣ A * G - A1) (h3 : f ∣ A1 * Pr - P) :
    f ∣ A * (D * Pr) - P := by
  have hd1 : f ∣ (A * (D - G)) * Pr := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 A) Pr
  have hd2 : f ∣ (A * G - A1) * Pr := dvd_mul_of_dvd_left h2 Pr
  have hcomb := dvd_add (dvd_add hd1 hd2) h3
  have halg : (A * (D - G)) * Pr + (A * G - A1) * Pr + (A1 * Pr - P) = A * (D * Pr) - P := by ring
  rwa [halg] at hcomb

private lemma prodDiffsStep_sound {ctx : Ctx} (hc : CtxValid ctx) {pows : List Nat}
    (hn_lt : ctx.n < 2 ^ pows.length)
    (hpows : ∀ (j : Nat) (hj : j < pows.length),
      LanesLt ctx.q ctx.n (pows[j]'hj) ∧
      toPoly ctx.q (ctx.n + 1) ctx.F ∣
        toPoly ctx.q ctx.n (pows[j]'hj) - Polynomial.X ^ (ctx.q ^ (2 ^ j)))
    {r acc acc1 : Nat} (hacc : LanesLt ctx.q ctx.n acc)
    (h : prodDiffsStep ctx pows ctx.n r acc = some acc1) :
    LanesLt ctx.q ctx.n acc1 ∧
    toPoly ctx.q (ctx.n + 1) ctx.F ∣
      toPoly ctx.q ctx.n acc * (Polynomial.X ^ (ctx.q ^ (ctx.n / r)) - Polynomial.X) -
      toPoly ctx.q ctx.n acc1 := by
  unfold prodDiffsStep at h
  cases hapr : applyPows ctx pows (Nat.div ctx.n r) none with
  | none => rw [hapr] at h; cases h
  | some hr_val =>
    rw [hapr] at h
    dsimp only at h
    obtain ⟨hq0, hq2, _, _, _⟩ := ctx_bounds hc
    have hq := hc.1
    have hn2 := hc.2.2.1
    have hMq := hc.2.2.2.2.2.2.2.2.2.1
    have hMq1 := hc.2.2.2.2.2.2.2.2.2.2.1
    have hhiN := hc.2.2.2.2.2.2.2.2.2.2.2.1
    have hX := lanesLt_X (n := ctx.n) hq.one_lt hn2
    have hnr_lt : ctx.n / r < 2 ^ pows.length :=
      lt_of_le_of_lt (Nat.div_le_self ctx.n r) hn_lt
    have hapr_s := applyPows_sound hc pows 0 (ctx.n / r) 0 none hr_val hnr_lt rfl
      (by simpa using hpows) (by simpa [nat_div_eq] using hapr)
    have hhr_d : toPoly ctx.q (ctx.n + 1) ctx.F ∣
        Polynomial.X ^ (ctx.q ^ (ctx.n / r)) - toPoly ctx.q ctx.n hr_val := by
      have hd := hapr_s.2
      simpa [pow_zero, mul_one, zero_add, neg_sub] using dvd_neg.mpr hd
    have hq1_l : LanesLt ctx.q ctx.n ((ctx.q - 1) * B96) := by
      have hsc := LanesLt_scalar_mul (le_refl (ctx.q - 1))
        (lt_B96_of_lt14 hc.2.1).2.1 hX.1
      refine ⟨hsc.1.1, fun i hi => ?_⟩
      rw [hsc.2 i hi]
      have hmul_le : (ctx.q - 1) * coeff96 B96 i ≤ ctx.q - 1 := by
        have := Nat.mul_le_mul_left (ctx.q - 1) (coeff96_B96_le_one i)
        rwa [mul_one] at this
      exact lt_of_le_of_lt hmul_le (Nat.sub_lt hq.pos Nat.one_pos)
    have hq1_p : toPoly ctx.q ctx.n ((ctx.q - 1) * B96) = -Polynomial.X := by
      have hsc := toPoly_scalar_mul (q := ctx.q) (le_refl (ctx.q - 1))
        (lt_B96_of_lt14 hc.2.1).2.1 hX.1
      rw [hsc, hX.2]
      have hcast : ((ctx.q - 1 : ℕ) : ZMod ctx.q) = -1 := by
        apply eq_neg_of_add_eq_zero_left
        rw [show ((ctx.q - 1 : ℕ) : ZMod ctx.q) + 1 = ((ctx.q - 1 + 1 : ℕ) : ZMod ctx.q) by push_cast; rfl,
            Nat.sub_add_cancel hq.pos, ZMod.natCast_self]
      rw [hcast, Polynomial.C_neg, Polynomial.C_1, neg_one_mul]
    have hsum_l := LanesLt_add (lt_B96_of_lt14 hc.2.1).2.2 hapr_s.1 hq1_l
    have hsum_p := toPoly_add (q := ctx.q) (lt_B96_of_lt14 hc.2.1).2.2 hapr_s.1 hq1_l
    have hgr_s := reduceExact_sound hq0 hq2 (by rw [← two_mul] at hsum_l; exact hsum_l.1)
    have hMq1' : ctx.Mq1 = Nat.add (Nat.div TWO48 ctx.q) 1 := by rw [hMq1, hMq]
    have harg_eq : Nat.add hr_val (Nat.mul (Nat.sub ctx.q 1) B96) = hr_val + (ctx.q - 1) * B96 := rfl
    generalize hgr_def : reduceExact ctx.q ctx.Mq1 ctx.hiN (Nat.add hr_val (Nat.mul (Nat.sub ctx.q 1) B96)) = gr at h
    have hgr_eq : gr = reduceExact ctx.q (Nat.add (Nat.div TWO48 ctx.q) 1) (Nat.mul HI48 (mkOnes ctx.n))
        (hr_val + (ctx.q - 1) * B96) := by
      rw [← hgr_def, hMq1', hhiN, harg_eq]
    have hgr_l : LanesLt ctx.q ctx.n gr := by rw [hgr_eq]; exact hgr_s.1
    have hgr_p : toPoly ctx.q ctx.n gr = toPoly ctx.q ctx.n hr_val - Polynomial.X := by
      rw [hgr_eq, hgr_s.2, hsum_p, hq1_p, sub_eq_add_neg]
    have hms := mulModF_sound hc hacc hgr_l h
    refine ⟨hms.1, ?_⟩
    have hgr_diff : toPoly ctx.q (ctx.n + 1) ctx.F ∣
        (Polynomial.X ^ (ctx.q ^ (ctx.n / r)) - Polynomial.X) - toPoly ctx.q ctx.n gr := by
      rw [hgr_p, sub_sub_sub_cancel_right]
      exact hhr_d
    have hd1 : toPoly ctx.q (ctx.n + 1) ctx.F ∣
        toPoly ctx.q ctx.n acc * ((Polynomial.X ^ (ctx.q ^ (ctx.n / r)) - Polynomial.X) - toPoly ctx.q ctx.n gr) :=
      dvd_mul_of_dvd_right hgr_diff _
    have hcomb := dvd_add hd1 hms.2
    have halg :
        toPoly ctx.q ctx.n acc * ((Polynomial.X ^ (ctx.q ^ (ctx.n / r)) - Polynomial.X) - toPoly ctx.q ctx.n gr) +
        (toPoly ctx.q ctx.n acc * toPoly ctx.q ctx.n gr - toPoly ctx.q ctx.n acc1) =
        toPoly ctx.q ctx.n acc * (Polynomial.X ^ (ctx.q ^ (ctx.n / r)) - Polynomial.X) -
        toPoly ctx.q ctx.n acc1 := by ring
    rwa [halg] at hcomb

private lemma prodDiffs_sound {ctx : Ctx} (hc : CtxValid ctx) {pows : List Nat}
    (hn_lt : ctx.n < 2 ^ pows.length)
    (hpows : ∀ (j : Nat) (hj : j < pows.length),
      LanesLt ctx.q ctx.n (pows[j]'hj) ∧
      toPoly ctx.q (ctx.n + 1) ctx.F ∣
        toPoly ctx.q ctx.n (pows[j]'hj) - Polynomial.X ^ (ctx.q ^ (2 ^ j))) :
    ∀ (rs : List Nat) (acc res : Nat),
      LanesLt ctx.q ctx.n acc →
      prodDiffs ctx pows ctx.n rs acc = some res →
      LanesLt ctx.q ctx.n res ∧
      toPoly ctx.q (ctx.n + 1) ctx.F ∣
        toPoly ctx.q ctx.n acc *
          (rs.map fun r => Polynomial.X ^ (ctx.q ^ (ctx.n / r)) - Polynomial.X).prod -
        toPoly ctx.q ctx.n res := by
  intro rs
  induction rs with
  | nil =>
    intro acc res hacc h
    unfold prodDiffs at h; cases h
    exact ⟨hacc, by simp⟩
  | cons r rest ih =>
    intro acc res hacc h
    unfold prodDiffs at h
    cases hst : prodDiffsStep ctx pows ctx.n r acc with
    | none => rw [hst] at h; cases h
    | some acc1 =>
      rw [hst] at h
      have hs := prodDiffsStep_sound hc hn_lt hpows hacc hst
      have hrec := ih acc1 res hs.1 h
      refine ⟨hrec.1, ?_⟩
      simp only [List.map_cons, List.prod_cons]
      exact prodDiffs_step_alg (by rw [sub_self]; exact dvd_zero _) hs.2 hrec.2

private def powModF20 (ctx : Ctx) (base exp : Nat) : Option Nat :=
  powModFAux ctx 20 base exp 1

private lemma powModF20_sound {ctx : Ctx} (hc : CtxValid ctx) {base exp R : Nat}
    (hexp : exp < 2 ^ 20) (hb : LanesLt ctx.q ctx.n base)
    (h : powModF20 ctx base exp = some R) :
    LanesLt ctx.q ctx.n R ∧
    toPoly ctx.q (ctx.n + 1) ctx.F ∣
      (toPoly ctx.q ctx.n base) ^ exp - toPoly ctx.q ctx.n R := by
  have hone := lanesLt_one (n := ctx.n) hc.1.one_lt (by have := hc.2.2.1; omega)
  have h' : powModFAux ctx 20 base exp 1 = some R := h
  have hs := powModFAux_sound hc 20 base exp 1 R hexp hb hone.1 h'
  rw [hone.2, one_mul] at hs
  exact hs

private def mkCtx (n q : Nat) : Ctx :=
  let m := ceilSqrt n
  let Bn := Nat.pow B96 n
  let Bm := Nat.pow B96 m
  let Mq := Nat.div TWO48 q
  let Mq1 := Nat.add Mq 1
  let onesN := mkOnes n
  let ones2N := mkOnes (Nat.mul 2 n)
  let F := packFRec q (Nat.add n 1)
  let mu := makeMu q Mq Mq1 F n
  { q := q, n := n, m := m, Bn := Bn, Bm := Bm,
    Mq := Mq, Mq1 := Mq1,
    hiN := Nat.mul HI48 onesN,
    hi2N := Nat.mul HI48 ones2N,
    qVec2N := Nat.mul q ones2N,
    F := F, mu := mu }

private lemma mkCtx_valid {n q : Nat} (hq : q.Prime) (hq14 : q < 16384)
    (hn2 : 2 ≤ n) (hn400 : n ≤ 400) :
    CtxValid (mkCtx n q) ∧
    toPoly q (n + 1) (mkCtx n q).F =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((OMA.S_oeis_a224418.p k : ℕ) : ZMod q) * Polynomial.X ^ (n - k) := by
  have hqB : q ≤ B96 := (lt_B96_of_lt14 hq14).1
  have hF_s := packFRec_sound q hq.pos hqB (n + 1)
  have hmu_l : LanesLt q (n + 1) (makeMu q (Nat.div TWO48 q) (Nat.add (Nat.div TWO48 q) 1)
      (packFRec q (Nat.add n 1)) n) := makeMu_lanes hq.pos hqB
  have hm_s := ceilSqrt_spec hn400
  have hvalid : CtxValid (mkCtx n q) :=
    ⟨hq, hq14, hn2, hn400, hm_s.1, hm_s.2.1, hm_s.2.2,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hF_s.1, hmu_l⟩
  have hf_eq : toPoly q (n + 1) (mkCtx n q).F =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((OMA.S_oeis_a224418.p k : ℕ) : ZMod q) * Polynomial.X ^ (n - k) := by
    change toPoly q (n + 1) (packFRec q (n + 1)) = _
    rw [hF_s.2]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [pNat_eq_p k (by omega), Nat.add_sub_cancel]
  exact ⟨hvalid, hf_eq⟩

private def checkRowCore (ctx : Ctx) (logn : Nat) (rs : List Nat) (rawV : Nat) : Bool :=
  match powModF20 ctx B96 ctx.q with
  | none => false
  | some h1 =>
    match buildPows ctx logn h1 [h1] with
    | none => false
    | some pows =>
      match applyPows ctx pows ctx.n none with
      | none => false
      | some hn =>
        if !(Nat.beq hn B96) then false
        else match prodDiffs ctx pows ctx.n rs 1 with
          | none => false
          | some gAll =>
            let V := unpackBaseQ ctx.q ctx.n rawV
            match mulModF ctx V gAll with
            | some res => Nat.beq res 1
            | none => false

private lemma checkRowCore_sound {ctx : Ctx} {logn : Nat} {rs : List Nat} {rawV : Nat}
    (hc : CtxValid ctx) (hlogn : ctx.n < 2 ^ (logn + 1))
    (h : checkRowCore ctx logn rs rawV = true) :
    (toPoly ctx.q (ctx.n + 1) ctx.F ∣ Polynomial.X ^ (ctx.q ^ ctx.n) - Polynomial.X) ∧
    IsCoprime (toPoly ctx.q (ctx.n + 1) ctx.F)
      (rs.map fun r => Polynomial.X ^ (ctx.q ^ (ctx.n / r)) - Polynomial.X).prod := by
  unfold checkRowCore at h
  have hq : ctx.q.Prime := hc.1
  have hq14 : ctx.q < 16384 := hc.2.1
  have hn2 : 2 ≤ ctx.n := hc.2.2.1
  have hqB : ctx.q ≤ B96 := (lt_B96_of_lt14 hq14).1
  cases hp1 : powModF20 ctx B96 ctx.q with
  | none => rw [hp1] at h; exact absurd h Bool.false_ne_true
  | some h1 =>
    rw [hp1] at h
    dsimp only at h
    have hX := lanesLt_X (n := ctx.n) hq.one_lt hn2
    have hone := lanesLt_one (n := ctx.n) hq.one_lt (by omega)
    have hp1_s := powModF20_sound hc (by omega : ctx.q < 2 ^ 20) hX.1 hp1
    have hh1_d : toPoly ctx.q (ctx.n + 1) ctx.F ∣
        toPoly ctx.q ctx.n h1 - Polynomial.X ^ (ctx.q ^ (2 ^ 0)) := by
      have hd := hp1_s.2
      rw [hX.2] at hd
      simpa [pow_zero, pow_one, neg_sub] using dvd_neg.mpr hd
    cases hbp : buildPows ctx logn h1 [h1] with
    | none => rw [hbp] at h; exact absurd h Bool.false_ne_true
    | some pows =>
      rw [hbp] at h
      dsimp only at h
      have hbp_init : ∀ (j : Nat) (hj : j < ([h1] : List Nat).length),
          LanesLt ctx.q ctx.n (([h1] : List Nat).reverse[j]'(by simpa using hj)) ∧
          toPoly ctx.q (ctx.n + 1) ctx.F ∣
            toPoly ctx.q ctx.n (([h1] : List Nat).reverse[j]'(by simpa using hj)) -
              Polynomial.X ^ (ctx.q ^ (2 ^ j)) := by
        intro j hj
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        exact ⟨hp1_s.1, hh1_d⟩
      have hbp_s := buildPows_sound hc logn h1 [h1] pows hp1_s.1 (by simp)
        (by simpa using hh1_d) hbp_init hbp
      have hn_lt_pows : ctx.n < 2 ^ pows.length := by
        rw [hbp_s.1]; simpa [add_comm 1 logn] using hlogn
      cases hap : applyPows ctx pows ctx.n none with
      | none => rw [hap] at h; exact absurd h Bool.false_ne_true
      | some hn_val =>
        rw [hap] at h
        dsimp only at h
        by_cases hhnX : Nat.beq hn_val B96 = true
        · rw [hhnX] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          have hhn_eq : hn_val = B96 := (nat_beq_true _ _).mp hhnX
          have hap_s := applyPows_sound hc pows 0 ctx.n 0 none hn_val hn_lt_pows rfl
            (by simpa using hbp_s.2) hap
          have hfull : toPoly ctx.q (ctx.n + 1) ctx.F ∣
              Polynomial.X ^ (ctx.q ^ ctx.n) - Polynomial.X := by
            have hd := hap_s.2
            rw [hhn_eq, hX.2] at hd
            simpa [pow_zero, mul_one, zero_add, neg_sub] using dvd_neg.mpr hd
          cases hpd : prodDiffs ctx pows ctx.n rs 1 with
          | none => rw [hpd] at h; exact absurd h Bool.false_ne_true
          | some gAll =>
            rw [hpd] at h
            dsimp only at h
            have hpd_s := prodDiffs_sound hc hn_lt_pows hbp_s.2 rs 1 gAll hone.1 hpd
            generalize hV_def : unpackBaseQ ctx.q ctx.n rawV = V at h
            have hV_l : LanesLt ctx.q ctx.n V := by rw [← hV_def]; exact unpackBaseQ_lanes ctx.q hq.pos hqB ctx.n rawV
            cases hmul : mulModF ctx V gAll with
            | none => rw [hmul] at h; exact absurd h Bool.false_ne_true
            | some res =>
              rw [hmul] at h
              dsimp only at h
              have hres1 : res = 1 := (nat_beq_true res 1).mp h
              subst hres1
              have hms := mulModF_sound hc hV_l hpd_s.1 hmul
              rw [hone.2] at hms hpd_s
              rw [one_mul] at hpd_s
              rcases hms.2 with ⟨u, hu⟩
              rcases hpd_s.2 with ⟨w, hw⟩
              refine ⟨hfull, ⟨-u - toPoly ctx.q ctx.n V * w, toPoly ctx.q ctx.n V, ?_⟩⟩
              have hprod_eq : (rs.map fun r => Polynomial.X ^ (ctx.q ^ (ctx.n / r)) - Polynomial.X).prod =
                  toPoly ctx.q ctx.n gAll + toPoly ctx.q (ctx.n + 1) ctx.F * w := by
                linear_combination hw
              rw [hprod_eq]
              linear_combination hu
        · rw [Bool.eq_false_iff.mpr hhnX] at h; exact absurd h Bool.false_ne_true

private def checkRow (n q : Nat) (rs : List Nat) (rawV : Nat) : Bool :=
  if !(isPrimeTrial q) then false
  else if !(Nat.ble 2 n && Nat.ble n 400 && Nat.ble q 16383 && Nat.ble (Nat.add q 1) (Nat.mul n n)) then false
  else if !(rs.all isPrimeTrial) then false
  else if !(Nat.beq (stripFactors n rs) 1) then false
  else checkRowCore (mkCtx n q) (log2Floor n) rs rawV

private lemma checkRow_sound {n q : Nat} {rs : List Nat} {rawV : Nat}
    (h : checkRow n q rs rawV = true) :
    q.Prime ∧ q < n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((OMA.S_oeis_a224418.p k : ℕ) : ZMod q) * Polynomial.X ^ (n - k)) := by
  unfold checkRow at h
  by_cases hqp : isPrimeTrial q = true
  · rw [hqp] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hq : q.Prime := isPrimeTrial_sound hqp
    by_cases hbounds : (Nat.ble 2 n && Nat.ble n 400 && Nat.ble q 16383 &&
        Nat.ble (Nat.add q 1) (Nat.mul n n)) = true
    · rw [hbounds] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hbounds
      rcases hbounds with ⟨⟨⟨hn2, hn400⟩, hq14⟩, hqsq⟩
      have hn2' : 2 ≤ n := (nat_ble_true 2 n).mp hn2
      have hn400' : n ≤ 400 := (nat_ble_true n 400).mp hn400
      have hq14' : q < 16384 := by have := (nat_ble_true q 16383).mp hq14; omega
      have hqsq' : q < n ^ 2 := by
        have := (nat_ble_true _ _).mp hqsq
        simp only [nat_add_eq, nat_mul_eq] at this
        rw [sq]; omega
      by_cases hvp : rs.all isPrimeTrial = true
      · rw [hvp] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hallP : ∀ r ∈ rs, r.Prime := fun r hr =>
          isPrimeTrial_sound (List.all_eq_true.mp hvp r hr)
        by_cases hstrip : Nat.beq (stripFactors n rs) 1 = true
        · rw [hstrip] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          have hstrip' : stripFactors n rs = 1 := (nat_beq_true _ 1).mp hstrip
          obtain ⟨hctx, hf_eq⟩ := mkCtx_valid hq hq14' hn2' hn400'
          have hcore := checkRowCore_sound hctx (log2Floor_spec hn400') h
          have hfull : toPoly q (n + 1) (mkCtx n q).F ∣ Polynomial.X ^ (q ^ n) - Polynomial.X := hcore.1
          have hcop_prod : IsCoprime (toPoly q (n + 1) (mkCtx n q).F)
              (rs.map fun r' => Polynomial.X ^ (q ^ (n / r')) - Polynomial.X).prod := hcore.2
          have hmon_deg := partitionPoly_monic_deg hq (by omega : 1 < n)
          refine ⟨hq, hqsq', ?_⟩
          apply OMA.R_oeis_a224418_R2.irreducible_of_frobenius_tests hq hmon_deg.1 hmon_deg.2 (by omega)
          · rwa [← hf_eq]
          · intro r hr hrn
            have hmem : r ∈ rs := mem_of_stripFactors_eq_one hr hrn hallP hstrip'
            have hdvd_prod : ((Polynomial.X : Polynomial (ZMod q)) ^ (q ^ (n / r)) - Polynomial.X) ∣
                (rs.map fun r' => (Polynomial.X : Polynomial (ZMod q)) ^ (q ^ (n / r')) - Polynomial.X).prod :=
              List.dvd_prod (List.mem_map.mpr ⟨r, hmem, rfl⟩)
            rcases hdvd_prod with ⟨t, ht⟩
            rw [← hf_eq]
            rcases hcop_prod with ⟨a, b, hab⟩
            refine ⟨a, b * t, ?_⟩
            rw [ht] at hab
            linear_combination hab
        · rw [Bool.eq_false_iff.mpr hstrip] at h; exact absurd h Bool.false_ne_true
      · rw [Bool.eq_false_iff.mpr hvp] at h; exact absurd h Bool.false_ne_true
    · rw [Bool.eq_false_iff.mpr hbounds] at h; exact absurd h Bool.false_ne_true
  · rw [Bool.eq_false_iff.mpr hqp] at h; exact absurd h Bool.false_ne_true

private def checkBatch : Nat → List (Nat × List Nat × Nat) → Bool
  | _, [] => true
  | n, (q, rs, rawV) :: rest =>
    if checkRow n q rs rawV then checkBatch (Nat.add n 1) rest else false

private lemma checkBatch_sound :
    ∀ lo (rows : List (Nat × List Nat × Nat)),
      checkBatch lo rows = true →
      ∀ n, lo ≤ n → n < lo + rows.length →
        ∃ q : ℕ, q.Prime ∧ q < n ^ 2 ∧
          Irreducible (∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((OMA.S_oeis_a224418.p k : ℕ) : ZMod q) * Polynomial.X ^ (n - k))
  | _, [], _, n, h1, h2 => by simp at h2; omega
  | lo, (q, rs, rawV) :: rest, h, n, h1, h2 => by
    unfold checkBatch at h
    by_cases hrow : checkRow lo q rs rawV = true
    · rw [hrow] at h
      by_cases heq : n = lo
      · subst heq
        exact ⟨q, checkRow_sound hrow⟩
      · simp only [List.length_cons] at h2
        exact checkBatch_sound (lo + 1) rest (by simpa [nat_add_eq] using h) n (by omega) (by omega)
    · rw [Bool.eq_false_iff.mpr hrow] at h
      exact absurd h Bool.false_ne_true

private def batch0 : List (Nat × List Nat × Nat) :=
[
  (3,[2],0x7),
  (2,[3],0x2),
  (11,[2],0x25df),
  (2,[5],0x9),
  (13,[2,3],0x2c7bc),
  (19,[7],0x4e0de51),
  (19,[2],0x3054a0099),
  (13,[3],0x213ec10e0),
  (29,[2,5],0x9b8e19d339a5),
  (73,[11],0x68372c1010089532d),
  (47,[2,3],0xe1ddaed3534d11ab),
  (19,[13],0x754ad0e2b9054b),
  (43,[2,7],0xdd2a1d93ee01a8cc575),
  (7,[3,5],0x1646473aae4),
  (59,[2],0xc539e2bf7fac026e7d614c3),
  (13,[17],0x1f86465070461a81),
  (29,[2,3],0x9188c7c1ea4111366f0257),
  (3,[19],0x26884263),
  (13,[2,5],0x1df65d47dcbd4734672),
  (179,[3,7],0x1c8ae2f7cf8847294b61d0a39207573d5f55c248),
  (29,[2,11],0x1a54bcd8156989ab759944f6392),
  (173,[23],0x45e46fa61625287f4ce44c58a3003d176eb6f0f898d),
  (19,[2,3],0x8f79a265ed6f12105bea5c70d),
  (3,[5],0x5e1c9fff2c),
  (163,[2,13],0x3b792ba7d8585ba85f1904619e0d607f2014098af2931f11),
  (23,[3],0x138e085646be0b558fdbe55f0476ab6),
  (3,[2,7],0x890d47a3b88),
  (101,[29],0x49591723649f93c28a3a1bafa06becb73f5233d4034fb715),
  (71,[2,3,5],0x144784c6e37385776786081ba4fadb892cac133063f63da),
  (131,[31],0x3f5c9d04b67f91fdc4865efad796b41ee835f071d3e60b3eac699c5),
  (977,[2],0x5aef89ced226692cd1b45e9dabf381f2f9e0f2b65cc0e8be9e011b7abe20d25643ff163a2f47a6b),
  (5,[3,11],0xe316aadc1b41342549e),
  (157,[2,17],0x2d5f5f90aaf1191155526abb64fc37236e71c9fe75259530bf99454d1b1adc),
  (43,[5,7],0x1adc75978a07b37afe63ab8d428a6bb6fe0796cff4dd65a3),
  (13,[2,3],0x20c01b60d8e4b09310f14e1a139f4c5434),
  (73,[37],0x10a75c7f4c0f41f533d692a2c89acfc27a1b249387b106d20295ab3cad),
  (2,[2,19],0xcc7aa52bd),
  (89,[3,13],0x1667597b2a4baf7ec75235600ff48ced9a4c5742c7e7d86186a007ccb7b44dea),
  (197,[2,5],0x7533e5b4ff108471871315c03da926704030c772820c9deccadfa5b095b8d2595508ac0957e3),
  (151,[41],0xb9cf2a5adf256c557a02f89c5578788dac9205ae9dcbb809473baf74a943110cdac0a2a1ee),
  (151,[2,3,7],0xd46f04cac538367f2aee307cc5730909688e245b227d35a955c244b6073ad2187cbcba30e92a),
  (313,[43],0x4a2db2dadf0b950f1b2e3b0a63ed2f98a6bc955207d0620ddc9a2fe37ef15dc475ddc66d40f271d932e4fb6cc),
  (3,[2,11],0x187bfa57d22fad0bf8),
  (13,[3,5],0x54c9e6b9d2e73f95bf12fe3b95af4783f46ff681f3),
  (31,[2,23],0x99d077858605397716d06fad41083f78d3ad291162ef46df5a2486a38),
  (23,[47],0x836def77bf852e604ae8e2d7490cb04772fcde5515cc29d302c2f),
  (97,[2,3],0x92eea045c774d5663210fafc9b8608f894c1a3d02ee2e5f6b29ecd8f85b5778b39e51c6000a602c),
  (173,[7],0x21df36ffcddc97668a05a01657f0d676d9862ba8bd243d4b01fe09fd3ea0194328ef10839018675fc995f4b2b71),
  (241,[2,5],0x641acc8055f469576495c79b59490d193866f2cf74db9b16235fbe9fca7a3cd69cc87a7400393718d439df4f11e3bfd5a4c),
  (181,[3,17],0x522d91eee17d809c8b09f2619b722c9b7ea963394e1c5d17f76221d0332e81e44c0b776af4cdceeed606cf331f86ff0),
  (109,[2,13],0x80e7356e1dee7fd0e9e70b02f927e2cf121e4adebf3d55eebff1100d20ba1ccfdc2686f3f881abc4bb970aeb),
  (487,[53],0x45df58418ad36339c984505d4ea699937606ce0d6f36ad464e4f5ceff51aeaa7b0a62e465f73fdfc664c657f792d1998b69ff8dcb07f2406eed90),
  (157,[2,3],0x28efb9588bfbd9f07b0f39c1021016a037162c0edb022001dafdbe3d5a2ee7fc4dbadf9612163bc0441b76d814dcf61bcc4),
  (17,[5,11],0x1331fd8ad4352de233341c9b9776ccedf1484c8c83f56e082b0573216),
  (29,[2,7],0x554ac7c2139dd005f9ec1e34c19330bf079401ca0c88e5984450062b51fc8106c863),
  (89,[3,19],0x16e364ebd2ca557efdd65dc654283559239670ff427904c010f47e4f3d25e503816c399f7d86fd87e1c1b41698f8a),
  (109,[2,29],0x38731a97117a0ce164b80538517596fdc83ffabc800c61ee46e269aad1a8b21e7a510cddf38394890773f1ea0ce8369f0a),
  (257,[59],0x33e414d18237b67dbc38b800993bcf7a17ed7d349c4147aadd1685098c2a58db2ca71b8b8537bd2fafc209c57fae05d1d432375bbcc96684797d98),
  (317,[2,3,5],0x18dd13fd279ba3d631b6b33c67383c0f56cd8b271e77bb5fb4fec9d4986571c299c623991d508b665a9f821fb9264dfeca25170105c7b1f4355437aff7c0f),
  (61,[61],0x172158f8b7ca030c536dd76f0569560b4a624a557042e0ad4541e300fb3d54507a69c5272f7506ba2c3cfaf6505),
  (131,[2,31],0x3eb1d68fbd319b342702bb5eee638d514dee0da56074e7700e66b12a149128721ee3a61d32386e83b70e276f85be2b5ad0b92cfe4d101),
  (461,[3,7],0x65a84b439014867c193cd64b0527775d4b5e468f9d3bc2897af81902a3c9692b390a3a69e4e65a735ea903427d1892707659c88cb4757a55e92468b526a80c4e6f76d4c576),
  (53,[2],0x53227e2aeadec399d516c3f541457d472ad8d692258da20542ecfe9774dd81d746812e9c02f366dc3fbc80fc7976),
  (13,[5,13],0x2f5253b93deaf34e0c57c32edf537a2dca5c00a7b1a0b6efe05769098d6f),
  (3,[2,3,11],0xe3899f10707923bc6de3a17e00),
  (313,[67],0xa1d74d445c1adcfb91c16ed196da406259bb7fe9b0dd803e108dd62a5fc5cb1c1c5a59af3c3fad5729f9289d3e497605455aab181dece31a757d72286d3954b17a6bb3c65f8),
  (2,[2,17],0x6d481fe6dd074a524),
  (1009,[3,23],0xaf0af5fd6a2e7e8e65d9ec53f6417b04cbd0609750019c585a00d106d7d5bb015bf353452f576501b3f52fbc350f504c5c02839b4c9d7192aa7e4ad21b53eb92d712da74e943e56b4699c53926821f9155af899194b9),
  (43,[2,5,7],0xc86b405e2db628bf177ae49f948a7cb4e73baff6abca62df8c673e0fb15bcffafae2b6421e7089b30e842cf6033f869),
  (409,[71],0x530f468c5ae335d654de51046afea4369799978713bccd02acca4075e65091702c87f7539e4e34459fc974c210ece655b96b2422d2ad2605f1726ee76aa57eccc65ceaa51133f6f54126f0a346),
  (281,[2,3],0x1d1e752f0283495ab1dcb055908f12e89e6d5370a6484525559ac55c1fe96f291916f8fe7c933dd1b5fc71b881eea9ce0a837d9fb9ad069be02f2b0348f40a7eee9191f37b58d011ac0),
  (29,[73],0x39e40efa7d7bdcd8bdea087b3bae946c56b2a3c59eb829a43b32ec8765f7e5fcb39963b2a446bd42e156c291d),
  (541,[2,37],0x4b0ae376b27a98cb8460388f919d1ac540758f9f6448c849df2af8484bf3be1895e1c476bcb250af83d91a7c2a1e7966c2e4d0e67409e256d45517c7797834b98d36b779fd1fefdae75053e3266f4583fc24b7ae),
  (239,[3,5],0xfad23a56f0dc8079ac143dc5f7905a8a622d9c6e6b85a08825687ac1a1766beaa83630eda32f3e988db098afecd7f77dcf5d30f244c52f1aabce3b9ce59571038d2fa73d2d092e8446e),
  (857,[2,19],0x80b010e39d2eab3ce04662b376bdc10fe0d9f3b2c2ecb7b232d69311b65dec1ebb32508588ef0cdc559364d6bbcef9be5a53a27ad2ac68df2fe20b92a995163e01cb7b20866c43a617393b39b5fccdf81fe27e643701dd77fa776fd45),
  (5,[7,11],0x52fb59cb7a9f146083700a18d921f64eff7209e94ac14),
  (179,[2,3,13],0x81ea256ca1d7408adae25c72356c67a83fad853964355144f4a208c74d2ec5359cc977da0b36076e5ca68e539c2d5b053dfddf4f93f37de4ded7969ad9dc41efc27e756b3d22feee9f),
  (61,[79],0xa9746f3d412b0c9ed1f1960ecb61d50c96d9cb695bc51920541b336555307d7331f4b87bcf7f22d536cda3df6ce268b8d57d41628ed551bc485fe),
  (199,[2,5],0x255837f9d2a49b96b8eaad4cfd16c81645c9bd029e90ec8143858fa4679cbe284c5bb4397773af3fbd81bb9288aac6f94fed62d2b109ad0e2d9bc5ce2e00e7854635a9b703b6f73ab811c9ba0),
  (853,[3],0xff0303047d091da82b9bdf0eeeac57f25c36288565156cfd7e63db5b98d0483f4ec019f43d9080d1154e5116bc0766bbbbcea9b63b1e266ba3f057d6a2d6623b8e42a89933d94427878b01a252e640e18611ddca266cbb46546d29316dc8b36bdd655),
  (23,[2,41],0x3a37456c41617487277e569ec1ff8ea7af2ad2e8650fe228cedecea229fa4e946e99ce5d7034b41438f8a0bd9c479),
  (919,[83],0x108f6cf0e395894f6376145e5775643483d1272ea672c1801fdb01c13716aac36c03dc9396a8e6ee512a5f4653c8b4f54232ec8c39edb7a29043a47084ad9b7248fb550aa70ecb402d8a4b6d86c752a8076266872ccc20b4003aa63ea788bd79464b4e86277e6),
  (1091,[2,3,7],0x2dbfe5e6154abf4522cb0c273cd953a68a47f41a2adf571b66f4e6e6730801bec0e9b01c97b3511d0c8d4a6a15e3ce674eadb9314e130a1010802be0c17f54811936220f1523d046fca3d14af4fa7c047a34b596b7645bb3a68f96a81497ebbf130cbbc5ab7648bd9f1d),
  (863,[5,17],0xccb0b3278c09bd6dc326426ab3258edfc66f557afac5f18bb7e6e436a0c9df1018516410cdca30e85847c4057795096da6fe01b7c8f878bce594f17f7d39e5943c14abf70300a1aac0530c4cc46ac1fef774fd4d382c28b0d45330b9e419d7dfef78406dea0833),
  (677,[2,43],0x184535c1aa45b4a21792ca8d13130eaeb55fb2162b94404c5b8003a2024726ad7d653a59766441058500d4ff4bd6c053acfc7f9ca8102ca54af14e21e7f740ce45c1f1b698a3965d8a3ef22ea1f1e7a5db07d501324ef6ce5609e4b05f5775bf36453ede9aa),
  (239,[3,29],0x1407710a3f0de50c6bb20ec2a576f7c8b9bfad99a623fcf8d690e750503466404710dd1f294e2cbd16c104c4c32ec6d9382b43995c09f0a4a2e030a174acbe54b9799731738e9fed7f8d1a54ca05d007bdc82ffed591),
  (43,[2,11],0x837d61e5f21c9c77b304032a8fec67f9fc770cd34b66b2c230a0bb879cab838f70aa285eb80ff0f52ecf260e9abcf15bbc6a287abe565dcf91e3a30),
  (1571,[89],0x5c1df7b5fb77c38dd8d2bc0577bfbd802ccc326280725eaf2355785f117d93cda98bcf989626657c41516f2d058fedb4a5ffeede11375d256db42eb4a81188890359cc20a00026960800c8127c60f70c6cc7587721044768ebc6cf99ee09b0136e5057b079bb14b40fabb25a86aa7df52ad911b57247),
  (853,[2,3,5],0xbc2bdda931babd2c48849ab7691eb697b2d6f28e51d77de41ae8a976ea54ce4cf462af4738623c5bdc7a33a640592a530ccb30c749e94689262c1eed20e3e50bf0e576a657ec0a7a0b28c71f0c6d0f9eba8f949299d8487492670933b7c3fb02561d4cc9ae83bc6f6d6aabecca2),
  (547,[7,13],0x99f325f85e5a2de5514f0c4733e35b0b00647144607f61149174d6bbf3d8162e7dd8a98bad13c1d48bbe9ea09719ded7d3bbbbd8710cf547e0870255e92b7eb4ff76a85fcd60e48ba5e477b9936d7e4759f04fe59601b858d3c44aff9a27f8409f924e9ee61570d),
  (509,[2,23],0x85b6cd99b93815e167e85505774d98c0da133255fac1c8e8f3aca04add8309cffddb310541d8d398a75ef2ba9a8c4df4636e28242257269b2c53d89d105e5a975a305abe1ace32c3136fb838f8d7503f5e30574bbafb72131c00f9a94d40c021c11ae014e6534a4),
  (179,[3,31],0x3dd94d17ae3b89360e86a8ecf51fe8fbfab8b556d2446e545a4b924a7451e055ce9cceb62f8f0c573d7de71e15162796a768d0d0a7f961cc7dfe014b818330481f5a9a6f2c62ac3aad0c5295bd28fe94102fbd44823319),
  (271,[2,47],0xc419ab97320149fd80410dcda608eff6b3666d5b29298976053157ad9be36cbf537dc5b56a25cc6f7f5a2ddcbb9fd8612e02bd13023b5d8858db9996fac6f0c287d60834b0ea33452e8e575a94f2096eb84196eb9c219af3a3eb9a3d5e40cf),
  (733,[5,19],0xb269c9e53f4d6ee923594da1bb7ca5d3fb3ace4f339525699359ccca722313d6feed9c3cbc00214b5490e94342b026a6fa80f571f2b5dbbcb8569e93359f10cdda0e08db26e6f96bdcda2dbdba9abbe271cb2f1d2852a66bf6d2d0afac0986b4566ad0d21f359b999b1292828ef91d242c),
  (1303,[2,3],0x944596838d8687d69c31090d4ba9212886691df4e370d6b0c9a6d7f06968d3e186368943e53d64070061e96c6a403a47cd33a2cc1f7b6e683b4d0f9cab7732ad20a095ee4797edd73a93cd8d887d1dc741dee06bdcf7c1e6113117c29c7b0f985c6ea5bcd33219f66a7a396db0732cc42dedf553344df5556d2ae383),
  (283,[97],0x2e8cdf8736b19a35b3fd284e7715a79c77ebe4e3664435136fe9d6122877ef57aa2b663cbe9b55ec60a808191faaf18a5456be0436485c09266b39f134431ec44c106aef7cc7a3a4f2196a02b148bab62b7fe0530bc5a92238f791b7bcb9e4ab4c19bd),
  (1091,[2,7],0xe0b1ad576f2b03e9b2d829220629a28960df817065bf313268ac0670d5328e4250a3df94edb624ae0b26087217083c6845a4c440675a0994a4bbc0537087718e7e9a462eed78218258c847971c8977f56123db67d30fce9af9c0fdb6a88d343ba5960b91dee834d3452373a7f6fb0b9a7fb9b23488bc4d7690c5486),
  (383,[3,11],0xd101dca80bbc3f775997b8d3be786329fd51f8c08a064463da9c8a71577699a98de3e791daf8edd57d2b02be19dd7e3f352e82bc34f5c736faaab4c9ae61673f5216f0f439a8f12d3bc67830f7dd7ed8a1ac1b958319dccf27e85767dbba19f5133781282012d00cf8e3),
  (151,[2,5],0xf29fdd0bbe01cf0294a9fbc5efa7329ab511c71d89541f2a4db42dd94634e047d12a312f4a314482405a0494245fa1f084eeb2ddc98f16c635a399daceb31b5c80da3bf8f6dda0a94e602d29d0c7b7fc9516e08f0f75d213f1a4)
]

private theorem batch0_ok : checkBatch 2 batch0 = true := by decide +kernel

private theorem batch0_len : batch0.length = 99 := rfl

private def batch1 : List (Nat × List Nat × Nat) :=
[
  (227,[101],0x4f8444ce55bf04fd65d28b0b159be459aff6caf79a4847487aaff4239a1365015b66b79a8fdc1c0ff9edd2b92c2573960877abcaf1234dca9bfdfc2bc163102a8407eeb5fab9cf9d34943ebb21c6278e38bd18c641337e16fb798d36e140fd4812ca25),
  (17,[2,3,17],0x1a79e5d58f2a22a93a3942578cca7d9dc203d64ad1265f58ead1905132cd8a5d657e5be8910ff9d8333f98f95a888844e3d1fdd5d),
  (293,[103],0xb045ae57e3c6d8f8800a15f4fd8bcd2ae0edd36a6caffaffffe21a40b5e53bb242a64490866f0d2f9a6d5d0060f69839786984aac63b2d0e1e1212d40df73382acb90f86407581b6a2eead3487da69b739ce36afc7dbae7b6c5fb3b316083dcd45eb080550865a6a6ba),
  (1093,[2,13],0x631d0410634468324d4694b612c66c03582cd29f94bdd8035289d399995fe50b53468e573b989fcf60825057527bb091b28a743a44ceaadbed39f1d682afffc071bbff8d1ab339f342ddea6e9238e72b93d47d5f5a91511c596cfdd7e6c923787a7bba532a20e386a65b7ef4450e96b6c1b1fbc3580ba7f5352ab7e08131d9b6944ed4),
  (877,[3,5,7],0xef8c5d5262c22370899688a5d9b0fe3aaef56ce8436256ef09f319805814d3bec683175532eff858e545bbf5ae36bcb16fbf81cad6982a0422c27925a0a7876dd276fd7669bbf6b7dbd6be4f2bce6a3c238bf644fbd36348d0bcb275c44c9f89c54f60539eff8188ac5edf2c792a31e897ab8ee12a9f848393e5338298eb8fba),
  (557,[2,53],0x6594ac4d0f2d721b5221259c139db7390e899c53189830605f5892fa659ecebae719905d1b0f50bb07ac0c746f73261238b554d7b7d9631a10e9197f2f5a7c4d74abb045da9ab7b7b898c427efb386189a98f1a615df8ac0929aea1c5151150d6c7590b83c975f01afe9d52f4b2c636a91e8d3ba16d028c370),
  (1627,[107],0xb5f6e448d54d99e8f3bc4a2076de16ee7f8e03d7459df2ca5feda8e3172f6074d517dcbfbee93cb374b845f9c8da382127af429caf642689237b908a02487ded222759c3c142a08b324e21462901685f2bea8fc1aaed2a0021d0910d6956b607e6551363b3405c325911bfa03d802808319b9887626446b789d7095bfb5e29313ef480917616e7ce60d14c1de1093),
  (487,[2,3],0x45251f96bc2705be95a7f515f2dea7b59ab7bb52836bafa96a5bbcb4c70ac5cdedc064f2396ebb5212ea8c916f3320479d18d4008abb912e8cbb8d1296e7f762664288cfa814b9139102fd96055d4299b0dc3ea18ffe927169cc45c12f558c169894ea8993a26789ffc63308c2b9247114c80106cc867ff87),
  (1217,[109],0x2a113b8a5cae493a7a12fda85bf1027fe9b0e2f971de210c5209e5fbd4bce40c0520eef359ec4f2cc20546b950e57daa60c861a55bad7c21d14d1e0f6f13f79a2125310b5a6d9f8afef60fa6bf04dda6a5c0b83270e0c35660863d04cbb05f155fe9c8c772edc2701f66a9ed6d2a4c308adb7b4eb6a9dd59a3cbdbb9361cdf479758469faf8af9fc01c1c7f),
  (2803,[2,5,11],0x9b98dbdec0c7d0c976e0d3d4a2590a9101f6da62b8c93559cb3649439a099b56d8394a1ca8bf027a5dd1d865fcbf2fc263d64a65f343d8c3214e83db1cffc59f173db3791b569490f39f36f71ba8c3618574996a746f0538f39d3830d2aba9875e83c96db1e14a87cfe88db05cab3be8262ed4636ef7dad21be6757bcd2079134d21da031cb8b553fdf16f279022ced1ae3d93ae7874a2ec772b71a077c),
  (2377,[3,37],0xec645c321766d5b9205dffa026350f57a51eb752ad41a2fe380cb60d77d118fbc2a1563126c181daf58946b58d413f278bf019c962d626cc59707f971c53aa77be19cee4aefc39397ad78ee239ba3b4a0ce522721c48b691df2e6551dbd65b2bcb411b360e0044774b9dc8723c02562d753add0ccac050a88d2cb92472fe45c16b08d1b0287da9034b6fc018ab59335d83b9c0456e576ccf82af73d),
  (397,[2,7],0x6f9dad48df7a062ebb58164e64cf47064537edd5bb7e40984b83a5c65dadf7732a9d02a56e056b9403a145132821d199de132b1862a2e3f0137c0b3a842ebfc6a640715273af811baa2a04f3c7bcbaaedeca14190285cbb0ef0d0bada3e12a02ad671e54622eabc81de1b337b68f9f3343cd3d53a0bc691f56),
  (5,[113],0x1aedf8e47c12e454c0505aa188a485b8591641aa5909423c2389a90e3917ee1652),
  (157,[2,3,19],0x1fb8a6095fe4c423c496e2df68567e99d2ea87f49f09d61710f1e55e485e1de99f90a49d6f9a8e4a5c663f54d98943c2de226071d3e2f63d8f4b916404e76c911023527fe31ec1369290da72db774380b1b54205c346c8dfc45a8bb9efc70f70b13e1f36e9b4c486),
  (109,[5,23],0x8072814f0ff240cd492b63515aaccd277ede518d796f6cfc192914389a75171ffeb3b5dd2407291dbfc30f87d2cabd60d74ebf4ea90092dc2b85fce80c39b5285d2e1de9fbf87c49a6174e7dbd564adc76da0a2d9a9eef7d0e26e7999480665e27),
  (463,[2,29],0x1b0482d407b5ba3e72a9957fe6768716fe1c9551af5b2b8bbeaa50c6f0641499bab6ece20357bc448be80ad9ee4576cb80f257e4a10e1ff679eeade0b3399be555733374117c3a3fb9b61999d27fe78658fbe581545ae1817463521958a8903eb2b4b590956502e7ab5c05de09d304883ca64bcf3142d1ddda6f2730131123823),
  (461,[3,13],0x2bee10f2e2fdd16ef29ec20af64f9587aa92f614b2bef5e7d31fa1c8d8b1b5426a11919ec8f1ccb995b7c6f4ef2c2840c9e02894bb763c65223d25c2845e852fc0123e0b23a24245cd0c50a6fefa6da9635a1bdfabf10b4f8013e41781fe28f8a293349d83bed69c221dc2076e83f156e88a60d3af734334c40eedf5a96bb38790e),
  (29,[2,59],0x2006e7af5f21284caf3134c034f26955b60288a315d2ebd95676c08955ea0485e88b10be8ecfb4068c0f49ceee78805a3dcddad05731136a3bd6e63c35690032823623fedb23ba34),
  (521,[7,17],0x1e63b9bce37d3c04d9d4fe7f16062954564204b9dad1cb346f3878612eba66ad66a1b2358c49360906e4d1419b1457d85b7f3ba998aa9f0faca31581f9c1e81aca00c2a6f250fec955666f662d951d3efd0e0d03beeb44748b9180f25e699199e7a637ef0252217ef654ea24adbd3be844f6d7c17ac4e9a115e79792d2fb741d1777db428b3eb),
  (167,[2,3,5],0x173aa887b5e83cd2550d9bcd7abda6b82b4acb4d7a5f5609c98f9ac775253b9b76bd7b0e4ccb34b8be768123fac6866d7c50d4a04faa5f2488cd18cb2902d92b12eef03725e97bee0321627410bf41b379ff4c0e07abd58fe38f3d8a188a5e66f245dbc6766b9a5abec83a2333d16a),
  (2851,[11],0x6ff29186957bdce814eefbdb9ce67cd1d74ff4ba4acd07b1240d213940b7d7e8ffebe2c300a4fa2d5a1555d10db085764e6a84e8dd60d6ee5d73c7185ce538fe37c44a7f434313b6d3ce85884eb4a7a4c81887622059950f85b06a68f85cbc763c33e7c73e1d84d0fa47dd0c35fedce35d5dba71f871c44d39a8f9e1b535aececb91be5d6f3419e33f6576ac750463182804e7269c9d565285a3d33fd74517df2df0506857a0ef5b80eec61aacf),
  (661,[2,61],0x63426d7b980616fc26533dda85549e1b3f723d8d8ce2deda9807033c7a343987567a1ac1e6a3b973d0c837284e1543eb4a23d98ccccc5c590178c012aeead41e0c8eabc1340c92b4c8a8bc5abb50734e6e074a1d55864e8593df8cbceab5ced2bd7808d76bd6106827075900da2109f2b9ee6e12a3e6d1176e329d7ef2bd8388bb6e115e280ba2222c41e1a63e0dac),
  (277,[3,41],0x41afb445f0a307da374d35630e858adc624262a1497f671b2b8739a6450f07b1226174cc591cb675eda576d5729150e39514437a374f8d40b73e9b80ecd0d60df75e6027489be719ce7f327bf5d5ca8e2213f56a5bf583086bc1fc90a96a42b8d8da29f04fb8adfc8916adc12dfa9fa08a0a85107acecc29dc4aef539),
  (131,[2,31],0x1646c3d15470a90eb39d1d2e0682efb4aa08966d59b69df7d429f4e1b8ffcd281a9e6092b500e733955dd30dcc886cfa31d860d4c15af5670d4d2a9cef0682b72a7cff1212a5f6bca9c30bf3fc4ffb737c321ba4dd5465232ebe5c01f0e70a54d3de01d27667e6b546cecb5a51),
  (2003,[5],0x4b6ab885fa28535ffda7786ecbcc511ecb24a6ce4ab56af9d34d7044e9f4824b64e52b10f8e840c925ccc92de971656c52a80cf9675879a49632fdb3fa0acee2c83e497e8da0d23c06655418325227d737f16e2c1ee55f6601ee236d5ba9c4dde809418f32144dafa77d0d7f8b732a7b2c3f122fc822ad927390e88c1e59fd5c584e0dfe84de645b52ddbf04d0d160ceeac36c463722b786a724453439125fd1077a0b01c93b70c730cd9cc),
  (1087,[2,3,7],0x342b96954200a49e80039f753c758f2c7cc0fb4344db474693a8aa7fe3fa7e05bd9a3723d96f21f7d9c297a91a972075876e1ed5dea159ae6b1ca0981148d859f7adc46e21d02d9a7be199f09064df7ef87994408902fd2be8360f570cf7cc43de7a5c4d803046667bc968bd61d96857191d2976e16fa5efb3be3ff743cca80d0fe50e1f99f042088645a118bcfa4cabd9fc1fbb8ab948180212d0689f3a5c),
  (3833,[127],0x3070b2b53fa03b1984b6dfc21165a86cc3404ccf6362d378482b269d6c8cb775d7e129ee263ec51de641a627df474cddd2090b40738c598d09e45be31cb05906046ce32ebe44c9c9fb85837042bbd1b64e4cf7dfd36bca0fb665cfe719c8443085490c03cc9625ac7d8d19aeb2d6386413564d3290c7ca7051c894d636993a49e3e4faed864cdaf889586a29826a90cbaca58a34dfe260f51d28b706f089331340945c3c0c985c306cf52f8f91a3414c54582dc0018b4bf62a5031b642),
  (1097,[2],0x628b8b5358afd15725d99b86acc004a2df0a23b9f023d887643841035cfac5d75bf1ec71615fb256f364c875f5454da1b44c401e83635d5027916ab384a648b4c116256afcb7da2b21b002754d1b6e1365bc48a66ef3750eec8e550bcbd66bcd60c13faf4b16ce295ad860aa9bdd4193e474f26e7493e26949098b918455b08a83979d4ef8410ddb64d68273f92ba61b2929ece983ae6bca5f4aa4455ad965662b4),
  (199,[3,43],0x2169598a3d37f3828a1ada5c4931daa1ba7dfdb72d919554a8239e7555aa2ccc59dc2dc856fa3bd846e67804bbfa8156d29c61e735aa017086f42ba8c167c45c4032fe64fd9e10a49b7776be58a7ed6a6a14ecb3aeb7fda62ff0b3bd5819bf4fc1967a8098710642bdcc1057df55c89632712e50f2f90d561abd265),
  (1429,[2,5,13],0x4e96ffe7a5f9423f3d5d7a4a601d011424fb91e3cf246085f467cb9a21aa540f87272a6150ba67864d2864a5f2865e0d4a3fb709bd601c9675f468cc311bb4ebe64598352f30a89bce91b51caa9aa3b662bace96d4f2367ce43409d5ee5575730b1fb7bc8c5c2ba1cdf46d9c00921c90918c00037b294e7e4d4bb49e9541469d768b01976d45b97822a5feb1a3a0d9673234cbd1edd1dcfc7f03edbcd39daf34bff6a1d5a3cf95c948a42),
  (743,[131],0x16e62b52ab0522aaed4ea36d684ea3543b7f1928fd74fe74bc33dad52e1c7d70c7d48d3281689acf41f28b4a540458340108d9f2cfb1a8fd1d2beb59b9fc5f5b7483e933c66895f8512326ba87c901f0c1b1f3cb1ab4317a1859e9254a942af932c06f22d4a08bf8494dab5219b531ee764b012be6c3705952c42fd97af4d9f283910d224c1509303dc193af6aafaa97ff5d2a4241ed64b37b5ddfa5a),
  (3833,[2,3,11],0x3e9662f3b589660c1f5662d2e364d01a7c433b318bd7840b597d1649575e7bcfe38487aeea51615f5a2863c6d4ab51de75a96cf7704e265ad6efb2e28db65a18747d13d2c63faf611c288365ce80f6436dd8572b003d0185400bdbb90ce0c48af9b05a9cb4bd02b136e9e17f9c7b65ab95e32cb4a4db1c8d2e1343b7570086b65d37addc7cc5663b5c6314d4fad35276fe782b7edd5343471a573e5f7f14c0684b2ecd8167af07b64a9a8fe84b9c4339222a660927b2d0d9e198c7c8800146a01f1725c78),
  (557,[7,19],0x183b565a32aa1413fea6f1dc19073aca20d62ab110ae17c38c8d9bca1f93450476914c4049737ba9f076aee563d4174b4f33c82581cec26f5d53d4c2c40e7abde82a8cd732e778b819f68f60b4a545e4ead05132d6aeb6bbe5ef27b8116a5b39e5d7f3cc070d8df5c1db194a79b4c8494105e3a0e7b78c700f121da87191e35555c198c916ef62a6bfecd6bd2dd382c9aea012ce867941a0),
  (97,[2,67],0x85a634d293be015f4988b3cd273000e52e092c73de1c19d0b3dcafc0eb5af39ec8280521909b40dc012ebaccbf144407ff34fcf965ec68279eb0bc8f7b7d087cba2c0f83a92b5e07a6e745e7caee1f9d4696cb04a9919605b48879e06b617bf9e92734cbf9521645405aa76b163e8),
  (23,[3,5],0x1c368580b638d3381ba0198a909277be4019a31486ccbfeb546d160dc11f231d364b04ceacc0fc132b3dd951eec58d15b9f427eb0223228cfb43c6557eff9a9bf2958fcf23f67785df78b29c7),
  (977,[2,17],0x40525bfab06461ef5901b148716a7b1fdbb8b82b9ea4225da5bc80f9bde0844313fdbebc88ed1b33ed1534b2e7662c2b2b5169cc8c7720631cb4887937b9cd1d8180d446867e47c2ae749c9f7054ef1b4cb329f10b2da75b2862278f9522974d94f2ce83b449ef4e70f656efa0ec03d1404fe595d64a634dcc9d99a73b88109ffb18a1437ba2571d859ba419e43786f0acdaa42356aaeef8702bb0ecdf5383beebd7316699bfcf8650),
  (643,[137],0xa5c9ab3cfc25b86b7022bfd28ce6ba7481839417d66c55f839d76ccd0521c4dff2cec7e04aa5f8caad5c1316cba8d94701ebb7baf4b762707e6e8dc9509246995ccf2469c3ca69068321fe8fae652e35c37b82608cb126ff62aff201fe9b965b4a4beb811750ac6b1e0e4d6c76d87d12beefc69e46fc2bb49125a7acca3228e8365c5b8422184200f8e5c9cf7ba770acfab98447ea37cef006dcef7bd17a07a),
  (757,[2,3,23],0xaf80afc555cd091c0dd7414da019046c3ca3a3fbe5afcb53224e7f2ef53693216d13ff0643c95ea18d9905e682aca63a2c2b7f5b333da9635eab7260bcbb00f2e8933658e7cc79ee49b3f0f4ab9b4e5e84b62fea52f436f73a31876bdff32479f6ac1375fcf79822cdcbad8288f54a06c753bfa17dbf71c84650cb85c13d700d4ad7f0f7459185d238acdfdacb5e3b8e1f3adb781eff7d7f835ab11e115ea5faff1c9bdf1e),
  (43,[139],0x1f103e4201350f0f110ac9415b23f162ebe9c8ea5f86c420af33d2cfae947aa93bc6a51cc0896f8902da85ceeca8faac67e21b590ac3e9f5c933bbc84a4f6e6a437988e8cdc22a69274175248c5c2cccf3ea5bd2be448946131cc7f4a0385),
  (23,[2,5,7],0xf95d26a7ed173fa0b271227c124add95b50b0dfb8d5d9339b7ff0ee2844272559028549f105fc9da05e25ca3e2189f1904c8c3df593726b447235c5b3c802c2d0482af9e93af2263164a897e5e8202),
  (1759,[3,47],0x62d389f93963637076076297d16b8b6720989491938d568835a06d82a6c2fd90b57b236e05eb2e03a5341213f77bd81b45865e4c521369b10bcf9972d07b9e4200f531e8135b96db8eddb60ef422f6531d6315c8e3b12828fd594da83c80b5d39b961d58bf7c6e51c431e21744229baca05cd9a13775d9c83371f6dcfdb99fe6f38c257f715bf3319adc267ee31a4f404c105bbfc326aa78398ed3535b152dd09c5e508a815a2773ce3b4f2a3f92e76b75dd53fcabcaf265b2aeea51502f),
  (541,[2,71],0x2bb47e69cff138ca7a90a36bac45e86fb4971daf82e599f7219e70678ac683b6762897c7a838b1bdf1b09db93c0eee5bb31de2eccb616352a8ef80ce0ddde5ddc1edadba63db4a41c0ba1ba0040ea761445a8b3f6499164e8ce41ca4ff7b86daeeaf1a6f7939538cd24c17dd0fbd3e6d2ea499e366d27e78d45467e390fec0ae7505a7032ed05b9410dfed29f96d8456bcb64a4ebe5b833f4d5fa4b4067500aed8),
  (499,[11,13],0xc54b963ee24556641ce7422346b873180a0402a5febc3f5a3c89f8fe3a1b88542259366393b741746828dbb6a94da44d93b3e94d8d3e3075f130dbd6dcb85b1fe118d908b9e02482407576e0cb03f14e277377241fb0da0d5dcc7a64c856e2bf3672ea2af7ff7d9c71c35112aac90dec0b694f48023162a19f48c34974a6e622a52fba04c0d801428db8b56a7c69cb9b6fc12e0f6285636bccd99c6a19778c6a),
  (127,[2,3],0x3d386537ea302b096ea8181628e09f84e490e53866442baec3c76b4760fb15e840a5874640a7fa5d348a85900ed218316c6b572f88f9bd671b264234b5504f7412915f704582ccb691404a90ef5d19f957a076510e7f8bf8b3ec105c5c0f4b72eab92855a0b733ce041b572bef40e36768d91f6f69b48ebce3004793502),
  (367,[5,29],0x23391909490d884253cbb7bd740ab1691bc3288662b9eb82d42b649733beab78b158c5a7be417d55c970cae6c557f1a5254a2887eb57f6c3043d6dd89ecbc38b2fef6c3efbfddd77df97365a7e67dcd5043ea6ae86cfe42561fe0aa82a3fcef5b1ad8aec2159c017f45d848f3b0d358f1661cc15e2cbe44c2da0661e929c5be18ae728fd318d631221c24bb1a193f951a131b1f987219239181d9),
  (307,[2,73],0x2339f1bb2dac3715cdf3940c31bb9e58e1c83805ab445913363eea8739ac8cc2b836198ce2d4ffcd8a95af7b04f0504def793bf129e384be1409bdef30fb4dc7a0eb1056a91878c8003a83222e92f32bcd01950dcff4dd8550f9193ebb502e8371b385ed2cafe3ce72ad8e3913962fd41cdf75173c08f781062b10c077cf9a8944fb9539a0bb05fc1c94235156f062c0b54c727c38a35d),
  (751,[3,7],0x926ea91d5e143e631e6a81339c00323f9cef5cde53396a70111271918f8d0a3ea43f4da8d6446fd5591a807fae7b7c6b4a99cd774513c6a85cbe2479caa0d97daaa903898e1b0b82379db78d5fec64943a27ed1bbf6a86abac0cc4856f140d52e50388a659e8d4f11d0f9c149985751da9ab31414af2e44377740d1ff161a699a7165a17456da54ae06a45de44d04a85e5eead19f4bc703059063e12dc7f590b6e442c2ca303b9750327dfdc5a75695),
  (797,[2,37],0x2f6c539ca5f08b2ab36a638656ed2f65bc14ea1f5555b890b9c57db8e3045b6efc9b1af70413df74ac2676bdf5288bf76f2b27f3eb7fbd1c4ea4f1733896bded27feee0859195ee605f6570a974be577d50b7c87cd1fd8fae29d73f17ebcf4617a337736fef0de5cc8d1ac274f9f594c1281bf77bcfc1bca1edafd832433f9886a96151a0a946aa413a0f611808e3a50ac1a57deb002943359e82e87e9dba7dd1e153ad328a50c90eb4357e4169e2cdf55667),
  (71,[149],0xae5ecba591ed2e24f204e46c2d0f37136a8c23dd9d6b3516e447cfd8f6c54c3ffeac2a136bf18b3c665986f299f2a3e2c3d52f3e72d459ee737a8008c8d29af8c26407bfffcd05c09b99b46e003eb01ecfa4c95f150a6d36b9119e75c14d99ffe6befbcd972ac592cf7cbac3c666159e80eb6),
  (1429,[2,3,5],0x74b5ffbfad70a1f6f409679df518a7aa671837536c968eacd6f7abb7b9d8c93976e6765d03873d53523d94c63c6814dcdd0e11bfb832507bcb320ca2dd2d8a4c0ec999b4826251b29cc3cebfc4a9c2484428a1ce671b32ac7af92b4225385b7a6a3d54716eddf54b6d5b74bffeeafc3a1ae4f2e2501f0bbc1f9497814868c4fa2e3040b37134cefba8be5d172de345432195d470fab39fba3e3af6d03fd8ea5c36ef34c7dcad29abbec546d2651ad044480cb06a3b69e9ae3e07bc44fcbc8eb8e92ac8e5a),
  (353,[151],0x30d994a093087273678d144078f9c22fb94a4522e97887e3c59c649d12a08760c465e5eead92574dfb01226ed344c1169e478e5bb024a8ac938571ba32270e70a023ad75d05b5b76aed44b45d58f223412446e4ec3d9c8518ed8a39efb10d9a62070a51065943fcffb08b2057f81d1ff385bcc0b433aa1b47387ffd92f79191987bc16a431e8b2d6ada44e97d71603add5a50ca6fa0421b029af17e269a5bb5),
  (1283,[2,19],0x12cb6c5c44d4711f0467912515fdd8576f1c522d47ea40445fb0fa83461d9426cb3eedbe515444affad133da13022218f67fd6aa2a4f71169d795a5b1c5b2fc1c98d31f3cccc396d684d61180758a31182fbee6ce9fec8fa0bde45447037d1c8bac70ba4fc034e2ea0aa6f035f3ffea13573ea2d26aad367653dbea61d3b7415819d0140b078d6d232245d67e6b15550ced204d3c565d320b6076ee7a3bd5b6fad69bbcef0ebe91a517f8f3ff35c2018c17bdc640c282d044c1de9c9d51edc2c97c658169),
  (1993,[3,17],0xb220c86c06cd4c814aadfe2981128345130017113c548172ab9197f8ff057db6c4e5cf59ece60cdbbe5ed7a82162d64326e239cd6ea38ed424479d55595d86d99dfdd0fa01bbc9a7d3e968699ac106197c25d0f42cd1e99545bf4a5187038037e1069c241305fcdcaacd895ee4072b718c652509d46dc0429250bfc6735628f75362ccce0df542d5e6cb6c538495e425e930f02ea2fded62b23805492d56649fac76524ca907a1900bba9918ca076f6ebd0bcd96457a06fa74920b69979feb3c33ce315228d65409216e2f385f648364ea),
  (683,[2,7,11],0x5912b3bfaee5bad3fb4cec94f1253e4a8f79135244149d7a6d49993ce83887161895aa8fd825c0cb31a30ee55c86be6bdedaed5401f09b7a2a8cefa88a256e4af2263dd055054d3d48936eb680a85d34dcc673b5d1110d6aba6d067c5eca1ff9f37b1c5d4fe3ae2346be9927aca8865dffe58ca3172274e8b8b1333dd7b2c9a5eca7aa7e8d3a3fe6703b1181255d1a25717c5988e822504efd108751ca81620ef7ea2380cd09993c358adc1741c6fb90863872cfda),
  (251,[5,31],0x1bdf93fc5d508552ecfb1d1adfa0fb2f662d370e89f27161c2d23cab8489d0a16ad3066c9d5378d583b720ab329c1d25229065cba84844316e275462e6535019bf78ece29918fd84bf60dc5b71e56d3f7536a7bf8b044e87fd489038ee212da8ed2bc6cec07f23f4a9576590532798f237d0f1e25894e3d23f5d758aed03f3f6658830e38ad7fa7765761c8feeff8c6e33224638ed98c1689082),
  (167,[2,3,13],0xe0698185c5ea815e4665f9769fd1e035b6e6dd25c391f0f4842524ad66ae0a0e056bc9a6bde3df0349120b874c8a7113284d45d06c5442f4a15405bb55a19b0be6305eae7b0176a65514a98851e2f0b5aae285afa34d4ae93a69d33846f4551b829679a2916574341a13a8f1e1f9b1509d213ac2e78f737eed79702f0ec0ea38232dfd8b49916121fa484bcb9281ca87),
  (1201,[157],0x3a7d81270e44ea8127855265773245474296e04938b3a58457c407bfd47ee5d3ebb6694254f37a045c3489d6826421046227715b9a397986ab36fb42c74bb5c49e5ae6a86a1cb0983c8d898fe790ee95803c4d158dec90226ddb290d59de0e4561f8244df44fabb3a488672f77e0bd5490cfcc51738f4f0c414adb855c27fb1701b5bf15bd6581d0d77ef890ea6b902576f10e94d471220566c5b900227b92b2e5f72d48abc077ee7433ee5e71370981e59c3406cb6b9c346e2e7710078b69c42e962162ed15678e2),
  (349,[2,79],0x2d927b68b49992e3835e717276516845d347d0753ba281c24fbb1551930874ff05c1ec66cdeb5d5e1b5df1822cd9b04757e762dc1b1953215535e3b2a182d3292d645de7970497d326edd8d0eb488ac53d653a05f5bc7e77498da41941bd010e8ec42253d9e7743047fa5883f168e10af22d75340ece99dc965ec0c10bcc1192c2a3172e063a7859823b193122fb0b4d85bac098ed336a2176c6f0ec9e4970233e4227119b6514),
  (1451,[3,53],0x5e599197d85723ae552f89552658bfee20485805ef56d111eba0a426cf8e94ddbb95bc979f77eb978db859d55d9887c479feced8ad0663d42a57a68fbff257d7a181c9262c6ca863bbf2aa91f40f3e449c8b389d75a31e6d30c2a0e618fa832c24d3694fd12bae22f3093f8df53ac905c77b69cc8175b81f8f8ad72a8a726f860cc5d03fffb2b29dc6017b85ea7400423f702838a4ccfa379b4a8d3ac160f16bb434cacf4ad92048a622602e8af296762517a1790dd18b2f954a9d371eaca8070bf198a0f6452dd77d714cb4d6fc13827),
  (101,[2,5],0x22454e7cd84cfe70680480d5e19819e1ee689d309d813450110fe325c5f062287ddf11645409235ddb721c12b008072e2c90593e37f77c6664a98f976c36195e011625203a8966e56931e80bc642a11fbf43d6840985544698d5bbd8d2d027babaece0cfae49bb851ed8cc0e58029303008e3ba984afa276c3e045916625df84eb0846932fc)
]

private theorem batch1_ok : checkBatch 101 batch1 = true := by decide +kernel

private theorem batch1_len : batch1.length = 60 := rfl

private def batch2 : List (Nat × List Nat × Nat) :=
[
  (881,[7,23],0x2873ef23ac763bda7eb442edb14f47fbcd61f73001968b6b84b6ad55183ba57849ac226d0190776fdb8f614d5bb3289aed2f0bf88ea88f61fa9483e785c08fec0e634dafbae2b593dd903428273a573b53165dd59183f6994425e59b63a05b8270f2f7a35d8baa5d3f9a79045b08f77042d8975d20765d376961354545cadd686c99026c72825aa05d789e1863e93cee06dd4a39078d4286e1f4329c07053ef22da1d738163be6c04f0151c79e201c82abd1910884facb6f4a0d474623eabaea9d60deffb6),
  (503,[2,3],0x324b47cdb7c1c1a36aaf25eb15690888a4fda73a8eef6091cb8c3e03fe9313a854753cae39cf107ff8988020643ff28063e4e0fe1e970c2fc466ba229d9ed37a12768c5571b4fa16ab86cf4758bdbd4eb80d73a2382c697f5fd03713b5b3349f990ba9c6a571da832ed7b8227bee9bf26cd46539093cace614a5861a2ebf54943e4fea76404f92be6a566b640757447b5f5d1842d639ebf4fd2e154bd84b376209011faa798dc6e12af35f9b7c5673129eca248b0be0),
  (191,[163],0x1d2220ff0333f4a453cfb5349404ecb66284c008b7da71ab1960a3c6090db0e18937ca50d8a3558c19d67866d9cc0bb9fea878b9e3a74e0407206f28b53f4ea6bc4016ed3370ea43085fee060dda9a015dc68105a70b9f1e8a5ba6da8ccc875759d2dd8ce982fea3a6ab4558de8b8f216073531adc69c3a98e4f8c4fc2b47c1aced1d0f176ce82b1a18ffc9aad3cef3555423d5c3c0b27a418ba1),
  (29,[2,41],0x146ac26be70f74d4fe7c0622f2c28a098097cb6b3f8bd68e158d9c423f491f4c970b16e4c796d97da9a6ab36dfeb798336da2b07b0dcdd3a95beb174bfbe6ff7c631f589a738cb2d7784464882a768fd4df8e96d6cdfa7175ee9ea8fca62f6e0425e3066),
  (131,[3,5,11],0x2c5804b896102b0529317ee60ae7c20ff273f1b1718d192a06a9a8d6a8b4e62f169d71c16a0d2d08855947340f3cd582ce2ef3436c4528ecf4fac80a6b791fef5fb187030a85d30f9116a85ff25f51355994dd217f10321517703491c36874b47684a3cef676c65357261a1f65ea8611ec6549b86692e675736e77374fa507e359e796c758d738461ae327835c0c4842e2),
  (2,[2,83],0x66ad0f8292a0721f94c088dbaf15ca66335810c48),
  (3329,[167],0xaeb684083fc2d986b4939fa5f5643a3e41e1e1f77c7288d80bea6fe0191f0e49c3765051e7e829a667913729401f79ca683443c65bdff498704a5165cf12d00cefc4383491e548b28c71d3b08d62c5dbc2521fed3864940ab2a8d56cefcc574f6274aecdd552aeb3cd2a2cf896d9cfd092f52dba0372e63c4815d535b7dfbf92134a18c51579afc059a6d19c218e8f294b3a092c59d4aa0af8b10192ca7ca3fd096d69a134cebddb2abcfab91aed6cbc9fc6cf1e226d8b848c101772c47a24adfc6819d51386394b8f631f49a57a7ac4817aa601415c67c71747e8d25e3041f3c95f3bc8628f1690362df4e1406c1e179c24fb0d),
  (1879,[2,3,7],0x3d628e506b493d31104f50aef2761b291089949ff133b974d59a0b992bd239a5105ee13aca93f03565ee813c05dffc3a9143368eb7ecf2a72b0fc4279f28d6f9a52ee53c8fd54e272ef7d7cca61254afee88f21100017d87486729235109f7204bdec68080281f7dd7cea97ced9e099507ad147712449d0036e9f9f510df0a37c46db1b3ec9852e12a2537c46923a24ca3df467e5439e0426336175a1892764773b83bc4c7969e0ee7352843e337314cd2a49da0f1a214fac80b5b11931e78144760a090450a13c25f9d6240d6b31bf1f5826079a9542564f09d67e7428e8f576b3e6ffbe),
  (97,[13],0x38698aa177e00659e9ff85683d1efb0c33a72deb818e5cc5b513d19a5daf0c6eece4619177185b2788858f37c9c987ec640369b6a6e9a0c31731bdb71acd2f8cd256bbdb0e214cd46a35c1e3e178778f4ce227f119247954c14776f4d221a9f9768b7847f1d94cd480de63ea3d8d17de8c85025fbff494de3dbf80cc743263b09f3efa8d2613a6338ad4dbf),
  (397,[2,5,17],0x2c188df6c2ed7de9d84be27fa2b4f687a6a247881ccec7604f1e18d03c0659e9a28f38a62acda2dd78b666afd79063646d9c00a10e3fdbe5c82d4b0a06f708017e0cc63cb0842b53bf44ce0ccfece4e268338b124ce6641bc29cc4966311ee44331ec40d61d55f959effc882d868659cfd6928caa0cd95bb12782882f8559062f539abbca236c36244e2894979cf02f8180ac353448896a22ed89fc4f5c11fe16cc82adfe7bc5eb4dd1111c3b976b14e6bb5bdd21fca2b1),
  (1543,[3,19],0x37bf487a2c132ac91f7b1fa3bfa84ef3fe9d8c9d8eca709ed7ad703007f65c0c46df8b00230456ae2858a682a480f508e0975da66acede216fc5ac9b5d8e312f789f4c8d6c89ea25249fad11653c2e7904e1faae0a612c0262adf39bbb9c485bdba791d66e65ee83fa90117841a412ff81a8513f23184505782ec9d02df5893556ff4689a972d36990444416560ab7207e9872a325f61002630ca741d31adcdaef18f748e4771f2c6b1ad37d839382e5abd3fa3af8a4b3f5999bbaa26ee90137f3b13bd589ca2bc1a7628710d0e9693a9921a4c1e0cdfc07da396ffedb25cf9689683),
  (487,[2,43],0xaeb611b10763e4c827608ba4b5e13609db1780ee4a881f8e867cb364c17cdeae752d8c42a76564aa79fa5d3568ed68579340682ff01d7c4f08c238af205d331105724b382310f2f93009db225557d053c37670133f32750d493c97fa0a7f3bf2be8082e292b28226f65e85eb48b84edef0434c9f54efb34ddcfa455bfa68d4a41fc8b8a1605f778b24dc950a8e3277869ad53879b5bb293410fe9bc7079bef24fbf435d1b17fa4bcc07bb94a61cdf4220f5912daedd4a7fd080a1957fd9dc460),
  (1999,[173],0x15f67f4720c3c2471ba393033d76c98e54d20707e444bdde895506a13930a11bb74abebe2f01cfba4335743b873762cec90c5346c56d7634844840f2a3e8a0c5ab359ff1f5d4e790150d54bc1b5d69934cacd515383b9eaae6036392e5a925b55410754341ad088f66627a4e8b37db7e9e558f9f09f72f120cfea93d4d233709bec320ec8e912bcca46776f0331578a8b23400921e1fcc01ab505d4cec65802aff91902284287396c881c7523a84a5c85e625343c0d13923a9c037729df3ce5ac7ba6635ff60a7c5cb4ce1e74852618614e4a980d13e3ab65adbe597572d98f0424312f74087941a8d79a78e74e),
  (41,[2,3,29],0xe0208c251bcb4070ff9ca5dff2508b9bbac005a90c965925b2b8fc08c174755092f71c37c7f09e415927ac646142a9d19e8693c9948130e1bb359cf0203ce7c7deb42bd58a48f5e7842694820e0595169ae7c5a1def4bc089fb4422c08d68926f8cc0ad04dd34e98be336fa5163f0b3c5bee8ddfd),
  (1619,[5,7],0x2aaaedc9c7ba3acdcd7a3a45bc47f9a91fcd743266be8385c60bb6860d35f4eb45241cc03d063e5dee9c85523c307e19712f50f900e4b84afc8ec8ff75d8dd74a4ef04169383aac8e2c5d3ec36ce2076b0e8c50fa2ab99fd39cfe5407a8ce300ed74422151432ec11ee43dee6db3f908e9032c9149963123da244b36324d66518a2c2981051326612b2e6a78f9da8f0e7f3bab1ad1d8621d9d738a08753c8eeeb2ae36b0ede9847611b3a344dca868e0edec49c54c04da985640f975a4bc43a199bf2e76541c0fdaed9f7ba101af8b1ffdcb2cbf8aee4c13187b845008dd21b3880e4ae4eb9be748ced),
  (1061,[2,11],0xb142dd51ed0425b66f3f37f339ca2f3a9c626d9e27f8fc0a422bdfc875580e447bdf644e77f0ff4787face4c4f3adad3806f994841ece395d44a7154ac70d9b81977c8b2a40beb80893c005265743079499b89d79bf25882ee7495b7f8d58f5b560c42df51f1a77a32d54619ab46b321c93cba93cdd608cda4bb76eb2f72d05a5d610699499a7a3409860b42172b84e972b2ad79a3da6de82fdae421da348550b14340bcc68e51879c6cf598def738e2d307be6966131044b53af3777c08e5dcb50d98f2b512334e75470d48a7ff7aeb615911f5d5e4055ae8907014bb),
  (1249,[3,59],0x8313894abc857e04b7e016e2832c7b2525550afbba23bffcfd16ea137e52d215ca8c27c98901538e9d5c9551338a502509fa2c7347fe84255cdfc27dcc77c3218346ee69a3578b6de3c73fd75da3ab71b85e6347c441a628d21080ed2a5396eba4e91a4a118168c3b0fa00ee37db17805dac5089a892d62accd96252c74d4b2801d5fd1b05727ab9c55afff507e22f7d76bf24b4fd42de315bc3cf8b5ecda9201d85ff9eb6b93a5fe8b26593f754ae666be1e4c03f83d6c16cd7c2a3a8eb3b9a768aad06f01657a91e2e01e81173e1c875c7b2e7737a328045faf3550bbf674dc401c18),
  (733,[2,89],0x4576305ee47dd366836f76dfa43e587ae15d995e97df7eeb2eb96b0faafdb2e11723a0d075347e5a11107d8eea4a6ac01cd97916d54eb8d089d6e812756e780b5d5bb070a9a82406e3524a14c350b4d34d500188f9ad3bfe1ec63b47dffee5adef3961f293e8347c12bfaf1e2a6f3fc0e69da658ee9e852ee7f8ae07383ef9ee385e67f9428ed924949579f57764e2accb541929038e2cd348215477277fd602b9e02de4c07c947d5deb5f4827efd9f708423ec14d4110a50dbff46484264eb202edd49b5d864a6d2dd57608c67bb52979ab99a2),
  (67,[179],0x36a1588a1c06a067b2bbd690055dc151b0339664685c3c092c051dcc789e99ef08ab11c8630565719a226b08267fb10abbf009da2969c9700f8384e79a2f41a7aa27050db63fb9472029c5035cf632539f098fe29de8246fa8aac820f010621bcd467e84889946e2a0f642958c1c84dff10984a4a6f4e3b1f58e3052120801560b9f084d6d864d48),
  (1223,[2,3,5],0x188c414124d040af14bbf9dea9262510bf48ca4fa4302c8d15b0a4888bf0b7f47222356296fb14bc27828a13641fb1c06c1365d6dc4de1770162839fec2066cc22edd09e80ad5ccd79d65a8d990c7b4621726ddb83de439597f0ff65d1660e307bdb59b5865d2390f6f667197c95d769e2ee101ef592c3f369c6d59a098811ce98204e52d515a7769454a001c02d204377c9fe29b3f253b2676a927f792bac4d3beddda1f5c6f27111e2c556f05acf524564b7b44770fdb69c4a53f8ef95c51c0a6da213f66168e81162114f2f67538675c6cf78fbabf2511ea659c5431bfe3ee52edc8af8718d),
  (1657,[181],0xa3f356a21a3b3276627e8120f2fffbdc5df854879c5c24fd15b5e38583822f7107950064a435e4877f51936354de1a2a1d2ab13812c321023e83e2ea31b059df549f96db5c2443ddc123a05e57dd01eec7646c8a863d83c2333014f528eefd985266a4bee4d6082e56b7ea49f2dafef4f44d2c3dfa672f6d1779c625eba6ccaf975a188abda7e3428f77ccd2cb7843c3d745e76548781b2bd93046f7d427d1623adbd8f35be9aba0dc510bd6422f0a72bdff3d37c0829f268ac01531e96f96730a1ce2b18ab353338672e6dbc493ff239a2111a1b069e1f3bb26b4121bee52e4d6b62c268da81fca6f71e9779e2bbe88e676),
  (17,[2,7,13],0xa7862ec4f0e54337ba883ff2b504349e5f46b08e978ca97627233cf77a3a8d840b88a347b3c6c007aef5f7d2493b0638a44a43b7ead685233ede275e152d7a5ba96e799457e029ab942acd01602c6b7eab89ce0f9f7aa67d7fc01e2523),
  (23,[3,61],0xc824c14178d14916642d1f9d1b34001dacea017b1d716748bb3f2c14f0c6c0acea0004b1cfa295b0be11845cda37234263ee7ea47526f219bc4fb71eac184e88cc4548bc9c974ac9fe75f87130eaa49521f559625c6f5afb30446a5edc79b1bb311e89d98629b6c),
  (1303,[2,23],0xca642d72801b18f49160f37eb938d29e5508db82e06ae26de63a34fd596f88b95101161c801cb4ac307ddec61982d7ad7a86f77810690da23a72624df156a91443d2d11fb54ec936b89e22f4c8221a218b2454816abfc6aea9864de68d74e4250b039ce56a504ad8084d663e0d528b54f630986255d083a331979367071854fb8e74abbd77ca2d1df7a54764c26e94bf6f24218921bd547009cc7f3c551954c34a264f97cf3cbb8c3aa530b42e3b6b997070bdd8ed0638fc4615bc11533159369980c2ee71c609d4586a5022c348bbb13e29868bcdd3177fe4d9dea2de7856b12b42bf3a9c8ea237d639f671c7ee),
  (2,[5,37],0xf8f066da756e46674751120bc06798cf29c3a0551ec5c0),
  (1523,[2,3,31],0x21f4a82a6cbbd7a2c4a14f140a10d30151451225b56936969f84037bfbcd06fc05d6e2e32c2fc8807e5c22724ad3f2e538c97dd47afcdb941415174962fda8637b0d72554b9f4e6fffc59e7e16db9af98991053f0e3754f2417192c6babe4449c5351336e3d2a200614769058f00cf43c44fa0caa929c763fd60b335f676bd0bc0b4a56dc6754c8c4d16bb5f7fa636eab266a987c39c66d4cc3a9d8efb8b261104c06549f59f2ea5984dbdafa1071343387d87300b70b66916a9ec80a53d2aa11bc36eb2d1181781b1131b22d2f59a1ae168a4d96b6a99875617aa9f7500e8e851f5c534cafa526f4e36fa57eaf11f810a9826be2be6),
  (2593,[11,17],0x1395f520e51c11473d36af4e3e63546255c5ac58b4f9608e9a9f41bdcd5af3024f03cafb61b57320b001e64cb194cc32b4e7449628ef186af44bb54c8499552781c66f2ff622a79e8aebde0b07aeb71421274aebd30c1dcf6bda6da67c8e4280b9c9e73b8c8dcd248e4f4c155f5300a83049be6cf47971165a9d35df39d9fdc2c8e81f74af622cf2de3d9c2b516235f6ae042cd37a8d76d7009c27ce74c30ba00182b5fdfb4f185667228b70c5963b45b016c3a382c75d9608ee073aab59a937f7a6ad9c30fa40fc7f6426ce1b29f69f1a8197999763d2ee25638250abf2d139b903f223b7eb2103b4daea726f30ffaa6591e41ba707abbad94a8dff3ef78e32d9efd4108eee3afac13),
  (1951,[2,47],0x2f60e701e7b1ecee96a1bbade05d9e41aa3c1abf42f77f068901127af0aeee2519ca50cbfe7e8ac418427fd3893bb0f673e7cae1df9e87a89e28b103a6a39e6512ac88cab18c3e6892d9ec76c98f0adff4f1ddcf396b069be5c7a94580f40435ef3fd36b32e8e00f598e33466f4d477c2aca888af3694c66765678791fdb4e5c2b7df33809c426ab0619b6786bd4fb96427a53c34003728d78d187c2e74e97e04cf98bde3f19d0d3528d0a31ef60e0b8b5a86d8627a2112e1463d25ebd2287bacadb44dbfe6d7514665d45302eb9cccad63fcbd78ac599e65004dd12aab42af9549d120c06d4640bb42d372d0f351c09271e5f8cfff373c16059106cec93226d06),
  (857,[3,7],0xb361f013528b79b6e967e69399d31bef2a923bb6193e984117655a839e881280fe9cbc8d1c9d7130dcc38d6166ad45a22d924908a30f6c75288748ecf2aa00e0c2f3b379dfcb38bf8afe9bf6a9ba4c96f6839d7d43a6fe1dfc457bcaa1d0869bfe9feac5c5504eeaf92cf9fd3f044ed2beb833094f676450e9ab8b622abe06cadbf86c712b768ab289d8b13fb7d1519e804daa6326c850390e74b4fb47369311b2c93db9b2825dacc3342928be5cdcc57f3ed44c19607bbcf65db0ec15faacee5198d1b81bb79d22efab748fa0ae4084e02e9e0f401525e3944d963147230e96d917f8978f52),
  (1559,[2,5,19],0x89b073ffe69e0c14dc6fe44a55cfa69e7525aa7ed75ccb8fc2441b021c560ee7a62aa9d8cb594ba361b76e61ccac174888c9b5e2e58874900a665be05ecde049e1c87b98cbbc6135ce3bfce27420cb68d1e4fa888d71337e64255ec16bbe4dfdacec6724b5723df588f1dd4281b46ca44b5f02100a2492649f0d0c8bb7380470e7c9890b53e378d9af0ef30faaaa836a888b647d46eddcd1b33b2d32b5e29b5e98566fe53ec3bca4b520e01cbbd898292730c28b3ef2fae5611f51dd094763987d38fdeee3aa06cb4917fd91546182cf87b08361e344c1e3f16ae7ba2271aee7ad13a0fdfba143a2ad421377b651aa8bb5abc797f15f1ed9b872cef7),
  (1669,[191],0xbd7fa81c4ae548225aa7677af932b8a8fdd3e101ff76d6753f2b05de4b5c99d05900aa769682378c28e93fb721fa0f875e6e5aff8b857f2414aef591a22439af84cb1e52a168358ceb4f4460b98b27ecd4929622bbc4e0cb8957fdff4abfdb2696abc5c61a577c675d0f1136039b2a4bd0686e80772021568fa174983058c67576b1e18973a4a8f7f2d887ac5dd5ac8ddc0c9b67bf54a3cb9e16633676312377b632a98563e4b36f08c5bedef0bc6da3aa30423decce0c14b7c8c78e3e0d1d9761ac01fe93a836dbfa7c965f0ab3ba6c215c36b7ae82462f81598a1ef63d286f6e830c0bc72c08a8e731f5ac32237f851707ca4792869f5be3566cacef4719f),
  (641,[2,3],0x2adc475391e884cce3c1d45f5d55cf4c2f274858067326bdaf62c742193ec401ee85d93af741666c0e47eeef8bbc95d97dca8ac2c00322938c80a7471a6ab9c69df7eec78ad394ce9faacbf27d5722bffa7f0845e25c443b50ca5ce908aa30df5db05e1ce247c44de2f62e67d740e5acd69a6dab52ad9311d74a00a2c58965134b637c28a794e868737b5f3aa0b529cb186c490254dcf99f44dc8cfe8bfc322ee2fe4bb1de388f84c79fb9174735aeaca28a7a2b9ca9c69ca3177af0097cd97821a36169aaa2300560521928625e8fa2c24ba308dd4eb952c7caf3d042fe37a9),
  (3889,[193],0x1b5664a7d68ab4a97b43dd26928255c61ca98b80a42d04eaeb05f95b57aca0f3f9e6b87523dbc9bec45bccd6ef9513390c01a34dcf75ddffa8c995b00dd84e0e43dfd66502f7c61d42f761ded3a9dd549bfd5b838b03bc2a93acf835fd84d9c1b887df49b5f42dba5426ad2324e1b6c163acd9b6260f740bb925afe152fb3e74615577918b5011638dab1f2203120a78904c29c164ab41e7ddb1f439e37816e2f3458fe9a7de4220134c4c11db5a74eb431d911a26fc4c4f265670b3e602bb0a7425b8f3e48715e3a00935a7521f3e049a17f7714219fc0f1a0ee892592d9a092fb183b8f35366d778682bb7892207143397017d6457c7967ea7ef60dd09da999eac4812d40bb1c582e928e8b2572ce4fa538526afad2f6c4e46fe0ad94870d3),
  (421,[2,97],0x70ed24e40c8fec7f5f6326165225bead7d5e1bc20538cbe748d8d837b2c922b275997c9fd3287277dc4f13844c187c900b55ebc7bba4f1690e09ac473aef9de908039fb99d3daa204b17611edb87768c1b30a8d4f01a5138a738b732c96119bd152f929a9b1818186a7d2bcce39987387a219788a639c73b1107f69c5d9523ad8718a3db7ff217c1a1a8f2f80f18e182599839e16268b9f625f89e6dea5a2ce851e27c8ff35f555566ad788122ab9bcbcd5c36d1741d3aade829c42ad7d75240a5805bd703efce89e497026af7f0d3c13064a3b),
  (19,[3,5,13],0x60a4de3953e52cde6da0cca9b26369a76c182b4fc6ad436299105871bcb32ee358e163cf0b1a4739bf7297dba5a416ce78c3375eac90f60de3ed6b0f0c77cd2027a33c855e3c8267cb93007aec2c7c674a64219e2b033e54f77f421cf072007b8860a5702901284),
  (1021,[2,7],0x60e53edff99ae3770c428fca0c605378cdbbd8610fceaabd1ed54c79c54b2848e699b932602cdb22ba2267b5228481b95d72fae049ab75901e02c3c6256b3253db0a33248722cad34997d84cafed0e184d619c7812f843ae426119f0a5314de38eff7355c5f2660b39d3d792d61028ecc1f750b26e972c2ce3cfaedab3962c13672d7c0f4e4ebad211ad75da88ae82873bc2b75c99c705d6acf2881f100fda7c04d108fb298917dc130649b2ef46102a3ebfc096d3b69e532119a801e93ebf0029d4cf392f8d33458deff7697642ea370cf3bb8ba3586c0f2ffb186a147b0dcced0192d6431b396751f47cae2cd21372fe92eb3eea),
  (4133,[197],0x3e86e73d6aa065bc5d8950905baee485b652f71b14a803fe715e5440af7fb3cd809cbe6eea3dff636d1b0e2c419228a4a266d68a62f308b8451322f82288c64312aff312ee50515d1a30baad95f66d56dcd605be35d90d575099f58abd0566fd1cead7e63e086eb7aa5ca02b12a39ced24a2e18063c5974117c510dee82bd11205ab75025e27130aedb3242f7edf57240925cf5920688afad4533b1fe4f021611461041805d443956f2d5a00ed1bc6c37f81ab8a0a255309f580d96358b693b12e424c8f0f3907c2e61005ebe74c38c7c80ea7627d2ceeeac619ea9a90c3e1a0f63715336ef772d488280c7d3a5e8630e2dad8cc86c80f03c73ef79b0f3eb4124d76f50752b060e044bba5f3691567eb0db32f9da9fbd809ba3b3c6c8da92492df42b20597194f21),
  (229,[2,3,11],0xe3a39a603eb629f02d23a29245fde7b1a3500f0802036ac971070ff30a24b36acdd6f4beaf8b4a6cbd0654bd290c424492f4a395d8032efa0a64d0a14707aed86100c1275711e547d6206cdb86dbcc3ec2d4d80f91cefbffcd1a853e8bf8b7f33beab5149bf2727d4eb2681b46f275936c20f1a3862d541e11d70059ec1ea9275105df7e717d00d1a920908782719a4a23ff8d2db9095b4b8055f9deae56b922c37240c93fb73c3a47c4419c8a85fb519c5097a48c5dd2bf8f3eefba494be34a990f),
  (967,[199],0x1e5818557496ee9b78de562778fba361cd002f3f4b72c6f5cf6541bb47491b44e62bbc0f2eb66234b9b8dad8c85587ed00ebbfdaaa421ab0245b54917e739df370f1fc78a933b5a240a224550ce6de391bc005c075c7ec4c2e59283380b7a51c319f326a24d8ebd83029d5afd026d3f134aac232ee3c8da6ad778b268d32c8ef7c978ab83c4579d28fc5352f981742ef3b267d682765aca70fc736e265139af026142aa0a8ca61452b1a09d389a69c0ea176f2a2f39e88cd1204151c577d29d586d165cd2bf7d59a7dca3379c906709ba93180fbfef9f2da5effebc6b2c0d871ac2a7fd3f88fe561679fc6e68bde0e25ed4174d19936ac),
  (1993,[2,5],0x54db954bfc32e6b8d55dbe1fd834da4e6edf86086a0755dde8c33f4422691111de14e5b40393f60e911550c096f69f3fa03fb5bd98be5eab1904a17771c2eb05e1cfb9310f5e2ff2e347ac92f3bc05d788cd70d0d4819d42bab883c5f51de66c584cd75e5a9e95df03284505146de51e1bb897525f4090f8cbae2ae4808ebba99e5cbd1851726b569562583c05eff01c556f3d7a571208a11c06c99917f190dfdb84b46a2269ec505ac8cd805e1db96b6751d5d2911a02c1e218b5a04ac8e24ece0dab263b17d5e21b05d28a2d703a7a680f723e67c6a0997e8c486cbbb92fdfe7c669df941bfabd60313a9f2842646a6ff90db11fb43aa08522d0065de1a0439de50fba5ffd191c2474b09b14acaf3303ee),
  (4733,[3,67],0x2c0b4c12fb15e510fb873a1d2b61296f9f8c6115d43362ebd9131e41e655fcda4b1e7475f50a48b992d0bf6e461a6e91e86304c8df480065d1a3d7b61b40b2c5eca89bf14acc8ae6387a3026bf28e77f7b2472eca15e6c09b30bc6b733169af0f0cbf78db185677d2dc5efb71997cbede2e5cae9b24e35b36d83bd62fb5bec014ca9a899d1208e1f1e4ca558ee06067ac8005e6535e876ced932bbdd10e903f36e765df9fb1aa05e7ecbcfd32d24cad9e6d98bcc0d556f50b078f0fa87194f750e56f026bd6ee7fa12007a676159e9b7c79a172dfdefbfd820ff9ce7f042ec3d86f0ee74947ec1f92a52783b2613db7da4755a1acf2543e862661ccb785da87307fead98fc37744d8b25d56529c5b3f81855b75ef94c04ccd36af0bbfaceb71fdd51548601a833cb17a01745438bbf2cd3ef72),
  (1021,[2,101],0xe3efc9bb172075ef43bdc9d6a8e5a610302fcaeec82c3a10a69bc1d876f46f5f7b44e552a05fa35372fd496da31011ebb3a72f2339cd60235bae0d5b93f1e0affe21db858770214c0190aa84a881cb7b7d41bcc8868a8231e25ebe74d03841b5e10b78c5bedbbe56aca291abc8e89f12b7ac038da44236767ab57aafe9844d7b02e83912af718578f9afc42e4ffe73c43dcecb93639734ce5670b912f3384da5e9eb4d9d6b25f47e397a66f5d4d99652057457c42e7bd9fe49142e6581e755194c2dfa4c0af02a385bb0b59033b2e758ac7c4864dc07df1447307100aa434d0adf5de9741d5c67e669f0981c91d116cffd18e284e9233b278a45d4c6),
  (1051,[7,29],0x24706e88030d615b2a362a0e79775b1189aa9cbf7a53d88cfe6f5fa51f2670ba4424ac475a6a9ab5c15ff7b1fe082c27a7291091a1d0f67c1b420cd0fd8723eb9ae05803d8f08de656ca3b0432cff267bb6456cc4a440ae584bb43f2afd993ce4c2fbf587ede016ec18973842ec33dad318faa9520e1d35935dedaed02d527bffa0e060722de627094ce6d4c94da49f21f1befa2cdb557383bec3878b54f858618786fc1df2437baa2a1a13c9cca6c293ed08e6646fb242de551a98f1c5aefe8cde480a2b34bf204fdeb97dace3b9852fb3cf636caae573614999df10683cc7326fd86703252bdbe9d33e0dfad9f6f56c5c1808da1ae997f9be9864baf7c92),
  (811,[2,3,17],0x91423d0693774f47804f5ebbd84bbdf14aebc8f02bde3b2a69cd401c9b10f70d10253c6bd18238ea9f8b2ad8df905c2fe965ec0a255894c87fdd414f03b5314b73cda88584d7331992096063eafdba9552345de3688ef475e980a27afdfdef9e8fec8ea022e9d8d8df1a2bc302313dfa3f5d378c3ba55e438b33b771ca51f6d5242ae4e76eea974a3e558e2f3c8b665ee48dc3edf6705e58451ad24196911884ee11db85d242e06319c8a2d2beba94e3a4e4fd9630aea1e08c18eda55fa56c2dc2c5903c4cdf5fccdaa4ef07a17f9d78a858b408761e269554c10116eed661bc070dd117e91389aae8b9e0847940ebd75ca595172d9c8),
  (487,[5,41],0x4091ee73941fe357dd13ecddcf29a82920f09e5b895f57085a9196cf670be412f12e0d2f86d1368ebc5f5cdc00443de3d3fc0e495fd2dbbeed4c1b62779d4cf54f16717a948799a68263fdccc02b84ee21c6b80ce33d58af3bd665db6d9da803317e42489d349f7d9c861b15b4bb490901ad853d1a85ae99b96a9714403e7f64bfb823bb961ecdfc3b33c0b1c44b1ab9df34830e3a9789592fa27207d67357f0470ebb6addd8b51a46082be6af174dc68e6ab8376af2ceb75dcd47e887e7a919c05907de730ca18275157049dae01410ecf3ba5add7a0d646e030d3e8fc781b613afe7626d)
]

private theorem batch2_ok : checkBatch 161 batch2 = true := by decide +kernel

private theorem batch2_len : batch2.length = 45 := rfl

private def batch3 : List (Nat × List Nat × Nat) :=
[
  (569,[2,103],0x1d1e45d278ec9a0a87ff8664ae13a93eef1712d17f476daf81e69ec9d5c951c1f37440a84755dff25154aa5ffa6b15413a2cde8d8db626b72062d865769a3a04e81e64807e2a1150888f380349ae547cb99b49db3dfe43cf7bd114d3f79c4268db675c79fc345e722cb96e3c8fd0f1dc5560c918c4e2d2319bd588a3170afe9358a72d8be2ebbb68fbdd4df2997c125303ffe53709f7f55918fe349af82a383ff5908578d580f85d1526015e637936965b4a80a7b22304f89e01620be7aaee64f80e0415111bf69932725c8fe04de315ed35c9f4d86c88cabf30950f95690f1811e1bb2c7fa7d98a90bb55b2),
  (2297,[3,23],0x6e919cc140d4f4dc70cd7e104db417d0782d0b36e7d5c5c69379ffaa2098eafd7eadf9b8ccd4196eaabddaa4283fc371f1aa6f14c5f8623f6dce6247e0dc291626b97aca4406542c94dd33ed1f64126d75828680d8371d1760c9be34663f0bcdbd1c699ae05f61f4b770b1263fcb2a5bcf140dc5734b210122009694b7999412f3eefc0703fb131f8a51bb3535e2bf1b903f25901bf34eb2f8d3cba1d4657aa4f8d88af62b06c8c0835d17df09b3b17567243cd208c7b7621cb74e49e00d35e0cee9704590d256dca179cad80aa5dfbbdd82047a881f3d44192cd77e08b9b92a837fea9b7aa9d4e7eb444204908ee3d3a36ee4a84d51d2d6d784ab0e0a31eb65ff5f0bfcbcaf0349e6618909ae92857926cd642040f618eebc1475eeda005f72a6),
  (859,[2,13],0x1e558f28c4002dadd282c39de1822dfcedb9e4b771328226187105517902fe8b2f51858583166f274ef4c14e3e5f2610627bc264e81918363cf4ee06440f7697e07b864dd30509944427fa81914b2bad7de29902b2dd22a20e60f4afec9f6e8064e23d07c72c1397de92197bba31da5a90a198ed006046535fbf13a0b1ebad83e57a08d9ae434f1d7d9c97ae7fd8ee46561ab3e333b8dcfa12d6b9da3acff6aaf79e9423111a48fad50019357e2b1603b9c91ffb2397dec76573448d19ae1c43158753e7260242d1e1f6d7804e46194a6a860d636437e7857446e38c974cd721ca7906eb9a2dfc79566a55bfcbc802fc33c0f7669dbe140ed980221e5a6),
  (541,[11,19],0x1cb6733a3958e9ddca83bee28df2c384e74b5a41a1220431058a7eda36c834456f67f6c95046d9149405d6159daa2628c665329adff9efd502e04156465b4a1d3a74428bf94f5a9e5f0f0301459939ae75220f8cfd1f680ecd33ae8a896ae4953b6a569bfbbbc68b895896d71550317132294a1ff3de22864b404f48121218484c55999159a401614e0803f06b4d509bc1b2cd3ba7989a092718f460ddbedd8b570066ff1b979943b8800fab21c0fb3897b100bea53f4b8b860996345836ac43546076aef0e921e48264a2f31f461fbdaa0573755a343146ad79b01e5183b98dc6f25639a312f46c1d0a8b0c335),
  (367,[2,3,5,7],0x1ea0f3063ef2ca7329e6fa6a0a6f6c5ca7d0faf9a6b145007a96c8aa092178fce22a8647a65a92a38ea5d11bd642a7305b65e7aeb12bc90954b0fe4507dc28573053c41b0816f8f56486c2b68a7401f6e76789534854e6d6acc08d906da0e6d984659848005e922f3954f91bd7e373a538918c488efd1b4e52a48d9515cfb4af95fcd4f1fadcf48345c66e5f3ce5ec367f3311ee884bfa4592ab809eb627f1618f93d092e7ef12a64492b93d4bc3d0d86ad987d160e1667f4ed736ac327d3fb2cc695a9018b21c89e1d4f7c878cc1282c4d9764ada40a8f4b4e8dc313c3218ed),
  (2969,[211],0x2ddf68ce636d054b1c5492fc5194480cf897c349c7f44e25221b8fe82e5e38c219ee773aada9ce6be5fb28de252d43d913199bc366e0e73446e6b060733fb87bc797e329c892150b6e69084c4d2e1f6a3f85c1bb71fd7717ea837e130c20539cae2ec99519c053c1056b0c5ee8577729959109c7bfc694d564d3e26df59a8a62a29001cf5ceba4021fd8dc43ff9077e1a36ba924103ce159a5a246eef865449ea780571b3a7d3e6bf50c936f11534b0d3b3e86a046790ffa3e4c996a4b4cbd2db79329acb77c00b642bf353130a6f0acd49bdb1563761783d180109cf60cb19eced054fd816c2995d42db838e2302930c41d73cb7e1a32ae844f363630e820f161878d56010f42dc556ce8ec04ba6b66601ca73ecd3320cea7add7870ac1e941b46f730f0d1bdc1f6f829942fc7cf5030),
  (2749,[2,53],0xeb72415789a3076ee95f4808ad9e74a1ad8d802fcbfbb0437ee9057f7ca97d82fdfc3a53df1326c2b12dcb71d110872923bc805d80414aa1afdde5295ef6fb4d019d40f6b387e536dded43953d86853852ed951f9906bf1888e75d946116f242a70db2459f313fab04797342976814f8f08aa8aada1717fbf4c2a687bf9b09ce8e389938b4653bb34a75aae0760b373fb9c04a68d759c8733a3a36cadd6e01945b9ae674314310f11618acf0754abf2ae17dbe02a2eefe7da7f67cbd38d7ce189d8d6c9a1a600f62e1b6ec3caf0bef50e1281be0e3dd322efb9cccb3bb3f6e2cda463fad03d601cc7e8ff6a2ae9f170770db7a6589e240893453313b10585c796d0a12af861228cd2a241393d975dd40452d4720863904b018cdc32898323dd98cc438f14cb2c261f7ce743571377),
  (83,[3,71],0x285e99f0f8856f9121f8a46f1c1d80ff9fddde08fde7530d61a17657302cbbc66f368137f1c80c6de99b07ee8680310bf4a7c1f71e379a76337a51a4ff284b81096481574cebac1f41e7c55b85ed9d9ff089a20b883f0dbf7307bbae7219bbffe93e9c1af72a4507c90edbdfaea0b908b17b5c25e0ac73aea4ceeeccbfa5c9ad63d9b9f9e54f4a0e91e4ff4087029e35f92e53126bd64ab8f3756fe981f6d162a971a8ffac158808b34e),
  (3203,[2,107],0xdfd2d7d2c88ab5f555bc7fcd626da2fd8def8fbe58932995685010944baaf5f3635cacc8c6c8886476dfc63b13b5cbb49aefad904304b00483cc8a33e572057bf409b25a4e5758f14978b7a8869aedcc94a8818ab6cd9d689ea529679f39e5763e7edfeb6e6da082130aed5ca1841fc30d28646d1206edd8270a0ec707b75f21824ceb0ed5b270cc0e97173f47421a868f7252c37ce0040d11b8235b90a1317f48dfb36927610e17d7a30e9cdaa480c631ed864b5a786f97baa2fcd94ccc09fb309128b4d71e90e40c61889257e50b13c3eee6054639f13220810b3e8188e8327f117499b6887e1c22fcbbe7e46315993e908cb41094d72cdbfeef532553b872c05c7e7445636484905ff62918561d81b6ed3510aa4a2774354be231bd819fa6641239bfb95cb70a318e4825501413b264be471c96e9b05),
  (227,[5,43],0x49ababfa790d45dc2442713a3aa97e6658a8103f0ad7d66d3bc1023f5eac07736b05e78ef5695cdf93dfafa05bb7a5f7394a5004c264ba3ce49749edcca44109037b68892378b263dc55734784d3b36e4b64883158d2821b061073389a42a80bfb7d9c117774aeb7c31520005e3c9e47348ef503128a3923c1b8242f37df8d21eeca0d1c3e0996c913516123e5d7de736a6d7b253e6d6179075ca89d822e32ab95a8ea9888a38110b78560da4eb6cec861b3e112ac40b1079e821ef3cecbc8a5fe052adf34d0efb08bc052c73a540e392b7d),
  (4229,[2,3],0xcef89d8cbab777532a44e1698e097cbfd311de86301b87afaae93b9c0250b6e684efd792bdaf5914a8621694f63f78f663bac78adaac710945309aff7c040d920c9a4955d4e9cca0192f337f6cc34b61e88cf7dab7d390b98b9451684c9f9db2d8c45b2d1d74e8f60f19952ebb37d5b26c3dd86c3a81b544128d832a5b2137a2da94d059c817dad0457891aaff05111470a4f275ef13878bbf527e0f96ee35350f84194a39a79a73f196fa8af4d5447431c8b9670bd36c440171b065aeab1adf57813f5b00c0e1759e04c8504c22b5dfc8a6466c46ec1989458f3f43995fb72e3216add8817e9f461b99c0073d69377420cca80d8e94747399ca410f2ea483b89a0fde1ba0d3c9a37a05f058ca2ddbfdcdf34825422b6a5e45d7a1d712d1f2b6eba45eda2b450914ce661539f009a58f385690391eedca7bc3580cda66019f5527d11a7b51),
  (157,[7,31],0x67e9d7fd9dc06aff0d5eda9105e8ba3d000c72793baba522e5edc798d16ad4ac8364f6187d630cbdeb0d37ee341568df003c36843dedf474f79aa1accc307cba2b953f9cde99f25cf8ea787a892105d7b82ab7eb060e4210678ac2b7f11a0d703c003b1e308172ee084ff54d33cc6a6d655c72b6b7f8b747903e1db0252de9df8379f72ce6b6180a4ac311883c85900b86553bec92a313152140d2fb7110b9316e4ceca119941b50884d644d7109c37642c1fc4c79e228b292ee524befcd7b660d9206c9cbbc),
  (739,[2,109],0x194d7fbf93e7b3177bcd5bf1ca29da71c9eeae84ff35864424dda856949d98d1159547570574662356cd808b6a625dd502b1cf02967a5f78155e481ba4ee4a829d9cb14e5090a9afbb251ec0e876463804d110f6a25974b8a33807eade71c9575a7162c3a463eabbc8ea6c14ac2062d55bbbe95a0b6a93ea2addcdc300f8e241e93527ea756ed9db2386359217bea79c852f2d1c8394cdbc7710e77776a5bf3c5986573411722e4eae7189089fd1e3dbf9fd4aad869a4d0e3767634a0a7af2df95b85f1e62e604bc162e1fe65d40cc9523fc73229d4b076d46cbc49dbc48c8b2b5204009f37d5f303446023f4790a2aed72605ec3179543708f757a225011e2d91a862a5),
  (269,[3,73],0x577c635ff45a232307cc17f58d5a0efee529daf6bc7c6a5a39dcbfaef72e65b52f2a0f854f34f55d4d3b217cbb5dbc0d435abec7b7d44f219e7d548c5376ea9a95a5df0349979b3579c026f0db1498309cab58a6859e442c4c0382a881b2d014aee91cf4399d4b4f5e64889d7dee9acbeb991d546f48f6960ce355b31431a064eb9f647dd11273a4e966ea29cef189609519764193735bb9f6faf398f8ccf4c10c6708028c83272effceb249f957c9cedd5d309a1f630b81719f82aa42e1e350c2b4e5ac35eede365f2ce4f69b8924e8a58c634365215834e694abf68c),
  (1427,[2,5,11],0x10f42a82cc940c77bc46cd03880da350c165e3bc1b2afaf4d858e54210e25d7dbe5be2a2fb25a5fe192e4f79eb998b70012f6454d6e178a6e72d67f785c1e4d6bc6fce92f1e37305cb7522d0da7ec1dede217dd47d7668926b82b57b4b185ab867e4b9f9e276b1c400a3ec36434b45ee223857aeb81d918483d1675afd7d0ba4d25fb5bc94261bf40471c5303aa0f4f0d740afb1faaccc90de9c71b291a96365d3a7785bdb793c4cd613240576eb258d5d9d9fce966e5c2bdd6be00f6a00af2d27b35c8f0b9e35f1596ed78207b375c61bf8c1a1ca15d2dc07f7f6a1f8708e708539c000681f496fa6c7af9a657475a937958c0a4c4f9e3d4b67bb53aaa54f69d58e4c08a49f2220ef9cc56d4ea096f595b8a063cdcfb310b22b5ac3131620bb4),
  (883,[13,17],0x2336d4c178b963c8a82af334d2afd54c2062e3c13f1656db230a073443951acb22900f1b569cf032c495661a88eea89130c2650d486d11410877c0a1bc4a54aa83568a054d764322d3e84d42b0716c482107aaa10fcd61c29fcaf64a5e1374b94134e80507bef36e10df72068e1912aaf710424e7226aa88b826ca4bee7abcc338b4c0d4f618c01f3bfb595b754dcd16eb977b17417c88dab9ed1581007711eb3de6906a0b69fbb2eabdd4d6acf827af0541bebfa8b957aa15264823bb052d15cd0c53d4d6aa130f70a960651ab761ed47426af414e692e413c6a4bfeb75b221bdca0ed59fcb9f236de1210f590708fb00453d3d43b8ede1a56d9b9b343dd95562aac0053f6aeab3ab0b2e3ecf452),
  (911,[2,3,37],0x250bd7d3d6cb720183918cb16219570d93c002af2533152e305e22b3e8eb67d4d96287ea9c8f18f8ea359d3e642032bc8a79df00c267c4c714749a7bfd974efddd5a4596bf7629e37e357f0d7202ef9457ef53efe29bb8df8f23079e323ac2e67f14a426ecb91bda5e3f000402bbc36820b62a07f030df86a9264b0c3375bd5221edd9a86e160c52e3b4b5e744f7b54b5764b57b103e7829c6521b51f766a51f76c996041b8ddf27d3bb010b2d2c05658dc6e16ec8aa2f1f2b22aa2c34bc0c1b9324b1e3088ccc26c3baf05d04fa2766ae833d4a9bc11d3fc4afc0fa26261a0c6c5e8c95b91e3e0bef28dbb02eb0786b8f538f0189da885578a3f75314167306aee63e770284187dbeee469c440c9ed9be),
  (2293,[223],0x26cb9b8f6f4597aaf7601120d8a8f79d16522ddd0c7f66b3af5f47957ec948ec7c06fde1d8396d099d5c7e0755c272c6f89670e35ecb619b04db81ee87774922a50c1632bd755ad6df9c02d9e5898d9ccf17f16b20a31adb38e1df269d541835815f662feb6b2a76d5cf9a461a3980d46e2ecc4c89eaaa694ba2e90ca120452d6df562aaa70d895debf44b05626c73e17c79ec63e688d78fcc20b25f4f05e6e7365bb72858bef23744675b0fbb25048ffb8f2bc30f4b7ad58fc5305ee3e7182d75c873aafcc8cf2f49722d4df08d9f43ecb1d78018db257d710c453c57a32e3ec73829b3078ad63891d1b68d99723fdb5ff021c563bebd6df913e234e2fe65498c5a74beb49856a12bdea03350d2fb9ce4b6cda5916eb940f2fecc779c36f34d47780d67ed25285d83f7a81542d8d790e0a2b08b12b377b),
  (709,[2,7],0x1869b7ea4b302cf08c6d8d6339d9a1eec01ac1c4b0a166581af5270d315af55d90668a580afe23b9ac3cf65693d3b3a2664b55ede761a79f6efc8e0bf33335995bf3c540a5c987337b0fad5654133514a0fb89d42555cbfa0640e3563cbaed68e4efe92b40a091a48431d7f22a75fb874c780a1d6ad3d7128367d86a864e3e36f7f00bbcbaa20a737f6e2f14d8b21270ff7aa2a863da01a0bd099a8a5229432c732b91fbc413b3a2458a53d37520f41747617e9ca6dbba0513bc0240a9dfa53746f7ce30efdbaaf166604190688bec4889fb286f6a467518d6867f1e13686f582c81b2f41fe1ef995b4c43387270de8a50456ba4aeb97e7c88cccd918b9d2ceaee0a8d8a7377496e628),
  (2689,[3,5],0x258c23d3db38a7d9be42d8f4ba86a4d2e0c967944932bdc8d99bc3b660ab0e5315dbe6025cf1d87b36a2d4c595b8b4cd0e7ca1f2abc3f282a8407e08a114a8d4db116174b89f9c7546da80f3c7df29300d38e95884bc6930c3c6aeeb0955ba7e0337cebeee625073c9dc66d70ef0f23e979d9584b9b8e55e979b97a864c96583d71ba911dc631871a181b632851c554dd9017de1029b69c127509b98c1abd936e5b5fb3e69a61ec74484657e7a5481d6ffe87e9ee63d640408e9329738853f75f1be7ffd72760f63be394aa89ccf29e5313ec5dd9a666898ec5c0b57f1d523ff7fbfa9ecdd08a9b6a0f1482eb3581c6643698652261bc489558c3df44346c150e961829806565d22f97ee57e712cdf47a5d7192fd5d02533b0861ef846c165a22c292e7f8ea8f8fb63d57f79ea7fd1e0be37e438535f6bee2c846d591ed766163),
  (29,[2,113],0xd8478183990936bd45f46a2e0691d8b478011a96c845ac0f5917ec976022a2ede2724021db2ec6390eb5569e85abbc9c02d35b7dd957f7afeb40fb5db59865aef544cfd84b1e64be9935d34f99a5406dbf00ab86b2201b6ceba43831a776bfbb4cd1fb7b511de175a8bcfe60b78b833c9b9fd57b63b65501a7fe18d85c352ba4a73ac195e12b8a2d55),
  (1021,[227],0x4d6092be2ee0fadedf5ae4c8101c3a4ef85318a47bbe74a94fedc7738d60b96af75e448f8fa764669dd8795b638f4041c7539282c794c02282472d1fa68ce5132cca2f6533731053c5fc7790481ab96b152ac24a1fbaf2059a192140f29c0ecd49119e34db43700c20aee798ac681307a5a615e210195dee193c5ea861f904c096779c5fc2ea824182b979c51f047874e5c2ee859dea3c74682e72ecc2f3de2bfeac72cdb075b61536efc46a1e1f10ab7de2a8b6e212a491fa2d0f03e36c6fd892049bcaee04cdd07c12c5bac1f1cba800cb10ffb58020ba40a92b071e0ecc7159873a199c08d1d05100390fc0b86b8ed26a23e5865bf140c675b625f3459b0b471e1d11913eae81ef15200d471fde5248669fa6c821b8cd038a2d9),
  (43,[2,3,19],0x8a70b43d4055db3eaae3cca973c5c5e15f99a6e296f394d474bd11bdf7a6718952acd1151644807d86f5d5fdcb579b2e448a79d178db6e2ed74e1e32b814689af842f5aab278f30af6ea3dd34d14073f3205166f85e8df705e88275f625f0ccbf06eb3ae3d02a36286c9cd2e2650691cc644fcd08235dcd66c77afeb80443ee46072859ce208bbf6a6fc7f678d27cdd664f632af2464146443abb),
  (2029,[229],0x7fa012a1457fcd3a1526b0035202624149b0d65c15bc33fd75d0bed1cdda16836b436b4d5f52f1576366564d687bddd97d22527f5c8d3964792a5cdba23433c9e453fa0cf77584134a9d5feb0c8680790358de7b3030843994952467dd5d6d672fecfa6a8a92fcc93975689eb59dd20b5dc09417b65598367f9e1844c2c269c4034e99d0452894b397a0de575efe78f843250027e4ef30e2d97183e86598c8de0174defc1b00d5be794b24f5e3e9bd275f3287c8c18b96e482b2dd9df23faf1245fd39f5367705544a54fb2cd7b5d77e3d480f541126f86861576f70254d1fc4c2ffd6aabdbb02b659c8ff5af8fff97aab5f21e1f57752768ef0540938f02f1de6184cdb1f21b83d477a8edfc212e869c3f73f0bc47f274f4f7ae33b540c46c2a0aadd44b04c620bf17d75e94c0ef1526246488b9784e718196d8),
  (941,[2,5,23],0x33bad06e34f39c892dca486e4562d4c84298147e4c15193b553bee043099e89a9e465ec4f378ff66298d5def10747de0436755827bbd00753a6598a4e90fff89f574523ea8a0b36b835ab3f4493caf31a82eece803469d289fdbcf60b3e438ef1a5375afb71ff80c65b1d8ab290676020bc0c0315607848c232c8352a23f92922548b1c4878029f5ca3a069eab04738d4697e29cebf2e0066476f3c7dcfeb790cb7e5fccdf72421acb649d89e292ab3eb6c0777e4ca2c22d8309052fd71e2d3168811e0a982ff6595538250f451495335d5b03ccbf4ab6f8de28df133d778b44ccfef4cf3aec388f9024323a5fb464053a50eaf908024def9e0bfdde613d678d3a4a2e0ad63ef4054db6e66d833a8285fd18146648e92dc8cf48e146),
  (877,[3,7,11],0x41cb009431f0fcc1eb414c27a29a9e7d04b376d147c36e200503044307913c402e1fc7fa4abfe75e27ab44ea602bb4432138564888645983cda01080d900231c5516c39c0fe88d2213a2d7ca8be4a28c57e54b8b73003eb51814ee9e61c9040519d7a692aafe9b6a91307236fa514741e0fcf4b677c58fe714750dcaf9d9f17a75891f571a1037f328df905f4cc4997d0cdbb1ac5e513d9728d1dfc073ad5c23ad50fef338dcea356dc5b52dc39c9a1ab5b1f928beee37c29617118d38edef0ac51932d858d410b70cfddc31b3140f7da3e8b7cf2d87523b9ac0fba4d09da56309cd037c0acd45dd14d7d2bb4de2454e0a3a1e5f9ce01bd53aac77a2abb8bf2e8b8894efc23be8544a86767fceb7114cdc2e26bb75028b11c40ad),
  (643,[2,29],0x4921eb2c6cecf9d9aba7d1bf9b88841331d00d57d661525c1b95766345232fa445b653679ca06568a9653f411ed233d6130bd64fcbc0b6c164089f944834baa1b00c823820aa0344d31986ae97320245d8f79aff7c9199a0fbed611cefdc726cf34e1d128f1b214281098aad046eae8240bad50594bcba30108816812371bba26a4ff3f68c72707f345d0467682345063d00ad54ecc75f7a629575f311cac014b761e2b06b8da9ca0020e81e655e36d6c7de11f80f51c393539c33a22b5f220286f325e6fdf2161fe857e21e1448820ea322631fcb4c2bca2c3efa4517ae79bf7e1d1a3f7282586dc1ad99ecebc2e097a249e829784256a12eb5c3fa1279cc55dfe6199fb1d3dc9c23683eae1fc8e),
  (139,[233],0x67192f0811ca2c1b31de9b15f77257fd142dc0565ea962c35e66f112b49852e0a23cc045bf1e871d86d320e9eb184e631d3689db733f15bbd29b03438f5d397e7a50cccf4a8f1f1d5c205f7d638c99500fa6d70c589bbdf10adc553d147165489360d9ac79c8ee5be5628fa711f7af6c3e7246d5c6cbebe71264994050d9d6fce930d2f2924b8b0aef24041841d06704bcfa0cf584782618b047fc367304187ea08b2165093007852414202aec7b303be507076ad28d14e67b133a82d3b2af546da691073d41ac9a1a259c2ed99d0d8),
  (947,[2,3,13],0x2a8876a51676a9f52842505d58e66b151d76b8ec25705d9959fc6bab063263f484ec92e2f7b8c465cff4a3d237e15a6eb1cebe1b488b641b47aa738e5ab17098fc0e575a2a8104e20aa3405e49f0eb511c20ee44584e44828201ed5e975dde15b21a3fd8345e6db9de66fe7aadb8ccb8e16b139ccf53291739bd124bcb0813b3c947522321db0f85d015ab67d6616b44b0929eaa9f30581020b7386d8ad69f7667296e06cdb99b97605b837b4ef63328b4907ade86066f5b061a8010e5212d3990500110080e0111e340b1c4b54b573b956e97490a8553d53c3458536c470c4c664de44668e0df50ca180b28f7551081dd18ef3e47e62dfc2d02201bacc04b664742f765896f3b02a37f591529371501e6d9771c12a03ae821d3d44fdde6ae3720b),
  (3833,[5,47],0x2fc379f39284731537a552d741b43541ceaec9d7c50afba602c79615b66476d96fa1577f84a45f41f73c68a53af37a75ed34168d5ef9e69266bb7246adf1b1c495ea42def60db95f429cdefe4390cc3ee7997d012cf9712fce662989db58eba055cc86fa504eaed4feb34dc432bd71f52081ccf7a9fc41c7a950f20157d3731009402d2d780035a27a43ad7413c38fdc4e42467be55495bff796720406873c225f87376f05296ba56fadf0611d60e3bd02129bc40e7eeea1a4c3ea189157b1f6b1ad6883671c8782f461cf08f9d0e0d26fc079871febbf08628fb27b2a1bc99351be531604f7c0efa7e85c81ec2258c971460c765ce9a9c710c8feb8b57c528fad50f0481cb5101388617d5e6f23de79ab951d98503573f0e2621efd8a57f5308c041f97caf2be7fe0105255a86ff71bcf781b55e14dd114b63a0c0dc12a9c9f490951ecc6b503b588ec21a56299125456936bfc6f297956bcbdd6d1fa7),
  (101,[2,59],0x1912f84b1705c43ad8d321e9ae0fd78d7cc9dbc42c492cc254af7f9b4a8e82868385f4f0a15b9733ad12447ce2e4803ad4e8bc16373adfaa583b55da3eaf3bd5721de91d523b433eb42e5c6f0adfc48f80a6148ecf6daef503cf3e7c5810e94167f8fd87978f2268a4c8ec304d9a3140c5e1263b7d0e42123d9e719bd80a776741dcc3c6aedd79ae80916441fe27e4acd49348ba3ad587bddbc68a4477ffceb72aec6b15877c91e52cfa337fd7faf205448013d761ec43fe1cd73139877964bc2aa42053),
  (1879,[3,79],0x2343e3569a17a47f06e1baf5bf0d9942d16d485f3fde67aec0843d09084a644b77f4103b78fd8084f7b003d2d05e5f971b3a43377481dfff71ea935ce170ac7997f873b34f99dd6a9efdd96f4a15fbc5967049510c786cbbb93de8dbf926b75d441fcf2483545728ce48ddda163a379955b6291a68de0a06abf5ac5c515156ae1afdd51169ede716af7e6a5e2a4e00a5b7c18d46523a87a4bfb5ee72e6905ab5b97478a278c61f73611e2bb0a18f04138e82e9887b551e7e139f62b3ff247fcd36e2102ac3bff49807b5ce04546eb188ae8e53b4d25bd7b2a8b6a3dda52e2894c9d8c432cf0e4be824c816fc5728b9747cde8ae849cf171f78ca56be4371058fd7f91f29e0204ec8a7acacc682705190e36ecbfda1a337449b25ab0610b3113f4339b7fc93a742cca4904f3ba9f6617f41315f6e2ed8549c577397c7f6f485a20eb1f),
  (3853,[2,7,17],0x4ce11a836acb55218c2e316377cfaab3ab0950956c558971da9dacc7a3cdc14a582c4cebd2337a2b183311f3d6a18a54419104e480492e920c0fbd6d7e857f4ee891131fde565a9de07d35edfd659b31217bc740c41a576bf5ad9b2bb4e773a13dabb92f102e54aaa8e6626261415ecfd4eb18dc10e367f5f1be89ffbe218cba12405dcd2a0e3a39a64ea5d78d2f7fad924850a879b9f8da8e16150d90cbbadb0592768fbb7cfd80ae1486182572787b41f94abced50cdd0fa52713df69aa92e89e2acf46f5715f276a4d054150a0a47fb77241c658eed7c6b0647eaeefefd3153b6c5294f29ef20f6524179614d966e8d21f9c786525713c605cea265edd39427c8a1e6d291b38aa03f2e3456d442278b03e819f66c8d22ba1efb8ce1717df359f6472d0ef4df6d0d85ae9acba47572705aeb3ed9e9783c139f736c30c9415e9a711ac291d1b59aa6ba0f4709c479cee4ddf4e6670ed3e9414717ebd36a6967d5430),
  (1609,[239],0x244619237547e6672ec4b71591bd56dd9c884ebae0510b5a0a2786258cead26e4e5cc79a96d6fd3a9f755ed8c154fd30685c28f0e26e3417c40077614e0904b9f9b8e00b9fe464f20f8c9ad9067702c3fec7a279f56f4a0ec4e3c7094ff0c3492a3f6989314ff045d0c623fd65eb0112ea4acc77a1029b42f705840a0b59bd43c8614bf7a6d3eb75412a5b984069c05957a3bbf7e487bfb424d0cbbbcb857ed1aff4b04e31e80b51004b07622de54f02020dadb759b7e7d32e517931b22b27385042eb789805f30be1c1e95c51252dc4915250c4f8724626d629a6d974605b6cfd8d08f10d987257ed5640bf6d9c77aed2ded534d631934d0bf2ec6f679d324c78d7c6f9e4922bce37499ad8b46f95f34856b7d22904975532579b71997adb1a1e9877424bb2fe26641d7529e815a65cb5b6a491e39cd520febedd2a804ba),
  (2797,[2,3,5],0xe879fd8410b8035047f2f5b7b7610a770b90ab4f3cdd7904338934671ad24c6f813ce86c59c8ccb1b46342106b584402fecba15109522bd05725586f61bcd91268e02c457496ba8e6644130807805aa0416cba36900704e6f22ba7b5d1cd8518328d824f65ad1e1b99e84647ee3cadf887a1da055d8f9c60f577826508303919ae9158d01eb54664582147d9bdb8af5e464a77e00eba36d9158a9daa481cc0bf27ca0d78dbdd5f98f35b6d98be33469343a248f886b79f03e6a627a973c790bafa49cfb0065e9af61146847fdcafda9731a761de987314223b0f7b1146e4dbac9dae3317f1259f152b90405b4cc5b3b62a487241feecccdef5df99dae744826b8104d5e02c3e9f6bd8265b6ae78e7910b4108ab78d49fa0b74304d2e13fb706777f5921923f5e46b8e3a0ca37a2a85baded21ad3141ddd5d50035802f6b5f41503078d12f58ced2cfbbb9fd4617e60ee9cd99f0ccf6415c),
  (1823,[241],0x5cbf752695604ab5e231c0169348f881ba3f305ec8a4bbe8550cee7156ee4c98b2afe832d05ef16db59816461f931c91aedc40389efc61eb51f6ec0c5e77a44e100dd55f5f38e7a99e626794c7388a2bbbc5b4a074cb0e5175e1dcc6a4229cfb92a7d497ed98c792a975a8ba669d3be94c9dc97309239420c143288d0eda7765a56050ac7576c16ea2278a2bd160a12e0a0f69b3c24e2ca613872b951323edf4f63c681a3eb71b6ab21cbe156f2d397a148a1d54fa7cb0158a7e382728f537c30dde1163b94746b620a5024415f2f1934ff273ba4aad7931a96d8960ed0e08d7b2bfceb2b29452bfa2eca3136bf04ba35301f9d05376b8bea0f4a0a8fe55bfb4a563419da72bd2e60cc8466ac4fe39dc0d14ed2af7da0619974d7edaf8233ec31b57e9aa128e5e991a3f8bc0a17080859022c0cfb9a1eac956805cb716020ce8386e17e8081a7),
  (1607,[2,11],0x6da6d36336d6edc620e055daf700c691d2fe4a7982596d186834a46730373013ca772758f8f02c26980f3379947b056bbea010d04629f88a20999ea9413615cd8e395b7ed3641b9a9b352f05495071398215d18dbce3a27f9116ec907efc62f5ef84a72c5390beb50544e2c87353eb80ccd2cb43f703b678346d05676851a6ce168296a9da9eabeb50fc4633617e5ed37900421516fdec6ed4e26e1f2b7a7f1e7d5cc0bbe28d02c0abbea2f31b129cad57472feae4552283bc420d3f221b210d526a4190bb113bc5bf30400b1e5f1a83d086f0065cc478c6ede276150bc59449595480b030c5eba25492bc8c4a8d00e13656beb1afab7ea43ccefb8644d76ac3b4df64b09ffa3190472e4c39480963f59c9b24314d238222fe3b4caa8071fb80e2289dabd8c1b5eb4190dffa2e515c0a37ab4bdd5106a355f5bfd75452afe67ba2f8),
  (463,[3],0x6cf82de4e230a5090d666f691a8e569c4165335195cd2c6c34bccdce2f8f2564a849013c2bab926fcdc23ebd38e5e30e2c72070a0348e312a5de4db84f68def10e5ee9774a21915ce11bd2d3ae87774f84f43dbd82b03412d661b8220c3a6159d48247045cfa2c2b40f191d05a158333ea149475a6166d4e3f5586ddd88146431f4f26332e678760f9f52564ada9050eeba013aae5bc2a4a1f2fe8aaa7c7fe34ced824eac529e7ce51fcdcdbbaaa8d551d912c53d1407b6c9e3efe68ca45e99f9209142bb8d5dd1045b688d73c9d63bf8b88ee42c4991aa0a3be9f659dbcf20a88df8d15eec1a0c28984ece423ed5ff38dd12af316beedb5665bc3a40ae64cda0b1367e32e857e148dbcbdfbdc),
  (7451,[2,61],0x4a99352d062b9fe51fd4eebcb09c5f65fe742096498596e518439824ab39390f7128da4eac853ec5d206313173acf99e5e578dd42ec9b161e8cf75e6f553fc486e440a0db9dcefaffd17050ebc560fa78fd70f12b3a0e10aa43ab6ef977d01c3efe605fb391ad21ee4defc9f886f1df9d6b95086680adf38e112a79071e497ccc9f1f06aae15e88dba15cfa9ce3d1f23dfc267129516c391b5b505845826f283bf081d85c776cfcefddddf1d7b2c2c611d327d99707875b15d6b62bc22ac14193110d4ea1613246578aa6fab5c3fd9443424b83916b053d3cda867ebda3beae0f1162eda8ec79e7d514451e3d9ec42aac05895c464b1badb099ae8237757ea2ca065b49b7d8d3ef99b3e719abe91e6b4841503a14169b92ccb52524cb03cc414664b4ae65292a9005d582f8cb309619da9dbdf51f8a7eca4c899c6021d1859688fadd04e821a985d0317ba9bdb95f72f40f09a11e7333ff22ee4c119989391ae9ae3aaaebfe072b9f9c3110a2ea89c82e4494cc3f88830b55e3589672b3a633a6310cbfcbadd8891c),
  (463,[5,7],0x8de8235bf12d530cf460784daa4a1e6db8a0aa98146990ed11ad0ff5f9d0d893a41cf604a6453801059fdfada0594e41aa2dd88c2adde45e39236070d9363b72974dac33a2099d0dd72ee7580e5742021e47925179538e4af1776fb5b76e3ebfdd7f7e8de52163184ec3ba1fb52edf5dfc24eb917072db2b3ad5f3b41325efd831f88dd1d1d737cb1d2f9a842e3d00b701152f88cf28e2bbbe5a12455a56df3014ca0553dc2b1feb221b1b5deafe3388ffd50a0ec449b6e44116ab9f26502842786b0db017c03afcb495de2861ea693a401ad69e08300394c4c147a0aead91588f2b32d037162ab1df1fcfc680d1b2f22a15b90104ffba92231ed1c8913114fccad853d466e127c1ac8189df46ecc2)
]

private theorem batch3_ok : checkBatch 206 batch3 = true := by decide +kernel

private theorem batch3_len : batch3.length = 40 := rfl

private def batch4 : List (Nat × List Nat × Nat) :=
[
  (1013,[2,3,41],0xc602f19115fc173e089dfa3410f217f4ec2877442e9e877c65aeeea7b4251ef9be32a40a5396667f5b1eab89d6889b31f598f5bd8c73cb8fe5a2fcd5fa063e5b4b201dae66b6d03354464457c681d560b58fabcbbab5a4e0b437fb0032a966a6f1946c7314c7e4f7cca95c0e011f8e94234c64eb1d8088071f7f957df0bc210caa12c621c2a27f887c2ddb95e095ce7438da03510c75a453b410048184f571f1300d0ef5b5c8c701f3a9936b09b31ec7ea593213f2ca1c3c6d1857da0eef9c5431a518a7d873163c6fd627c95bdf6d6bfe1e6286fe24c426623e43eeb0c65b9c3ce79286c7e0650d6e6256354f60e23d2178764e11a231946b03319263ca6b62be7bb5e32cfc96ba4334edc8572403345b6b1ba787d38ca920a3cd1cdb0be5df9627f92efecaa3b7d43cb730461853295d566),
  (3361,[13,19],0x96a3e78904b0aa480f1440848c78808aac7813884182f32dab82586d764d1d349d818d2448e60c99630f32442b9b07262c644dc6c0393f338a10749a2805e647916ebef7bda66c6bed25e6968a3c0b660b0e7101210c7df4a6a21bd26689293548131a540eb3ccc464715809dee1c97ae00b1ebab361911c85d51c050794c28cd4ccae874f06784afdb401ee05dc242886c181cbabe8ecadf50f1cee45525d0f72d1e9128810cc54f91c4e7271a963d3ac9b1e841a6ee6267844353d08192a6f7680c315baa17d643dcd904f5d92225bd879c1a379aec7ec0f40af3b7385176dc1fa3f400f119ac4d71fdd4da59b374e656f9f37d3b8ca1fb5f3952b79c0863d9622173e8d8332822118b10ed4ecacf7a611f0431106d66a6cdc6010b0df325ac25aea2516c124158347960e68a7ea95536ded5641ff1dd7d7a57d726db148966f5689b9ab43fd057939f3ceba359b79c85b2290da119256c400442db5d504975af052543482ef12692),
  (2357,[2,31],0x184b12f5933c774e3ec0f621529ee1694435cebeb196ba8d777313bb7fb89aee85303769baacbebfc47faea32c35cacb520d01633560962740813dc8b3c9bd3d6f8d484d4e8eab6d3c212d9cd8c56d5eaa85383acee03caca19fa67c45c8dd41bc3ad7463051a2fcfcb71ffd61cf19dcb37786c0af4a3e7a8afa9baeb0cc9f8aec7219850878e93c7f76197c0b0b789d34908f49868a3c22a6dd4502895d74b439fffed56a005a01a88f695254a34d5660e2becb06ab42acb976f6992f75009542a695fc8b124f16c269f4ae9eaf5c05e15051d2e82ae87966635a49d229f89faef9db7b3d65810b18cb1be8e757f095993681045886e818904e3ef2f563cea5dc413247696ec6970eb6d3b0cc20d0583622b292882760dff20aa4f23b38fd0c5ae76ac2a1ac0a0a8b86712707df3607590342080fb1144c7e522409549815f7ca9b1044b7f1d11b4e33deae84d7641e7f0b378b2746bf099046ba3),
  (1171,[3,83],0x726f51a9b5a9a502878807cb60e68b7c4a5b2e74a512b81686738ea8c1adb63332e5f4f3da4ea8c2d9d37baf48eec92edffb1d5f6d04badb241756bbd4ca978f79d332e58fa545e6337f96b05f4306d7013f62029daaac35f6085c43c6bf03da90f38a579c53876dc704de9a4d812f03082efc53f454df485e85a5728def7b7ab8e7d86b013243091c1f9e2467f43ba754d1df695f7eedb8bb8b7bda7526ffa97a877a789ef8311d0f144714f68ccccf8b7230617f8fbc6badd30f70b60817aed414832a78d964c48100a39cd9a2f3fc1189ce247a920a9aaa103921580a92a18407f58cdadee0ffffb56b470da0864c6c1a07ddc56d913ca04ef92ab3388f6ad1ded341f6de0348fd8744b4275fed1d0d62f61a0485a36fc58937d0627aba00036956f19676167d8e6917facee59baddd82dba8e6ec33e0f92bd8a89a),
  (1291,[2,5],0x30283018407eda72f05de3d1a996fa21ca631a8a03d78ae64857805c95d11a36f10a564c8a4b87c3823ba1bff2a66f4eca13ead7850d652c0746556830a759d00757559bffa7c4f57bc72834a3cd3d875628fbad8ae45da61a5395ce11ed0030107753a31f5e8995e65b2f79de76d4d7ec76ff28db025c5ac4520f1ffaf2c26bddb66b602be9bb10adfd9169253c36e1b435763f6943cb89c4717444a40385db6f53ed5faf258f7fbacd59b9af45399e5124a420ca380d3681eaee41bb39dfc364984fe63d613b00489511eedc7de8224d222546e0ccba8cfe46e427d0ebb8e0fa04d229d5579b46b0ab57cc93a20b1e89360df95e88b3531d8af5e70236ff2e6ddfc3f753a1e47ee2c6521f81501578b1ce7fcbe6d51ea6a15d9014cc7d883ee0a084c5c32b100bdc5b8bf11700ca18bc3eec2a0a92ccf71a3fdd9e82b389aa736e26),
  (509,[251],0x12bb6ff0d0986c69728d8f75e1946c39162b7b1445341c963b7be7372c04f191e3e029f7553ef889eb06577f340166713bda3ad61323449259ff404c80ec8204b870e3051fcb93c6a75d6ebb0517a40b68e208853242db6ca32bc9167c1bce05274c678ba8ae10ea52c0f28d2f31bb8b562cede2ab9bf94d6da05b32d4f462bcb6cca2b8061a654f83c63f4a6443ea15a5c5f266822b9da7ad8c52c33d4cd628b7626681d67b76f0a96b57f0b423df20c302e43016a07e710a1fade9a0003389680436bbcb8595ef610d1029d5175a170f18952091ba2a4b26c9fb84f7c73dbfb049f3640a5bfd2073512886ec47f83e8c05e4ae5f2329932f34e3cd4f90b90adcb70ab9218709a25f4e3f8bd71c31452706319e0584d9450e744),
  (113,[2,3,7],0x1006ba50c191c3a3931a8d9c1d5c6f01edd603f0798b0d0f8d7c11a59598e9a4b4620652accef08cd4c1726ea937abe1c488e641f1e309e5c70f751b7e69d3d2ce4e30ddb02d44f915dd3d6ba385a21870203994010eba10117fc8ee1b38f4df724b70a7f6f1e7785cdb1aa1506d4a7ea4c97eab371874f69effade754bcbf94882babca7cc43bf7f636c87db57d486d3039c4d59be326425e3bf698a767942d04e5f0cfecf16a59051e9ce5a43ccf2af0fbddf3e5d1d62ea18eb4e01b156a29d3745ca606ea313683cf3a287059ac589aaec8896cba5c),
  (1087,[11,23],0xd5f69f8ac65259fa84ff85ff907d3e1cfec52578ee8db4f29024309c7d0907f31b27b0782825de00f34c9c16fc8d70db9373fdfb6b007dd8262e5271a3f668d70470425acafade56351499676d2ddf3afbff4ab587d452dfd4f8b34a94f4f759e7fd76794e38f87a0b7790b6e9f124fcde0b8d8d1169420ded1d0b26e6cfdbd3fc02498f839cdfc8dd688527e2d7c73275024c8113108f193e4569a6e5764052936c1f0e95a0526a7ae7f32a90522f82830e1b7674c3a76d7b7df9ec5b4f0645c8beec5c837d1de449195a1a9ba3f442fd9cd4f63385005d86a999a28d77b9c8db613d8a0a7f3dfefc125d142071a1b51f7a391e1a3f0bef87fee1021e810a8ae77bf99ca4b532056d3009789892b46c1931df607a321fdea00a428bb73928e67894cd7ebe7dac3c66b639bcf9215b4e3700571ba75281ea73c8d6143837ba),
  (223,[2,127],0xf802b1e101ea64fa7aa5ba2e763e7d452fe82ad1c93e0415d717fdea75b14165ba7b8d1ee16c07b8764ba16a00aa8e55561461c6505fbc501a97da461fb7a41008e0312e70240d04c56963a7277aa8349ec66a4dc0da7b4913b48889b8bd3a8f27a60e4a91c008539ffc70247caa2cd1be8d36d38efe508933fa448180d4337662cd5d78f26be68ad1517c81ea9cdcef2c7deaeb4790cfec4d7e50d518d3725fb1d8e75d977bb72b11c4d61cec8e3820b27a2501a69f299abb706f16349144b4e46abc247dd5867122df5a77df14dacec7fa3f76e3a0d13d0eb851d37835e6f6a5c9d1a0429d1641e397b5aa726955bd67d87db8ee91f32),
  (499,[3,5,17],0xe5715754eb3da9b94b562e46094c457577f6757287b03e535284adb08e83523d17425284ca80152ea7670fcd80ac081b4b25197393be1854bd6954f0eab6a0b917d1f35597277501285715732662465787801066dd135cc47cd81d9660c496d7f1d5ee37b1ec0dc47416727ff9a06a1a78f9b575a10408e699cb0d4dc738037352178ed56b73fb23a5a6e4728217392fd2dbb4749c25e40aeb75e20ebe36d8f5eca56dc955477d7eaa1e08ed6282376eadf34c705ed198ce728ab743984300684585b4810b973b81fe67038efd7a15f5685b1c4a1b352e76f4b7d26b619d6f8f68e5efbdc3f231b75954a3adf583353d88662feb805a9ab02952fd055fbfa49e993c3c30b73794cec16c33c08c5206b9a13cbcbe53f5305921a516006f1),
  (1033,[2],0x1e45037b378aefcd6be62436ebe4d3692dbe966ed69cb2cdd37c2a8bec0cd59e8c66a38e8ed2d899f0514ae1b04390b8bf32f758b2fdb6e8167a5aac56ff0187eb1f23e063af2ceb37a11dffcbc5a43df53ae1b5a8c6e9410191a23b983665d799c95169a0f7628d86e3860878ea9201de988940777d6dd67f1a9eac6bd07b25c1dbb2414589f3641a4968f6339bf65c1c912badd1b8c9d3cfb45306db48684bbd7bc36ca450dc7b21d8c8b4b99b5a1db0fedde6ba74e35a27eb1d5c9e3843d6c324d727ad3743af177918d64f3005f41f76fd1a5e479f4797559b890da7adee17ec25dc7f72476bc259287e8d463d9345909033ff285c0aeaf93839a2253a5a44c14d31f60ac96755c7592b5e3869132450b79455dfb88243aace1a9c4e4ae2f34b86e4874fc745df0d2e743667a0cdb271574f77f8e18fd28e55b66416e267),
  (2797,[257],0x38c6b54440c66ae0a183ab2e6759d5d8950cafff94190b7279b308b009100f5c224b2e265d5bceff94816d860b178224e588b71f17efd377eb655f3250ff76dccfabfcdfcd6d53ad36fb50ff705d1645e1ee1dcf1497df659fdfdd0028f186cf8a9f20bc3982ca218d3b4960cb88dfbe59f566ce19d2135c0014dd558baa56d750a9c2aecb6f4f611bfb215a0dcdbefc2e0ddf49049f6868ec2eaba771e304625c4da5d6527976dae49469cc5a04650bedff6a6500b7b4ce28d110bc6dfb96e42f0c084853c69d1fc1b0bc947776e30be08ed52d63756e9b3e55860abb93bf2e1413ee35cbea6f2a913b146df2d85056c6fb4ffcc1ac976976f74db94f044237801cf906abb85fc3741504386cce29c1a92e4f9f7ee23c78274d29d91cbc907e04f922fc798da5fde8ffa713be17110e38891c5ba0dc3028909fa4fa7c83f05014f985310ece13bb3c79c9a63bf98e9983dae3947aa7de1c35429c6e681a22eb9e03a10ea19be7573542dae5767cc300),
  (41,[2,3,43],0x46d32a3d44f897924da9fa018398cd96c4ce85c58f826411dcbd5fb51e00664f3e3856105382bb1a3f7906aa73b6bc16d901de195d09ddaf30a73fb09178de3fa66fc261aa2d636a6e26423a0984ff1346181b96897af8d4d92733f7a22c8c769f4c49646f89bea27614080006909041cb89795ed57fd7a4f2e21a86467d095c286c971e98772cf0a5641b7d8abda4a131a0ed9be88c30d032d12934af9af399fe92ea6f6f356d3f21f038d00),
  (5783,[7,37],0xeac68b871b06972bf18355e8ed0d183800883d2b28e91236a4ca28eb37125f523cc6bb49f166dc84e0627e07e7f7fb7f5f977e35b0bdc2ec48dbe9d0ee8960099b6fe7d7145947fa6f4a65597669a2f7df5f31002cf878f93225a3068b78441f29e77debddf9c81797b3616cd71c9c795a8d635f71d0c87f7713638501a971a98237b8e1f0d09fb7a8cb60909ce0c22ed904787a246576b664672f3349dba0d47a8bf3cd551d8f1d360350abcee21d903b8e18bbcf1e6949f51169595a77f710ce3d547b89e2b36f7b2c89138d126f3c96897b947ce334fe4b04dbe12475e750e819dbd0f378b00da94a531b3beb38f81c2d4c12425b301ede3aef41680a6366c79feda391420d38d52f5516a86b49b70a7ac6d16f6eaa8c3212f030d634f6c03ddbbb6117a4020293848ab5fe3abc9d4980b424f40d24bfb736227e3074684401aaebce13baeecd022a3d9dcad735aa9a6b2b0e51a1977a72ed59ad8aff595d257d65bde618f725f4bfb624c5e9545057c95ad35b11cfec2eb0ed71bc0c0516b5f9a2af40b6a6face0696087de940153367d32f5),
  (23,[2,5,13],0x114786d0f00113134cb0f1ac33862f1fc69ccbd18f54e3039267889bc94d37fe2861de551b329ed131967b4485b96d8e2104f8c94d76b0842d368535e34706e29eacd4a3633d963ea6de4d45556d773797bbf3b22f79120a489ec529551bc024ebf2939e35c3f0f1d778a2f00eb5a796cc07e1b8d3a478f0e67acf9b74aa92ef2dea10caa659324d4ced1e7c10fa1aa0b4dbf70),
  (797,[3,29],0xa773889c78c13fc3e56509e02ae6e54c60509f90b2e3608174f4643d9efa23bcecd01bc82134f84655fc0dacc67e7246926f2423fe33501eef75ace01620b08e8fb980c5264e43ae0d85744a68b03a750194ebd7869831be05a61a356e554f197ca8e73211e81df2d3588d1ce67707b89395c68e114543217c5d813d90010c2cf09d99f4d2045c4e8624cf60ae673b2f7f2ce066c33379ec835febfe6d702e47e0f0de15bcbf7bbd60ec546bf4e75adadd49428f18a26181f264a6e0385cc1b068c64722bc8a065303e46eda2a3ecb23fad9b6464bb790ce7c0c15b5e3e80718cc0e081296f5647adf3891d98907120ef8387cf95797d428c230be04a9c342350cd9cc0b9f0f49b78205e41fc0d40e1d551757c28b360341a56a4853eac8b10525ca9bc2e8f612b588d7fa7aa662dfea021740632a47ed105ed22),
  (547,[2,131],0x2b69187634c81701f4a3e84ebb6a103a6a0a6c439b396ec9d7d67ec4662af5211b64addb550e6a387a92a9eb61249ae22b727edbcd14529a2c0334b2b2941328aed4a84680221557321d3d7e2aa1a5051eaf82c40d2ebd03c96aa0fa69e34018cc421a413fecfdb1f7d744aaa6e790dc9d65a61e8c68e5a675909ce3fcdf0298e8a00e56ccfe4ddf7658baeb9a7744e39b6cc452ecfcee9ff9d94d8927c5f4290f26fcfa806300cdfbcd72755378964798c881b6f124c8a4e1d99c733f7bd12afcfc413f0e0d7720fbef689de6adf13c018cfcf73c94ade382c73c0383bd249bb0cf5aefd20496838995f19099a6331dcafea5c4f6da3890cca3975e1d8b345285ea77f221326c0b6b06f526ed97db94bb43790cfab41415f83fd7e13ff2485977aaf481f320618de6c5),
  (181,[263],0x143d9b2b01e5f8181dbb0e0cc99633af9b1dabdee3797b366797b331e6219add8bf14f9ed4970bcba79647b6d5d274d545f3765a88a1bfeeb7197de3ba8a0d2d9b2e4dd673f9350730a01ca28ff411c3e5f5872017cfafb66675dae7df0955860364c625b302b86adb4606ecc96739e7b5e14992d4c04bfa90c3fe46293d9395311d8d226ebfc27e1c2ec588baeaa932fb1aae264b8ee9ac15b73acab41a2a76b683856e84fc1e5c773848f8f951e02b6a44e3817b0b46f18e9270898f2214148dbcbbf86228f62cb71ae79e60939b7c5fa8b9d71cbc5cb9abf992ff56cae67e4fbd66b1b96b943fe818472325ce31b9b6bbba7022a23a),
  (751,[2,3,11],0xbfb976705f714d4fe8a9cc2885aaa7ea42bd93b2cb37f8e0fe14f77b53ab30da558047a1f1b7f93dd88bf0681a6566a1dbde0fe1148a6698573284095a0c5e8a866e080cc1355ef740d3febfb1e11c2f0f267920e46307e0e25f9e4d262b40b6b185be9a00d8e95466af324b2c5899b4a918a4f3207bc3a0f1d5258833252277e3f398912a5d3c6c1e626ec093936512e2b1a76402310964a4f24f2fcf777b0475ae1519f25b6c0519fc652b94711031041c6a546f0839d7644ef56be80e1a9cd9b38710af2647feafcdd2310a97286bf3bf045b9b71467e781441d8076a820e53457390f030f3dbb0ea45048c9a6126c68e36a8bd127e232c5851d593f441231c0a3b6ac39643ecdfa817051ed24c57b9d15b972df875ddf29685c8fe039e4460db0614071058dc7aa78274c692b5407230b4c598dd5fc829c2bb),
  (3221,[5,53],0x549fed48aef84863d491d07a5bfb3a25ec0f4ec7f6734a3802f95a068256666821c4ccde552614de470ce89f98a157f045d52b7ecdc818d91f49208ec652a59ac4c8ee66acd1cb82a0e196a854c4bf2f6e27d03fee5202cfc8fade03bc501aa1e50cb77b986fd89d0cd22f27df9a2e8117def4e25e077d58c522116be4345dbf1a42b6ee9f9b4b4f18c9b730d1fee6191da2828cedff624200a91007a199ffa80d6f3f45dd0afea198bad188fef25e18871002baf6a6c9f802e83c38287d397d6f027b52cfd3788fad20946c27fbaa624aabc22dced210528014430cd1ba920127ff114cc47016833aba0fbe88113022c77e2458f242f384b2a5454ea916fdd8c659a14935589a4facfdb5e9df64bbf0eef01c5b7c33ec8f21d96a707d3d9ec01c4eb6abbde3ff4f1b2702a52418dd0eca7393a7be52c8ca8605574510b438a7cac4d75b816addc77190ea3ea8f0e07e9c40fad8204e8a588a3f50f52c52ad729f8991276e117640ebe42bdebd74123287ffb1fadd0e304b5c27ca0d88cb9cea12ef),
  (383,[2,7,19],0x5ea7e641d312a9ccf97d08875375cc1cbf529c44835db13deac91283c0ccb9b699123149b74a529058ded94e07875397f84a5f175f13d5389357272690ee5def076973f01516672f64d1bed260b048050dc5326e136d65de42fc23a2e20f384c1450b7e36990173dcffe23e96bdee6898452be6c85bceb73bf72f27e2e735e81ac0aa2a7aba8cc7f58d7d349a2244ae5ce2872f8401324df96cda9ccb58ddb8b54f2afeec9e6e575de18f458576e95fbdceacd9b0402994e55278c6548e750a3f9c16c98904116656b07d6d16e277a9572ed38c15ad3e258ebec8a4d6235cf2289fa520278cb03fd8e20c1f52cc6acd90eb680030bcd7d29436cf25f1244f3edb9a0a0a05ef2e3bfc914a11c496ce08646e221ba0b07e1d75f7e29ed6b3),
  (293,[3,89],0x52a9368ccb070657ab64164953959191c8995fd2162852d588eed8bff258b239d1fc6f8cfe29aa05f1ded8989d69206a211f08c0626d5df7effd49552bf4cb593ca61ce7935830985f25e56ece010cd42e1ed0f50b4ee9d919f5db9726a09f899377c1d828a69e5c2d78e7641fb7261f107d3ad114acf639a7a77280c9cf669af9002ec8d98f99bb0ccd550fe9c4b661e6870d18e61078d9dd2e6ae0c3a413fdf526323ef54ece65c76deb0937712c24f6177163f23a41ca6aeab99a604ada2174b210f5d2435438bcf68cab23a1e3f91736f4158103161e3e79b3dec6172862473ae89897bc728003b4f1036a2fbe602ed7cee9a064d77b98547f4757bd9357cf2fa5006f52886f976274384f7106a64a4),
  (1151,[2,67],0xa92dcbec9e86b2fe8bb83882513a4291c6e4c47b4e60b8c2ce5af9120187e6e4e37955e8823f902dcab63fb52ee4ed1f14e5e79726776b327fc3ff98cbd7d48bbf0744db1fed283954e002d12cd98a1443bc5d06bb0e7da1002cf1e00b84de4695b9f2ba7b64d2d18a501fa90ebb7ee228dfd421958930f34de0e84740d0afe7578a1bcb327569395808314ae4cb58a13e71bbf0ecc6fa28785939f6364d96635b26187c33ad35aa9f96222a5e47575dcf1eb903cf0789e07ac8a19131ff6895efc23d518a5816042a353d641e0bdd6905741086ed11aff590519f0eecbd7022dc06aaf601041dcbdb7e0e51a504539f86c1fac181eb63d1e35c48c7515f88ba621413e9b8d0d6c619a4bc998a40bdbdc1554fa258dbba3dc3e1f934227556b224442a1fab99c24b9ba19cb33cb98472e1e7eede5141431fc7ad6ff4c9398cf46d6ce022c7251a739ae966d228453e8809d677c04),
  (479,[269],0x823b703359b5ac33e3f84c647b8ead004046e840e1cf407bb1feed06a89dbb3c4b4d9f567395e8330070e0fa16f69a0ebf152a04f91300f5a1954e55fe659e95c6b033a87742f81d65bd7767b08324669ce00a29d3d9c5fb0c68fdce708ffbe867ac6657fe0bfab75ac4c5a44b76f4ae2370a53772739eedf6e7bf6e6d401595d3d4a492d3320ce1540202de16974bef3e90ab052183df598b1755c7fbf5dc94410cd3324497b7a7708d0af71422913f08e2cb3e80074405a44eb25e6d29da45f695d5417175e6d019e9327e8c26dda4bf7d9746e5db9a93fe9db2fbec5e38cb51b902017e51175d6a97af8d70f3beb33ec249443b56f6166b8cdb00e04f87d98d933d49244024383eec403845fc8b351233c244dc0bbcd0ab5d7f12623f0fdcbbab2fb4714de8555312850),
  (197,[2,3,5],0x2a62a05c154a9d3566a6e0608c5d9d0594a7c9806703074049fb0b022ab65ff081a96c2ccd79d0572dc9fecf9dc6c163d513768d79e15b12c18e5e42a3d35ca16bfa1d246d32cf43f3b6125bfd243614736b6c319f14a25adcee585a2a00893ad03f78dab5300e802258d0b9b90b17301110cfc8ebfe4ff31a593dee4292d4e45cb474da827251de340a34c63b1b49e9b6095ddf76d92816e6a2e12796b70577434f4fa5025b903e1c3e0dfe200f99e5b0801148ecc72c5ae8d49409ccb28b29b894dbec08621d286cd4679c4f1bcc3a59229cddae4d20d00ebf0e745c002646758a406479cc14f04c13ee9cc35e6fed835842b943b4e9b0a5d194f4a4181c8506b),
  (739,[271],0x14eea20f8173bb636400d841ad0de71f7c2dc3e5ef77d78b30fb12f6f197bee602ae080133b9b999413082d785a9a83b4e40d14d9e2a99c1cafdfc048ca24fbf9888e8a04da702eca76844c8e9ab1426f5812b1054372e3a3d5f4241de3b5ca804f604498ba7190957a4d3e38df7b2c8baf9556f039a2cdf508c3d6f890abf7902150f011187e94a0ea9832f4a36df782f46a83f2622894d8ed56d555a54a5e611a254dfaf3a03e63b86766a0d2a864678d79669b13a6b8d1ee53a0e2f1f9cdbdff27e7bf3ae7ad6aa0f4423f5201e3e398abc9dce1afcde0bfd344c5fc1179c6bb13ee51315c8d23798b92de8b370e4be5e303ae4a4e6c30c36069c3849bad9af1919a34206621b11b2aa07f259683c5c8a337b8d85e95ddeaebc7495ecbe8863a299c0bc20a8a1f28e3e285854c46e6fec885537510cc99e8a95e437242c805b21f5),
  (827,[2,17],0x8f41acc54e2169a00ed9a16745ff979d76a44455180c26f60ce4c4b1ee30aa932e0620cf51061ffb12a04d537c7e1c372a8007ae70453c135ff77f86cacad4a151b349ec7694516be9ae1f51764fbc97bf6d1064ae5db9bfff49342b50ee4353f79c43f5a3affb21ec74cc5741593ede3cc6b32eb9211cf3d054db7c848f7cf7326d4f64279a9bcee474f8f052c4ab8ecf4453c32dc45ade853d86c23f73000b7146fcbd8712e6cab9a1efa2c8dae405c7af573587080918e33b3af1a3436bca189af5ca905a850e5f27538d22b24ab7a3982e6256087e471b1daba6b998b4a7afd32384e57da5a0507b8301bce49e0f4201a9f823f145c9538dd353ae1b0659bf3ba4fc1c4591dd1820776625f62189b90d94f6f66bc43cfd06bebe3e5c2e6f4697948d4d4f126abf3507c2bc12d905f4774e47db78eae983905dbf3f1b75739f698c24c6b53006c9d),
  (2239,[3,7,13],0x41964109367485aa38f00fc43f0a9ba5f2db16bc967dda734aafea5db0a471544a9abfdeb22d57863e42e7ea6327d41e7266775af3be4fb864ce849ce929549e987e70030a3619b7afcbf5047644e2fc46875358ea1da97ce8eecacf91e78d478271c35e5ca4daaf5cf0e01f56908c76dc9647c37a042f9eda9e3aba9f4a175a99f30614cadde094ee019755f360bce99d0b4de8657eccf35f4b8ecc96afe6bdd4f80fef1e88277e321731d945de4608c078e2a587bbb4ca4a33f3de229d021d6fdcb4bda39b34f2247ce5f53aae477df8f3f36f173240afb66be3ff0ee5e2991e54625360654d596da97e79a1b83005425181939011030bc1459d104691642b8a17a3232de86efd06bc0a4085ee93027b3192d712b64894d061957bc29a4ba2b7b0629991fee0de4ad9dc1566ac00d6bcbd2efe5366dff7b6770c424b3105bc7845a7fab3920495c26bd76233fd36ede5f17684227657ee26b2c944d284aca828dbd3d5ebe908142a7434669ecaeca47211240fba607ff379343096),
  (829,[2,137],0x4a0d60795b90208fca5461e179b9d10c341fa8b72737af3346d2d37ba6ec01383d6b3e3e9e17275dd87c85f4dcbdfb0d1739634ef765462e2cc5809dae102c33fd3a99ccac43180e05c3392b30c1324eebbac78b37921a1a65840de79759cce0b547dbf7158f85cdfda1f0afaef04a749e7e9710705881e5d1cd0bfccaf32c6b7b55765490b78b1bc37ca115fa0a9859908034cf464e349b444831356677670b0c10f83943703eb76f448185c9d65af557c325c0eeb5e593001198ed8e38723a38ea2e07e63989e0322a2d79e3f078de971c6a2d901f9f7a4da5b818956ef70e3de16f9950f84c35ad303b528c3a382b1fc0c2a4843132ac0c021f445492548d1b9311bc87177c4a4efe4559ca695783951a0f3d6cc015a7831634007cf024fccb2b1e3b8445c47b4dcb040d5cba1a4fbed9bc2adf34c9190d77a14bff5d44f35d111006ad471cfaa1eb2931),
  (2293,[5,11],0x2cacce8998ad8820629e0f06aa9d6a117b5a5a70f1c446d2535bf132c94fec3ba551438a97fd484ce425862dcc95a80dc3654a28beefee99ac0e5b6ced4d5e7fda10bcbe8d5035681e46100a5b141c7c76866357e360c10d7a8f1d188cb6e38b1fcaa2361baff0570d1446afef00c4b4f2e6299d4b529c7cac934c99b0d2ded8b3d59719235d34f2941b6b8df6541c26b6c7f44f6c5f4b8209d6a4ed8539bbedcc584501e7a0403a034b679bcd660051e008d37799e408635a8227e21b4f26e9d783cbdf119531a4aaba85686fee21ef768e9f72a735046537f428fed47e8c938bd3a90522eafd6e2f8695f86bf95fc68e5f088ef0e3f3d34ff5edd4970b589ecbededd6f09d2f638b20579b48892d9f2a451691dd1f94a4cbcd2caf159efe0ae063649da007765f5f0adf2510113d9c0480ee0f49832ee3ed6f33620f68a4464af56e7c712035de7bcf707c0b07ac80b40809eda23aa092dc172aed0790afca3279dd45c0843c5a751522d9f372d6fc09e4ea1beba49fdccfe1fe5e3c97c66f),
  (1979,[2,3,23],0x142e7ba09f60ef08eacbd9e57a696f9af5e58dbe876da712be59018a4d0babb735c9591c7d85b6ad5c9cf4c072e3ed79828ac964e82a595a7a2881194cae44000315d61484dacdd04ee28409926540ffce0586b201a526e74500fedd0760ad12d9d055377bb21577badd68bc2839d52c78bf5537b01228fca7b4084abf6851473aea93633045e7c899421b86d19768710f12c3396ac50c7ea4a4e2fc2ccaec70bd55a1239c1e46a72572ae8436b73ca7472d482a638eb62a51508ebc2f3df7de59c36920df6884dcd8aa48dafcc90807d891a1ae2c6d81df85925957d2dfd608f718478d24a4eb7926947f5adb5a9ee1f59aeb0529d3a0560a7a7e7f30986cbedca110e48fb5ab0a912f8ab697f54931231a1a1d90dc5a5f48e5fd9f7a9ef801cdd7b91f47a4fc424323def21b4362c51272db77fc643705d359b67d9d2f64d52480e3ea2967026772e76a023c3724ac88c3e312e9725fe0855bb13d4557e34d4b55c961f8e1e5bfaf45d380843e27a4735689f8573a7c5c1826),
  (1949,[277],0x749ce0516695eb671a3f4598d91a604c05b99281bf5a118a4c2978cba42a7130c8a86e3e6df9ba90b970f7f00563561ff69e2633545ef271903f093be6e424fba200bcbf971260100868a55dff902afd29bea2a3b4e7b9a67399caf14f88b721816074950b3fd0475231af9fe4a0f91abd37e22bc427978f44cc51ee13eb34960541d1f72ad0d6c5fd86ae64d36ea11a6859e463f6fe8e0cc282c2c7724af350179758ecb08e1c192855d43994b8eee0b9072030be7794c2fbd37b97a66eefc695e5b958ae8efa3755439ce7135b58b6f7ffd3ab17571c4215cfaeac2ba4c13ade337ac34aec43cf4a65718a4f4bc49027a37f2584c20204323fb069b521fde4d1fb3aa08c804dbf27769dd04f82c45228373da6f81abb216369f206201c7da8be3c5b26f5ffb993d82a9abab8486339a15edb9ac950b1278cb0e407ec5356c075acbab73b23a70168db621ec53ca9240e756cd4c01d4a360f633a850303d5a179558a3b43eb9705120ced1f273628719163d67989c3f002c0048),
  (929,[2,139],0x1619711eb1be42f74c3f3800cb411b1a485701df459a1487bc8cec6549c8ce0b0469c2defff3b957bac4dce577a6ad2b9bed1c8ef27210c074afac366fae6e11c2a0d183539c1e3a662ee807565446e9898f2739caefd1e3920ee6b05fd0425f6b11514ce7d51bd4698399aa0561ea9cc7dbf109caf9f1c96947dc28655bdc7b38cada3123eb63e4ef87eecc8cc7491a7940acc4de48b3852af44b2d1469240611872904572be894079e6214af3c09aa52d31854ae5b86f024dc2165a7d7e1a8c6bdf7a8ff5b22a23177dc0b6d04d88ac84f71f66cfbc50a0739558b43a9e257ebf5505d713e20305bd5646060681438cb48777d406928101131f212c1a4847c3d0864e90e865374d88f410ff5ad3adec2571f906fd6ca8819425cdf6356b608c291e4c67d82e55881be2ab71dd7ce351653006a901cc9a9c2666ed08acec2a3008fafe12ccfaff1cca64b73bc7831e91f6ebc2f3cdb09),
  (4903,[3,31],0x10082c59bfea4ae5aeb1369a57ce6c44450afcf1f5118ac10830e06e9047535d210786261fde47306dd7d5293b3892561e1ddfa99c3be611ba2b3bb56062643d4972fd075b9078be62181db252964f00dd91637176ab0bbe216de82666e0465525877d1202774e70c65e85a0b4e2f7c350746dc190c9be1b32da554aea185acaa23531e47887c2e14bf281b48caf78b626d692989c6c8553d94752a8bde99590da6cc052067985b4efcfde7ae10b1842ea36186c881b9c6017ea29dfcc25e3317308eed1b2beb229ccdf9db0ed8910deca531e10d0b1b0a02a9cb264fc49a097808eb8265b7e83da22169b9e3fa5fdf50753fb5b30c16d63e4edb9fb68c9aa25a0c38b4b12ba9faebfaf4a176bab01cdab18b63916c7649091f0c7a31ca51b2f8380fc84e3ffb436025702be76867362b2763753a7e48391a13240929448406e89273896ea2555d0cdbfe1e5a3d007a843ae3595a25576bff6175c679f06ad96f04cdea9f81e257cce46319176d0c3ec88a74dd91cab40d68c7b9d0d816cb151c0b8e336f2719b7a4222a54ade6428e1ac1ecffdb9173fde4cc4a4e0269eaaa272f39c50f593feaa7ea54b27),
  (883,[2,5,7],0xbf9b28b6f2b465638118091346e467f30aad030dcc063fdd3c251c5fccec2c5cc7895e841ebd0c2730c83a0304258a53a50b75fb3f8081ab357eb9322b39a5f58ed2b7b7fdc1c0487844169c6cd139478e62382360dc2cfb9a43aba3401daadf6cde8ffee43a024165b2367592a6ddf733f931e63a6637a2b5e2adf9454fe69cd967fc0af65c18c3b5f88868009f4914533c104e0df90ba7e604a0ac8df852d2ba36b4124399c0043f7ed8693410fe0d090ac704f1b721cee13678e3cf34d6e1de1b1dca9a349a0e6de49f8bbe3dd1b8cb7cbc367ad9e3f010e70fa1cdc437f20fa56819cfde775bc15833e82d62d837560e4d67d1a1a570297a63263dfdba0037bc3b7a5ba9777c14c9f9e5eb877b479c48952f9ed926b84a768919f51e148a4328928e93adcd11e6cdee8793e86a06466ab9fcb16a15ee49384115fe2d475f6c054b3c48f80a4b5b906a81ebec466bacac5daf1b5cc)
]

private theorem batch4_ok : checkBatch 246 batch4 = true := by decide +kernel

private theorem batch4_len : batch4.length = 35 := rfl

private def batch5 : List (Nat × List Nat × Nat) :=
[
  (13,[281],0x94cc29bbb603d4803d43f6a56cb7326ef90e1be2602ccb2369f9911dd72565d028f4fd0e98fd1b326539143e7dd305a36e3ac517ed6888127b6b25f43fdd44d03ea7ed40a17f06d0b42c3b2300428450ccd7051168714c3dc17a7aec3ea1a7edf51fe8939a2d5b2d0582c82996d2162e85c7f20bf2d119178252b4c4e8bc90252a7f),
  (2441,[2,3,47],0x2a10dc7c60419db4304192915047f8006fb99c118e3adc88a86534bb409067d29266d402698e5947697a54c856c5fa1cde75ec679543fe7abaa3a342378a2fd0e5a13bed504e1f31f15f21b7d012ad124a6ee070ddbd12f23c0cb629d4101e51c3a91ef8d72b0839056bc81244bf4c6813f3b0f7bd783bcb2e711e4c75b650afc44511eec72cfd97029aa92c86482286244aa64e73e6ad3fe16d43dd517ca56fe3d1363d97b56bbee4082e1a4df3ffcf3b84e2270e23fcca0e1b3721b1d98525b0fab263018f2db9400d755049f464b8709c18660b3454d75ca3d1510b005e68364829ee309dc601569da0abc9e432f25d0dade6fbb413ffe3cb693cb14545649b20abd3ed7c494e6b5a57af0d50577aaae3ce79102375e598114e3bfc3040687c018914fabac97c0cd12335248ede19c1359897832e335263565acf88783bcb6a5ff1f68a7a24af40484901c7beb066313b31ddc56c77df53e64a7e41ee30a3ae9a0817a038c6df460515340669b5e62b66676c17a78e9b5ec8367fcadeea8ceda17eb95c8e977f8b302482f2),
  (6703,[283],0x2f008144a0a54f5e935c6f1d2de0e6ccb16862313f94d2c38b6fb6d72af11e76412bd62954084c9f0e412e795cb220f241bb112231712d8c84c8193bfc1a64fdfffa749060bf52cc8e7633b212ed1941b3bc75836c82f148ffe1a9c77d3ed5420e977ef568aca0c5b5b50ae425b76e4187602322108919b71f65f15b190c87ac4cf960867c2f5388d7d091705c0bb14568e1d4977a40acbb591c93c2e54625b244dcbdcda7dfd16a28f1c6f39ae2ca8a4e427480620c27d55e7ba006a3c0280a45443a27a9a96b3eb451304179cf30e54ff982d111b953461f0f902cca8a870600f596146b7c4b93b4c66a5e969dc0d527b3aac04221d1ef88a2dbc759a63a7242a65eddd129a717a586106ff46a743d65d096f2b690ab0f6ddec0c6381f23c862c75bfa064ec4829b069c13260621951f6ccb4713ad55d22407fee8d7896823589b652ec374c369c643299073c25403e4044b79c399a7bce0658c226d99d9f9a8c7891bcbffad09d04bece1c73699f04c4bc6cb841a58e45df2f5efb8b176752de886802bddec3932eb36c852846854ebd9ee1fa0ba5ac03a25491d3eda5e4cb8bbc4f39113c8f853e221b9cacdf8cc220558d425aa01d3b9a2f9f171679d7f154),
  (983,[2,71],0x15ceda870d3c71590cedbbca0d4700a55429076464859101576f283b819b970fceb8643988ea8e50c789cf7ae7dc0b4f30faa64591914c421ebc68806507482e6702b1e10b58b7861a0dc05a680b62d229ca8050d2588d21f33534fce745d53618cb3e59cbc3c48c339e7866a3f6923edc2c2b79aa0fc1c5ffa30c650d51db84cea7725a2bd429ccc3f2b368757a93275fbe1274763521af10089cabddd3a05e04e1827d7c5ecd4c0757212ccfa12843811d364e44d8b3f55b1a01c2f3ac5d7475a8cdce6349806e10767a1d954fbad14330bc48e62966d4814704c5c1da2f7b7ef2de1d03d9b164117e3581ad84b39c2d0959f9165576f981edad8239d7a2e0e4359701abf0d8033d24b1be5b47d0c4b713479d2320eb7a008df7836dc87c3c2dee387190583a98c864fb9da3a92bb22b7a51fc3bd07eadfde582b642f8966f44789abc0642519b6cc89cc6fd853c3ea54b1382735242fce9bf8267598dc70796),
  (14503,[3,5,19],0x22f8e982126b66b4d3ce06661ce2263523523374d8787d765aac5515403cba168cc1b47082bc3187a840556eb1ff8a839446921ab4243d35d55296e07b2b579fc0acbf7c7ec762bfbb168e19ae636c918aee303648ee0855ba86ed7a026925c2e63f8f6aed40bd6aa7bc973dfebc0daa8f003bda90ffca38afb13259435dd1b5dec2a2d47c2b68f3f2485a71279079dd17a68f8eb7628efe5412846c830539bd231d5b12f0ea324829e0c026a642affd4803dc9608ec24b4649d79fe44437547b1123f4cbc9ad49e14c02f1017b13f2776ac3fd9560904c1affcc937bbd752dc9c62bf588338008d796499a78d15999784e6110b8ba8f1a64e23e6028c88e6ae15e2c88aebb08114fb6a8d393216c5f003df0e531bbc92e7a318f630e493f63d77092254e05e91171e3b677eda136ca11ee834a293fd36f164338edc9df638f5d0ee3f7208ad1d56d3ec875beadec37a6f83771d7b342d29183087e218d779849d6bde7e3f74a6ca6dabc34ce7ecb44d8ee1684396a5b113de2d3bb293602229d7eca4e7b621254c8f7fed9bc46fa4ee5d57923f4346a50acb918a1b9d4368398a2530c1d544266903380a2f2c6e17161a219cc5355bb00ba0bfa8f51acd210a397555fda53e967ee988309f409f99ee31ed6f486c0b552369bdc1b54daefcbfccf17ef8dd1b947280e8d6bcc),
  (11,[2,11,13],0xc5268f162c838b9dad80d434218246e02360fd5f6fc4b244063d22ff5d966d84dd3825ba624587f5f5486fdbb16e96b916016e30a080de38dea301938646593fa4f4e1a456df20b8b0fb6a825aa8117795279333c479a4ca1c5c909299641f1126e3d1cbc9daf596caa39a0c8698c1304639c2bdfb0ee437c9a38dc),
  (2239,[7,41],0x1fffa22039fb40c307219f57908ff05cf7c4077bea736a1bfc20d293732df7db2fb11c31196736b103540b5c2581c5bee3fb31c1ef2f47f82063c8615fddfb4329098d670f73231d25ca3f28c6a53ea450fc855fb6e4f58729b52226031e07b410b2e61a8c84cb287edee397cd4b854a101fc706c016d1ac69c07bc368c999b23d4458048dbcba37e235fa2634b59f350fac3af302020a26acbee815d67bd843c7df207a5d43e51392d2c75c43c004e7790b5db6f74ef9ce29fb7e8c38617fcf923ea52a588c6db6d2fe4d0f64a925bfbeb656b88b6ee9f12b1035cac5b0f0d57923b63c0fe1d929770b96c8c1e4be9f3af192066907aa06f17b1dcd77ec01ca5d86d9de06fd75cb99d4ca9e7d0bc6f3c6360be3465de561056aff498cbf804fc19e964ec93f9cbd7d5fb86de6272fad4a5ecc5094e3da53b5ae0ef9109ba64014837a2bb3ab7f11ec776a8793ce8a8dbde9a5d93eed278bf085a0383f32f849489c15226a59eda589d631f151a4f6e76c91a26e4677473ed3686b0a1c5d15ac200f39805c057a465ba1dd2087445d4),
  (1123,[2,3],0x4918f627497a4fa6f38cdede01969a52feb37111293bd15fd1199c1618e5507c2a4df46dcd29661aea9fb1460dd3078d8d4a3fb5a16a4e393358cc176377bed6b751f31d8cdde7413419fd3a91ff36f6102fd7a1db5c12c8f3a9b2c9e054d20009e9b04c4487572f90cf297d89ced6718c86d308940da6d0733393ada0e4fde122d13549c98cbddd2ac3a736089d24ded8ec93ed53bac8409ffd61276e3963d575aff1f8abbbd2811ad2f508de7445468ae6872a7bc807c1c705a98b048ab014085b61cc8db35f8cec5bf990a3f0a0c00adbf7ecafb4e9bf0ec263c8f5b5b3637eecc74318da98fa4b21ec7bd70068c8c51f198379a0049b89d8480983e7c9ffb1295114af3051b2a2df50f4104961545e365bf4e3f7c26cb5fb4ffc7bf2a43d323e3f86cf985979f290a9444b22f039a9ded1ce02c76f5eed2c7a87ae6c44b2cfc434e8c96895ba3c2eaf439f1d232fdfc04d00a6ab5a9d7a6083c897ccb767274bfa0912078aa4f7c68d51ee),
  (1237,[17],0x172b7e098d622998347704b4f755c86fded596022c6bcf0855e53907fd7ea30e6ee6b9992eb085f506ad2ded32d5ed9b2431aeb0e8b06f85a654623fd0c1d3c570004b7657dfa1957eee2c3972af1670f1dd724c388266fb028d67771eea3eec225f77f20d5e989a69217599ff7307ae819208512c954036b4477c3c1d6b0be19cc52670360e0f950caa3fcdda05a545960d7544f22f347c9d6ff51f26ebd647f72415983ad3692081eb6469968a96b086248e9f60526eca28e22d97fbda20c346d25761d265107c45caa3fc2cd2fcdeaa17a8c0e3c3d8d0437d02380c6077d60e2b9948dac49c9bd50429d4a59d74ef0cb757d85c66cdf10ff4723f9a96037738ddc41499fa18f13870d2a3068df626fe2c11ed74c17e50abaf2e51eed8031c63c101378c5c6e9507ab3ea8c9fdb63ffc1cd1a0633a89c983b35b874f0484089bfa27bb3fc3dbc234d2ff12cbcf978f797f241544a2c22928bd433f7dae161c61b4a50f22f0bfc1f5698a7b28239475fb96dd2),
  (773,[2,5,29],0x199953d1a0e97a1c11404bf761268c26dda3ab33819a0cf49033c41d2886f9da86f89c355bb03d0386ee3292af6c6a6c4a003c2ccdb0e5af50e3c515dabc13bd9ee6fa50321785206550af27e2d73d2e1535ad9f80bf4138bb0c46bb7e519fddf5ca8a31d25e09ca92f95e45a72723344981349463a35f628760e69ae10784702f6763b6248e0a020c82cd11538831abdb90b1ed62785bcc56e08dbf1269e5068fa884596938d0b73ca0356c702bfb0729bfa98aa26ce679bd0d377d07f0a267401238bde580c5381248f9368ebcad3b1472e516cf323c88062da99afa9771a97c1279b083efd378b36fb0e6421c92415304b5f981118e0f5869e4ca2d8c36f0c0b0ab8d000f2accfc1bbd906225d7cf1864a4d3cf6f0ba343615b3ca6485efdf6e71d9413448ef5cd346dbf5e1ea2403062008ce1f0a4a911c664bfdf46c97fdf7903639e4bc6076f3057b1c1475500c93ff155dcfa4025fff479d7),
  (3407,[3,97],0x24eea8466431b378b5dbddbe522424f2f6c76bacf789933f8eb34513498047ac65b920f400a67c70dd8180974896c7064b243b5b91df12a9173a3e2f57f825b555659ec1482f74674e541f771b78fcc52a234a9bf38f71fa7b66b63777a7ea1915ecd4d2b0153847ffd6ed2837b87ea37a469a799e0cd215c4622b6407c7c87f483a5b01f20bc94d18048f1937c7a2ae0b3e9d4969356e04e127e8bf6f7cb260b2424cc6e5af7f6cc0219ad4eb6ed3987744c6a28a7c6fa5ad81a153653701fa22fa9591c8a1112f3dedbd05de23188d8b567361e2e688cee60b93972237297866b16cd2ac047ec131a03d8e46e2ea764ab692461e596af5f630343690434beba2d67091ce4e5879e25347c85e066ef378f1909f5080ad1bdf7b3ff116d9842bb48edb81b3d5c6c0871184769f200ad78aad6b6b144f0935d5f60f4a12fb9dd69672fdf43678f43cb17794846f38175f0ba043d770887c1f7d1f8d14e2201ef315900d7e303b1b6d96c6d8432ca9f11261de8e7a02cb3784edd1e12093ebb9d3e19ed1dac0b37a70d5af4f9e370bd78bf6293236178f8b1e7057bae8903ffe655b383ab9f123139f5691e4),
  (2791,[2,73],0x44f0cf90d72144107e19294400836a9aef5af4ca9f4ff7f516c48a2060543f1052e64c504b3c1fdbbaf4af5f7de0bf1550968f73f185600f83d2bab2333a9c8ef095013915bef53e2112146e904d49a14317914ef46f6489a986d506ea51f10da79aec2acd2641b21d8bfc1d4ade5d335bee71921e5a371e1dff62c520bf1de0bb4025ace608afadf503aa02298f325bd72d995d04e811947911af0a770baeb4a3ab3908ef988bb8d314a0aa91934a4fed6909de5ad4b5c1aaa9c56a2dbd99b4dd13dd5119ed9f9b7de79e615efd55e47e2e9e7c8bbe716fbace74a92318fdc8ea9611b4507316b694193ac833868b2a2fe477ea4d1b2e777f96975a780bb712885ea359ffe36e591ec986b602af75268cf25c1643d8741ff31f45587563221f0beaa61e2e08ef52d10a004fbe8f312c474bd36c8c059f405c038e6b6dc150fa9dbb13ede0bbddd88beb60c490c67007226443bddfce41ef32238054782c5e35b9d3f278653a036842a632c2cd2e60dbb10e948c709e7a925e4b586df71a0cb07dabc801b41413092cee41304f94484d0a171e80200b05e87446fdbfa8ffe276a66f),
  (821,[293],0x14e29d7c64f7c3445a6ad9ec2ba14869ee51096d16c8084e05d3e08ac4446cc2e0334caa5371f3abfb4cd43ff4da5554630399c3451431d3feb01f5bcbe008142750b0354abb49a7ea1bc738cd180d7f3e90a37aafdda9c5075aa43de7a5a4a85f879afc774fc24173e5cd95c702879055d8d58df1bf5bcf5701cb846cb45e7647e6288e46105e221b30d36a4477f50c224be52b6b2b6a4fa5330207edc58eb9b18ffbbb3027d5f9949bb5444906f925c5d0edf56629579df99a08f09d257095117e1751c33fef093ba476cd83fc10c7d1763224d3b327659a1ed3d30b12cff4cedd9ada536e524ea07a81d304a60fbef97ce1f29d63915c1527a910c4784496c0c44ba8963dff4b959ec17078b6cb9247ee72f555ee377ea82fc0693fb82e2fd716a99c8be670aa2bd11951cadf2fd4eb5634413cf4c0a21b55334fe0f6e443190dce6db2c0ec99cbe43ee30dbcdfb4e54e4caec2bf4835ce4ecd7b4422601bd54241),
  (6131,[2,3,7],0x573abdc8652f7ab9dbef63ca6d9bcf0dcf5c9f6b6dbc11312727387ded1fd441101de8b726372fb2ff41511febf15980864d22302ca9a597db59edbf8e740256a619531364c501137975d96c3d915d1aa7d6f845e5c3ada5e07180ba7b54eef6f3c4e8e72a0d256a06341b6471c16667a56da774f5a8e5639d3b5e0f8676354ec4d97b492b6c21c19baba2f987891a3f8da1b7324e54223761ac0b552c5007dc9b920aa8240e26ecb19ce2c61fe3b20e42c7a778fe10c04b648d094e962ec3985bc8bd1878706b666f5b20be629d402a600f4693acd3d6cb14506bd12ed4573c7b92d238af0e750a0b288d5439f1bc080056c5b84993e09e704f21d5fd8102abf3c5d231917aa11b313521b9990ee77f27cf7ff0e5d2f1b4ffa6ef62791115a36b74349eb77c64fc03795867d34b2f42b7d27f99071fb99310dfb84e4b3699682f9571773f4a91650376f9e5e9da4d397815dea633cb52cf5b3dc34841a5cd8da26dd5f1824892f1d7f34da0e7065bb0b721907bbc73db4f47f6a533637a2cf547031406c5e64e9d308231b6c67c6f74fa91fddfcd2b3c77c1a4cea405e01fa99050a8acf8725051374ec7430ea45ead156182abb044914383cb97a7c3b6abe15d53423fba520e9bad6c5ddf53a2b),
  (8389,[5,59],0x3a600a365510329f0c431baf86ac54b2ff73b8a44d6f0b9f29c1072d8b99a7f7c7d7211be1b565ed6778742bcea325a131d2280b13978233dc7f8a68e856a3c829f2576076426ed471b97e517f4663adb0766f1e0dbb9c2992fe612bf0a18e112f5db690edfdf173494f8ed1e526227d20e7250a653235a5872fe7fd8364f43b2f93bdfdfe2c09631dcf0973f8d278dc88981062ae82a78eabbcb5a17f9d6db3469a8d4cf4ab33b36c037d1246490bdddbb5fb952652a02afa57546c7da06d1e1e40f8d9461eb790e371fdca1f98756c8ebe98ca7f107f7ff3272c52294cd747f511930fefc0da8fcf46dc9d3b41eb1a311ffe83024bbc7addbad8219d733ad12dbc034db0793f2bf1317c8c96f541829168b593e343fbd448e4de22a2b074d0be5b76b4af7fa502e0fa1cd2cfdde5580fbaf6d66963d9b813abb995c98f8c37184708e4e9ff63ef88f0cbb804014ef0d25f3485d23d62fb2992d56251e60adc373b1aa879a3a78c5485dc55bb3c34580f4fa7da222eec2ab8264ace1c897f8d89b8c4f5d6b9887a657ebf863958d847af5f0a4bb90d1bdda63905722ba0b20b87f1059f43dde7ebb7a8b1a79657720457347d161d731d14541728e6cf98a67d8e05ca793132867ef3894a0b07b9c766a37083879c904ab161ebaa90ef1d4dcf3),
  (1597,[2,37],0x343e5f26d81a7231b126fc77090035ceaf1a051f7e0a6b0bc550b7ca457ae00a0b36d50bdb247c42e6a63364e1bfe34dcf79be5edfd3c9204b1a6e5d0f8f6a90ca4743eae6d3f9c1575db8dd4ccd2b454fa99cbe4f023b01c829d3aea1d3fa808b35dcb45832ada616c67dffde98830c9d488b5369d687d69d937e701339608488320f76d84c6adcc575342074af266e35c07cf938bd116da6786112577ff351627b678e0da2651ed7c54ad49717cb3d11034bfbf65f5e35006133e6ba0ed93b2fa4f4fe7c7525c34ee3d44622ae48ff7fc164ea74d1798e670a7b466fe2c36a5b612f93dc7e0425689355e5bcd2bf732e88208bc32fa85d781202bd494ee3a1752a795296973e195eb105dcfa0ae1056219d0fbc6dffa5b7465fd8e1462a3a01ee049f07262ca408437f6cf7d664bf7e46520b18a34161a3d57fd9b4f42569717cdf82a671d2244b5802b17ff510871bda7eff44291cd86339d7c0c60712287b9a255e48e969e1164e4e4f0aa07ec6ce4dc9cc60024eafc30545804f01153650abb63018df05bb1e8e4),
  (6719,[3,11],0x21aea2c89bd0de4d479224e3e9e46b2e97addd10e53e7b480fe2e7463c5fd93f80ab2b93d670b9bc49109b5beb5b4406d98fb3b857b6162d5bf84169a89f6cca3df21939341424371038ddc818d5b4107eaa6c2ead8716a0dc221858a2e54f8e93db94ee60b2fe13014ba1eeb81d38ab58e57c241c420ac988d758a398086cfd8ffe5e787407ef8bf9bb3db751e5122734fe9e8894191b7c5a2535daa44b44079ca4d592a3a9c31d3f43b607243623d252218537b7c5062880515fb2d776c9e754779c3c96f4c109b91a2bc7afe0fe5e793b898ad12bcf5a9732f6007f2dcc455b0c6c88f4fa64a724c32aa0c07ddb871b070ee1007353aeed273db792dad9d6c42d42880d40071fced1a7ae84374dfbe3e63e55c04f0bd023746ac702a08ed19cb28b02d23f7200ff2bb020422a1f80507f2caa1b45a63e1f4a2d65c6bb9902b53d4e77b0ca3b6859da6d3a04eb826b3b1e053e07d8ec5ec28b2d808373d70146ea0445a5fcdfffb9afc3184df8e262c448ed3fe46d779ea8daa0bea80c05314860fa91de327c3490de8641f67a8e2d60f1d34bc8ad090e9e6763db49553b97c7d8b9dcf3e4e4718c351dfcc83af7a85317fee516d4124b05e846601a72f458a93489ee088d582e85f3d41ed115e4e00f1513e80f9bf7b7),
  (1151,[2,149],0x4383872ded58b31c013eff36a493eaf81abc334b00069f2a852de9996600d3c8bb815338d6dd127e68e0df30258e3eb56281aac56a2c7db6d47b099a3b7d434fd85ebca0691a12ff45a118676f52f6addcc809cd6dab676496b9790f96982fad336d129143257f4ad043fb9c6edfada2b33f70bfd5cca27ddc66354d610ac4e04027e432d59ec2b2d57faf12d35ebf8c93808db2d4fada4defba60911b09055eeebf8844a4ca85f30c2ecb3daaaaee8b17b3cb0945aa791a65e1d9532f5319071f79938b24e15c0b9c4a2b6bf027844a197d54b773ac9edf42e3006729cb8d0dffa1ba5bc829172acb53fea47f8588ded86550e439fcf7a74d32303ca94bfd4a60e7be8833995f6c61658626d2e6416f6d9e117e01d5c5081d5bc41ec0d246c06ad9db1f7588de18e1dde7a0647da70ec06f9adab724122ee0d1be52ad51be729f4283a9e808b6bf67b84b654c468038a20efe67a037e4a848a0378b2b6fd475e1b5c93c633047a2458900ed53e3d33284bfc5dde387a7b4c17159),
  (1493,[13,23],0xf384c8dc8257b63481b7bd8dc160246b0f50c392e5f2308c5e855a735cdf2ab422496e51138566728f038a1be309ab2db7b60744472ca21767d51cbfee8c4d0f1e55c289a7b971921cd4ff0814621307488518bc3ae9d31a010976791abca3e8e5408fad2919019f1a75b37ba1299c919adf56ebef14737d3a12c38800c04f9685ce2f319dc417638c3cd4d0666b1fce9e4e7e9e4cbc33255296a6e6daa737981644d27b03badb2372e1e1c2052bae4945e5a75e077ded22d3255dd1e6274e5ed8b036563516bc008936de0bd57a52086db1e4778303d7cf0c33d96f39a414f63a6dfbca009d124c98d3a6bfdc78143b27a4badfe169ed61b574ba204cca57238c6fd925c5228703c9f4e2ca72e91a1cd4e27f54d1f6130a8ea7dd2a86f66a11ffdadd3ae9ea8afcacaaa35e1bd987c2e43f5040b602f7679d807739208db4960433f2a1176a7a465f991cecd418a1cf1d5223207ce243e1707a17e553d345c4871d5b06adbe051861625f3875880e44948b7f85117e75f76606cb0ed55ca591fdf6d3df096070c5bed),
  (983,[2,3,5],0x126a654954ba9ed0b9ce1537dea98a40e6c3af8b02e82dd9dfa6dc4d27a2d39230da6995d4ba8a0e60209643a0d13f8954a8d7d84c2bd43d18a4117a241372dddc168566fe5013432464baa116d7ec52b225d37f1d55d4c67a728ffad561adf75e31fc718c114a1c046ed18a2c418abdfe9dd3dcaf059522b4353af5341af968b6f001019980ac328ef4dc2c097bdabc581b1105f5a86d5da92c890633c329cea4004a6e0788fac0a660a5e29d4825b2c7f56b44df4213bdda8a4ba81e9015eca7195169e556600270d57044578eee4930c499786546b53431ae9d9015f1fcfa3e93e119b983954dd6c63ff3b92f71413b5caa972793776a0a4a6d9b92e7c2aa89a6ebf6ff8edd61580bbb1764539a65728d66c752cd5b401603e9aa1998fef2d1c456d48c8f7db2cd0dc8697107a1b22e760199d07e380d34d17dbd14654ed9ad757701a497b82ed3f42bba1ae66f0e3e73fd08d29dc73723a57095769c34c1c24133995481d0329ac30b6685e8f30149d30a6111),
  (31,[7,43],0x8e55165432d6acaed0fabfb4c9a74fd4f009c732121c07fc45ea6990b9e0792821b2a54155a0e0334af261d847bf3145cff6fad31183909b139ce11b4b540dc05c292869a19f1392e6af76328527fc1008f64c34a4d901ee0b244ac1e2084b581ea83fb8eef676051c158eea2549b2a04dbf718056b2b78a2b485c5e0d7563fdef384f5350138c4e1f0f83e27edf0db6a75775f6c8a62cf1de3d069fbeb0da915c18f87c4c8de0be56151dba6b0113c4eae2ad10880f7aff0e4aa),
  (5351,[2,151],0xe3a7aa8e438a1c31139e9205f21760676d6bdf79bb216653beb994ae11e7621d00007368d5bc96b3469c2c84295a0c14d1e01970bdd99fcdf83848a8171387c07600e8c4454f14b88f2f9fb26beaca28d91cea42b89609a5a3cb383355ae8891ed7d34ec14061763e964782378e2a1d3819e7b782b5ca4f8d8ce5afe37e0f67ee423c6843e9653eaaac9368b528070c592632d727ef99bd9844ecb6afec2ada3e6591bd8e86dd92325ad8beedb3db8e045d837043a9c17c9d4078b6a73ca703e4ce305edbb8cc295a9c4da686666a390ac3b0a266a175ce8de14121abbc1c920de7dfe1a8a28ff711c784dcdc09e82bd25ac9d6427015d3e8ef40d4556920d60365aefff32ce76444dc463051f355236f7bc54d6179e36c527297946053ea1e32d573bd6673df6628b5d6f8e32cd1a4f40e0c579e989c90ab09c5be231c8161cde893a5de483f46435cc8b24d19702dd7326d31be97ce0a15b30125e45d66a4f32005c26e44d0535c6b1b466014d3904953cf06cdb56e02d182c4d250b37b61abe40ccfc65c2c1b10237ce343b4772f839bbd7fb250320972e9b5e753bb8f1fc67b18ff3a502418953824c295f498341a03081de2c2173ca9f25d0363f5a3a245af9919cbcc1bb313a4fcaa42a909c0f8d36d0b),
  (839,[3,101],0x8260a8141c5c5a28c4f0ed5bf82af1ab4baab8d5340a5e3a08bcfcb7dc1f9f0b43cc5527e6c9dc3479d5fb9f97af7e46c8798078ca1b667b59c472612c972fa5132e53c0ed40e2079dd414bb320da2994f3242fdd95dc29bb017c4a3b32b724e2cb80a637d82e6311782a16b39085678b0359899f602590d942b838d807b432644d303a813bf9d3e70913f1234d213f4d7ee6bb02f5240ec81899185fa46db6bbcf3f49f22473d94b84e16b15c2030115987eec827ee2aea51e6d082dbd3953f3ea01ae6a37b3ba3324755f52e12df6dc099d3452dd9ad623582e50129b2f3109a2c0d61335394ad02ed33a2bfe8c470e08bfca23c6c784f61eb5a4173b9c718f7d907d9d28060cc2088f47b16bb2d2ae864cc5c286982303a4772e5ad7ee6226eb3a478752e1b16051b818cf8cbf42f63c1dfff298a484158452423e3b6de5815247762e507c6fb1be399c52d6a0029afc394cb5fa02534aed8adc1968e485cbbee0f741e1d6c13c67ea6c9985a2bd),
  (331,[2,19],0xf6cfa1e9bd1d87f348f633d48e23f83658c746dfc1a2850cedff953b11bd9066713292647ffdbdb52e078b49d20c8ec6e3bb37fc6115c7581d8a4d9c1d771cc6b3bd4ab75f0c65745f5452ac11fca743f2f413022cb248233421991f5da4b17d7db38a0cf3722ea7dafe6eb8bc62cbaefe7e105c3e6d9128872e071c4ff335d1f6b4ddf887b08035cd0ae585c20fe86e78be6f986c445acdf7bbbfafda8340584ed73447e507e875da42748916a42a2af100ead6ed1c77ee3bfe8aeabf4214bd259ef5cb0f530357457dcbc283080222d9bb8955c810ba2b9298abec059d5ac900fa352f4b0725da1fa8887f35bde2623e8bf7ad26002103b201c5072b05d2782c2feddfb23a03c8e86310ed5c2d8d6cd05626cc47cea0cecc09a6554370d8a927a0f7bd67fb0b0f241d3f832ae636dab8418ac712f8cbbcc5404de686e),
  (1487,[5,61],0x5f1212102f488867b5217b2ae16b21df091ad7e7e043a2ef55e697147f21a541029fc02a3ae40fe3062602cfb67d6856649cc81be6992d5461dce2834e91241ccb4a36d5a5e12f972793950a16e003676702d08e29b272d60e0c0e693b2a49c042af9e8b3fb809e49e939b2dbe0b65ea6c127f75c006eac9e05466f27a80553ae6d663e8809262db342b4102b2abd24bd01d2b7382ad9d84e914d62a5fb1f0b88ed123016ec0eb695870c394c998c1b4007c2d81d462850e4c0485672223468fa8c2b55c07478290a6eb950da965df100836001f380751f8bde41c055c97fea11c63add19d76ce0f6b9d5f3e360361d7932ecacdb44fcefb39527391153c20c0974b9370a06c5365e5330e8cb95464c25cf4b3d27c8448dc466f58a654a64c7625989992258628893d5218ca12a31dafe26fcaff851f914593ed847f290cec68f8ac0584e481c8a695377c8f13108cc21a920685f5f3f6d023e29a4e53566e8fc936f96c0ea44c5d68ea8e4ff916b1c0089b8c4b31866736fc4112c44fe57d88e5f2905ca81e651f87e1a4acb48540c591c),
  (347,[2,3,17],0x277744c174ed3e13db5cbfde9a4f0f7a887ce2dc0d010ee77b8e3a5874ac3321ac16d196ff4d7773b47b4f3fb46e226bd92c4d6eb279286944ac2c2991a46f2197c837fb8b1a38b664e22a290a659f836dae45f9f6d95b249d659c2e43c2fa05f905c752c2fa6935f0bfa85f4c8353eacf15a9db6673f8899bae5ad3fdf84db9e42b1f85f26d6a1e742ec56b823f62bd02b20cb778f50d2a794e207d82b111735926ee902b9ca335d4a3363f9259891c3a9fe81ffae6c811792f36816632f497c40537ee8100c6886302c0f432be445a0686f3bdf2a850030d52dcf5fb1d93678dd61bec0d0bc00ee49d15eeebb874065c0dfd92af23ebc1b6142bc5e969fe9e98788cb8b097a0bed935cee0228f9905bf6de3eb2806e367e5fb96108751dc8ff8e9602ec9ee1355e03b3a33afd94d75166efc00a3463bc28374c4ddf6d1408f206069),
  (397,[307],0x466ae080fcaafcf7000e6e19a7bf56421c1617764e34d8561191725b87ed3fd5f8c8f699aac9ca0bf4ac9b86239595255685f99705d365f11fde8aef8c8391262dd6693367ba959ca3d38191922774e8c58c0b9b575ab123e7fafe18068b8be6aa51d15a3eb67f8c58d624506b36fdf70f44eb5e92c8fc9edd48d461cf9d07f4f94bdc05969b38fdc92fe377ad26e6f6a53d9b1bd2d9a70d32792a9370b64e46e313386e13d3f8b59fbc6a24b8b090e008bb420870a274055ed6ab9b08325c47d425d1e30d3cc85d5b5af38efd9dc05f25100398ff0bf3fbe17b4dc23f5a4643e76719c0f25214d1d55a3c0d37593210bfb04ba4968f6988858335c509d3669940962505f96d21042e24fb64233c37d04bbdb5663295ebd7bc230949fb26ca1af93114e68a8b38ad5f5064edd44692036bd66f78e743699dad85cf604c270501ab00bd3be94a71e920ebe22),
  (3697,[2,7,11],0x448213690a05db76c2cb51cc8abd8a7938f54c810e91f442b7d380edcc99bff738d1cdcfaab0e57a8b825a84d7ff3b6919d1018dc999397707dff2b252888876893a3d057026f0cffe1977a14e1d9c26a77c720f530942aff66cc31fd9938937bb79becbea626478141e406c7b9834ac2531a978fb3b9827a0dfe056d92db2b1ae3f2f9146336feeab789f481ded0013d496b8a6a6bf680ace836e7bfc707888bde8241fdc829e0831e5bf9acfa5adb36ebd909fddeba7130c60d21759e55eb133f2186a8b064cc211612ef0cb3f62164b1327ebe638a193c40b367ef36dcf8f07f7eaf1fa07e7dd9504d4d31aed0da8e9728c2cab1c66ce12e0d4ba5df59cefd581441df468632260891da6b5893eac92cbe7ae91e44272866ecc823d03c904fdaf8bb158d6394e05eca3a1cb671940b7c84ccb3b4d988cf9df6b58b373d09e3087921e9fddc001bd5adc57bff18ebb5671720bb4187edffc7607b3ce1400cece1492f86209466825a7320e8ead2b5fe0a31eef90039a2f81e0c435152766129540072281eb528035f6c9827c9902edda5bb743f0265048bd5de9db10852ae09bc5e5c1c345282daa788ffbbc23b85e913388b25ed4111c3c228ae20a781003562ad389939936564),
  (4373,[3,103],0x1b98e06b5e0ba0e4896accd52319d790795aeef3f49aecfbb2e460d014dd1022fe9569898704e889300866656f57a60a0638f1c23c9ec0e80684792560c1fc6e920aa57fc0e46c230e1f1c930ba1f21a817d9ccf21d103eae604f20ffa6d7e5eefa1a330fde0754a945e34a0fbe762bfa2b42835bec1b9dfcdcf082ed310749ca4b15787f2659a9622896fca0ac6778b32051978cc14a5184c6eae0bc1d13d2d6d60c6ea07f06d9a922fde4048e20d018c9b8e0e1b711780f426f712689a1b04a1a07eac43b06f90a35881d18eb502ef5aa144a4c52d5bc6938566a1fa8d5182aeece7e00b256e6f1c456eb4d51a8fa0ddc35649865289e831094e18546c7a18fe025851d1c517bb42a3d7ece132546b174601b28a0142d3c92a00dda346c6e9b7b9ff9a9e4ed1cf3dd42e77b404d2ac050467147bc64c50e45e49ead2493acf7af46d53a0222ff3ce8c215207fba93da151aee54fb4782b88e98f49d00519458399fa4869d48a13efdec01318f245ea60bd9e035b07245c96d010aaa0d82a68cbd02b8e3c24072868ebd37d2a54910d84a5f75085e91bb1e430b4c54394f34a2f6d4c2fc00e68e16c35697bb210e01321fc8e67e5b48da7e069a33cf07de6ae0d7f99e9efabef7087bad7d387eeef66e672fc4),
  (2441,[2,5,31],0x10cd60acc5333a7f0cb70dfe6d5a7eface8fd4735b542718acd135fe57d1f319e15374afc11d57671e9b4670c0757e6cafebc31e5907c31dabfed660fbc06bbe3850e5d18ef1fb66b9a8d349a5692fe75d8f6a97f1a89eb9b95dda20a6c108e96ee3215102e829373616ddc3a546b63daa1fb4cc60b698bb9a6f3f0811382895651b6de6a929f6b9ea475a3013045cf39632c8e040009aa066c3c1e530585a20bd6e8a164d5feee1e47ebfafa37fcecfce125588c7494fb9181bdd19f5bd63115ed592b1cb359ca7f3156bede5b9561ed3d2f5be78ce11c62f4841c784657e4e6d8162f2d912d21a263bc66de4cdaa2b1fd0682fa82bb845a5ca2ea5e1235bcd1bc83d6a868fd43901d60c31ddf45702a383b2bd131380a9f4c21eb82b9e870f3a7d44879be41c453187e617d49a74728dc156dd10ce3693300f1ca67d32ad19f59918978417b7616d1dbcf050a13a41691aed8934882a7f96e15f9b4793f17eafb8b0f9b63b65a6db1f9a362a5216482deb37f47ce463ce7655dcfe3a90c6af2ce26fb14109f151b13434199ca89e1e4404e56decda1704a2c67192543590a6367455fad85b25c0105ee1ed0d36d9fefd99944ef)
]

private theorem batch5_ok : checkBatch 281 batch5 = true := by decide +kernel

private theorem batch5_len : batch5.length = 30 := rfl

private def batch6 : List (Nat × List Nat × Nat) :=
[
  (3881,[311],0x811f50f793911829eb813551145f0223122dd05fe7a08092ca8a79eeac50a26dcde5963fa2c0adc9dadbfa12ed7535eb8e9a3e0e9f7e809dde04263705c871a3479fed9b4b426cb98dd0c06e4ed1667fcd71edae3ea741de73a4bc91b2e3980f8a2034189fe11decd52fb3e0bad224d5d94134c41ff7842605f2b44459e1ee1d7a1a4a427bbaa9d26461964e3ffaddb62dc8a7e4e9853b7f0065310f753979c07c16811207af320df5d0cce426870efb0d4986480828620ff239bb7c3349a022d424e048c59633cfdc05d1d3bc13e69c03b85a110329d2e277c373d57a2b378461c25cc3d5ab3052840cafa289b16e4647fe5f1e25a344c08dfdf164881509f25db381dcacf340b867935cef131ffb37e24e0e05cd74c7d0f0e9b5eefa02ef99a0a8b807c95706985297898f06edb54fa663e4019f8ad92d7cbd879725a40e623da1000eebad86a10c6524922dcfe1e1f8dca77177c3b4ee40e0c165008778ec0beea4fe155085c2d734316b86c4fb394ff700a99f7134d77bed65e476429195f41aaa23992e3610553a3138bb3f965d189f7b461995b3c44d8c302cdc6d52b576fd8ed7a4a4da27a88d41dd07767c39e53571a80d1a1a37aeb329535ef3a05e037ea7422c00d2e338c9bb2c54d6b5d),
  (661,[2,3,13],0x1724df24549f3530b72bddd47f3914a01fb256f698e5a7ce4e1cd6337f9b8ed176af708e1270a7efb83adc16e76818135e897417c7457020427463404ee4be1e744f0c0f5e354ff09232140cbd8b146b037c22c25495468543d03eca6ed4d1d2dab54c1ab695eb0d7559a583b9beb46c221c6b3f43dc8fafd3c2a9711ffe622ffe34ab8cece446e690f1ee87901fc479030449b1fca3797f5c1fa52f738e04a5e5b3c29a85f7c81147a9a3c60576032986baff6943fd127067f92592a4c5471850839359b21128311cad449d14e42ee9c2caa6180f75d000600fc67e3c7df2daaf33b3c2bced82c430c31e01f9d9f7c150ba36cf1c63f33d9fb5f91e6b917b13cf738cfb272621826a172c1eacff051887627139e99ab7852ad0056776c3f4350f1e23d4818feda91d0c01116baa783a13754bd8cd81d8a4b64415cc7e592da7da913d98487b0d8aaea85b8adeb8a0918ec8b986ed30556e7dc7a3e7c92a7c7ab462f06aed00fc9a54ed11dbba1),
  (853,[313],0x33a2934ab37843a9f70847e6ea94dac4be72cc0c61bfa0d74841219978e1526d1336aaca56a0dc34703f63960d405e23a77cbedc12dd6447b23ea8b9a4dcdfff6d71444b22765acac8a5163ab15d315bc3e679c1fe9172532a39d1a1474083f1512f871e71104e564de70610ba104f9d0ce0050c3163b8b574c98836414045a733ba676750a1307e87122085ccbdbe8b8b0297013c1022d4b02a5d44116ee06307c3de528c4b3dd4663bd10641c362979c086870b9aecabf101bff0f0f1b4c331e9aafc67e55c43f9b948e942dcf993367c5b8d817ffd5b58187a367fb754515f93a7d4d1b5811192f14b339a8015a388082acd0068b4588720f28afa98d79c5721c0a22e8f0e18a6c23b3ee81e64150fb6f7c0fae749a4e7312c0f08f8308def4da7bfaa7b3d3465442421ffb353e6529af4dc440c7491e8cfcef1e65f5b4db883d78dd93da9119fb4632ceac90812d77b9b3b8546ebf91a7b89c7b5b3de6d9e8806abb9a457ffee70808e9b60081def78da6d0b2eb30d89b2dbfe477),
  (3923,[2,157],0xf35e0ffe0e488f4505f74b7b77652e53c40c7127e71fc9282226106e4307103a89c86342a3e46584dbdac34d081c10abd3f614fc6e996576bb9c6484a570ecc72f2431ffccbc19d0e0c2b74382baf94ca26dfe43c9eec28cd2b06cf7a61ceb3d5b0f2cd2f7c2fc64b68754f5a33186db1f1be3212f7b515193d65519568b9e31aa3ebbe1a56232f17fcb588c668d07d188fd92127b32640c1567170b56382dfb97e244a8df61d5687482ca1b32646b0f9952f250ce36396df69bfd96b97a159e1dcf700d01e3da51fec6dd2e7bccf66a977298ee5ece36223aa0c8a5907fb76733d58d14de894344225a173a056609efd5916b4cdb4f0a5388dcfad714a38e98487a72e43cac36e815c89c931b44a40ca562dab3c74d4a76daf23842de4ee3e78aeae3485f64328b2e8b086747629cc0f270dc3b9a7028192a29b0f6c207ed482435138d66c560b46be8ca8662866d07b7f53202a6f001745a296a88f6ee68812eddb69088b2d98619bf89714b6085e7111b1273deab438fc3fe0041677fe0c4458621cc46d216ac9b160952b1705a2483dec4d9b1fda6a10e0dcf4943cb51e469e79715445f6a9834a57c599b08dac2605a586401e9abbbe7b0294b55f6f75b003316affffccceabe032e0c79f39f2df91f388d6),
  (4723,[3,5,7],0x882e616727f7ef7793a678a6f5fd619381454e88223d25c848dcfd3b9e71da98b7c7fee381fcbe2c060a558cbf3427288d9ceff7ce894f6395941daf83f741f7244c3ec96e86b809bce87120bf65d7d00e09ed20641b221c83068c2de1ff107a4f61d24f8029d2fc2f6864c624c98e52459af1a904a8ee44de001df59103123b393cd0a21a8bf3dc81034e7f58b528794cf908f44177152c3e5f63970b10d1d7129d3b17af58d7faf3f62d67986adde89e7440c3a24c29d9be56478c3599d87f4574495a370826a567d89abb6bc6d47a1a4f6daf6f7543d4010a1f5f0bdedd4e9ddbc10310f22510c3c74979b7575ef65e12780114ef5f96bbf85162e5150b0984940631c8ff30674260c4c9a4717b061abe15364d02974457468d60cf1e77b288377a8cfaf3ea75a1f1028edf21e7c13dd41b1f3f4e3e20ef06bc9796bfc82655842aadac80b85560cece244c29c5325aec76db3c747108ccfe7b78a13d6012ecee2af1e20b531adeb50fb098f72f9006784e11ecd71418ddedf1e47a6f66068580b44b6d0a88ebe0b2669978279b6af2b540331e4b074b142872ea4de787bf42e384df489559ba51ebb8a6c7240b5075d411149ce671348da5a7bb8790e2598364d05824f56299e97b2f06a6dfbbe7892fe3bd7aed9cfc8d63ad76558506197),
  (1549,[2,79],0xcb03c1f2d7577d566d0bdafe02e2b6cdf2dbf3a9e551700ecbe22571e2b456a4f3b36c93b97045574a7ba874dbdea26b1ba17968b3755b2a282b3aae39936f38619b285a29c1578c1e459ce612750758c41ac0f0f392f0afad3d457d2377ee977d58b4c843dab2d3394efb08a8f7ec88c8ab32dc9fac633228da259f0b3c7b5b4469a5d38c0e4c6866df888f78eea0e041a7fc2035a129d025c4346dc6c1f0524b117ebf162d19ee1704fcbb7735198cf3bf68d274d995ed8cfb03a0f3ab73bd38784290c97e10cb5754138e506b51a0f95b2dab414543a84c3b4e41db90cfc29d301abc616b8c4f15229543ac6172f4af77fd2720be226f72f8ebdb1c09aff8fe2ef850bf467fc3e4f249d808dbda0bc1f2836c72255f7dce8c578ee3b44dac1817d958db5e4a8b289b8d2032bffd8b1eb02ce50fb32b41c67083988c79d85b53805e50f38bde557d5b235f1f2e8b28551e56438d449c0505c1f3fd3d0ecca95ed50626e977ef83eaea8db2aa5deea7e69188f19a32917fd938e50526c9f14add4cb26057e706648f67cfc6105f94570f9ddb1ba9d3da57ba1eaed4f4f81fc2eacea),
  (1163,[317],0xb6b65ac4b7ba57bfdaf3b3c1a8fe45ce127bbdbcd75c44a0e84aca5f9d6a01b67f1363424e24f704c1a1dc947aca7e9b4c162db43f94d44265c6a0d523b7016ecb270ee84fe17f8f30a0c0665178c13a666118d28c37738b76bbd6863590797f6cc2f53ec1918c97700224d2fd2f001f44113846e27cfc8d9ca876154d687e8517a9ab28ab240d758598c0dd5466a13ec510ed35e65ff05929dabb51fb3397032ad7b3e110fadba269f297b76e10f8b04e0ec048a97a0df4fb119754658afaf16d80bb73bca13a498600d1b9571a69bc70ad51556378e743380f7d2e31e02e8b2b34d93e65907e49bd2485f89d01a76c9ce083c0d38cd500200b53f0b57a8b4d74717a4c08e13270992be53e5d3ca40c6ff7a9d639c4a43fabe354a468577c2fa1c8c1dc5c80aac0f1a9e0c7328927f377cbaf5874d2e9c868b7c4aeb2bffc87025134320521b0abd3ce75d531f5ba397463ba6c5fa04f9cae2ddd54fd4133a4daaa20c5ff99ac83e65fd5552ca5052237001735f475138f95b57def884d29db95ed083652e03a66179a0eb82a34273b034f5f),
  (449,[2,3,53],0x2771fd36868b6a4991e6c99f8d28939830b823da12078d4660e87b61e7deace956ae60c3bef8dde70a89ba3367a45530a00e99456abecec46a0dda8b467153859715917ee254aca4c903f8559ebfa57d82a2d7e5b2ccb643a8e9ea3c4c1f43b690114c07a248f8fa800330c3213fcb543b497cfdfe1b87c81f657086b0fb1d5fdcbea36866ac3e011c6fb9b46b90742d9665df53b3f30209c1934af506a00e09d9bb865723a71c7d59f71be545ef849290d44d0d825c5b8376c3031142ebd349357986f4731610e5dd263a222d3d8496fa2497c4de258b19fe79bcb0da082addc507388e5f55b352b7fffecd291c1cc774832f1ddf4565d8e8c0232b96d1d6cfb620055785eb898e7e1912d25f5931d069e1343c47a782734ffd94f02e437eeb12eb5f697d30f389450960ec9e8e809fa68e50237e8a444c8a40f1c304e6d6a6a01a7746062f45fd37380c6b9f1045b8aabc6b4bb12dc84514dfb111f249e),
  (709,[11,29],0x1d009a6ec1fcad81a9c737d98f860342a0cb66562ea6b041adf516bec188feeba06a1442801739090b456d4462ffb63d89239c47eb7b9931f6fd9da42c814774ec23527f0ac317092a19b0280caa42cdbefda851d897c549b927904a25d6ced34c3d639d644cb5b0a49837c5e10f886c164b54c51fcfb8124c6160fabc36b178434d8c41e3fa7cd9f64452fd258100295c2be3e4ef741638b3df95edfc0169f241757a42eb77168cc6ed6c6f36baad307d4a0292348980dadff2fa766e93ec0047a6bd5ae468a769489dcf5114774e9cb35e37b7f6eaa66ffb3212c00db9914179e94d5ded459693598373926b4557996278fcea63fea34029cdfba21cdd8d1fa5458d16138187c4cf737b476e8ca88f7368fc5fa5d49ebafa819e87db4d31d61048a2dfe9e520bb7a722af64646ed62234f1a914a2b0257f5952cfa0916801a00973deb55a71056769a47cd6dc7ce31be9482081fa97f8b773fb3d7c21745871e009fadd09fce045912cff3dbb8e8724047d59ae5e252b3ec8),
  (733,[2,5],0x2697b8d70f19e7da46e5f3d4f24cb30b870b2965e8ee9c9e02e75c13ee5b923d9e6211d4d0fc52f96528bad46110293adc92fbd5a0550eb2947511d9a4f54ad1e1199c1c71368fd40c0b44c3a129e67046b07a18ac53dcefabb49aaa3b9871775ae26488d703d8917a36952cf00d8ecb1b00fddbe2f855653a40246fa56354df33c375b42af898aa542ecf30bdaf14de28c53d7a42f65374ac888822c05169f75a5b66ef20c2368b1140acd3a069c18dfa1376f64df44f1aed1acfe7324df888d496757e309e44bd31e9171af525729b547a50256ffab084326b38e759cf95420e8c6ed26a49bbc52294732966d937c793943b05dad62223b165a0569c8d77b153fa800baa7a4edcae26fd6e52a2a0667514a6d490dc8de12fa3b6ef7dec278c923884e206f4a10d4a97121fd4ef07fc97f90de9211fab8469c50cb2c637128fdc7e5a7a16d3835c8f69c8425357fa068c1ae88e7e7dde078a80ba232f6feaa9be5ea5c76f7b0bac61b76281df847a4aff41926fa37cab74ed754be3b6),
  (3557,[3,107],0x62fa7e762a7c3942ccbd204f24cee1278408119cbf58025b21d6708996ebdcd19bfbfac694340725da81845bfdd0bb72c210afa5f2b294e2d4e6803b0ba1035360cd0e849f7bcc868b4596bb22a681b4f05467bb2dd8f6226d3dd859ba8c7528f7cdddb639c16fd498ad3b133f35b35f9d9f2b84ef805688652846973045d40aafb41fc8f07d9fefc013ee66e5e30d9184444ea738b3ba46ca9dea219b8eece09bad6d533100aa7ef2d15fac54a08cb000c92f4baf58d7e7c3c11aa108f7135887e997b2194d46e73f6ffae0e1c2a70a08315875b25cac4eff2a654d76ad9ea9ceb6c6c240fd3a8b127c777b378312a2e698ef35c22916b532206f3c36c4101f35e20c95a1f0c32ab88deb6e48ddb4adf675d902c28c6dfe6269420a572baee100e865b2a4155198b46a913340fd2b739b22e1815d2c2cdd06a04a4d428d705092e7615b7daa514639f11ba8559b785b3520753684a32dc849799bd98921f1fa1792e47510ddadd0352b64506ba96681acc8c8a15de5d0d23a4c239a4862e4e186ea2e208629bbba40062cac7e2ec31835e518c0abe1d76309be390447521c9d9bd48c6a11b85f47255d09f36ef3a417c2bf51cbe03d3d6cf89a1288fe50a0a2e65a355f69ab6effb68c6d9e15ee637efae09e988e0b5b210da),
  (3593,[2,7,23],0x7e16e600ed211f83491f7da26c123f445d1044e4845533767cc9f13d6fa26a16b8690fea747acf370330d2443aa3966ea25a2b1ed11795d933ffcd9363f84d3c8c090982f939df7d96aee091a5b490f077a4a841acbef8f85512593054196502fb360af8cf86ac188f002e5c6b230d27b19f6fd3ffe797bd57e780a55afdc72741930ccd45d89d81d6838207cb1a5bc2666a1c31831072410114e955055e0ef7b2f4e28f50b59d7d72c9489f3db3824aa9cdbbd0c4770b8d9e17e1198da0dff778198b45745c345e97abeeda919d76de233bca932ad96f058a0a288f23709b68cc7e17a0ebaa2c02f4291a58e9f2b230ae21c63d9e836d6e3363e2b9ce0c591f7a4aaece6234ef3db156932ee158d6289f3bbd55f497bdf5392f06ef6db5a308cb0bb592d43853eec63203b24a94096f55f0ed13b3d92a1ddfa97c0dd637e995c97b8e18964316804696ff783deec52e5e4206c0b06b61b2a953d9a87997f2f9fb191a37a229b15d406e8d3a450cc18dc092da7d39e6fdd514189f864a53cae24edb92b5a2681089f104ef8e57f8c6686ef1b110d63085151f155c723667938696313752ba137cf63f700dbbf3bbe6fab15f0deb01eb1348a5ac3ca876ed248e332e2ba8538a82c84a29930e6cc3b23771336278b2e7c1d866b400a),
  (541,[17,19],0x11fa4730e44e01d2625a794f767653b398eb2f8cc0789a5f2bca93ca23347098de7a96a1919e4b5ea906d714dd800168d13586b6598764971fc98bfb05223565c3121e47a7f63b8bc624c54d80902bbe6cbbc6b035eb788795dda23d27d42274525f1a782fbd00e466fd2f20b04b53929874978c930f86a34f6ac0661e9686a54b8eccd6573d691aa392e737fa43dd6c1efd999dffabf26103f47d014eab1408ad90f43a40b8d349e933e02301b9572a10f856b3032889b48c746a4a699f8e86baea150f4acf7be796980effdc030c08bcf18ee8ae34943c638d8cc8ed65dd7786af9300f5069640a4c51f6c71b53186cea4d17f8a0c7f9d43de52adc3e595583676e5a7d3bd0bfddfb4ac754f730f0fd152684f33934ce02ca4cedc93372d89dfd1e9525a3ab63f08cc6ba02b2b1f961c4e8d4be0097e96afbc1d2ac95b1b920590223dbe1904320e56163c8625358958d6d9f4e59676665db2405039d37d8c44fab874862913ff61c03ea8b1a5e),
  (1381,[2,3],0x35434a9546db03d4f9645c5910d289e20a18544cc430cb9a76c076774b19466a5c5150c8f413035904eb4b05eaa73fa255d05163aae5b856a658c41a7bda28bc4dc1fe9edd685edd93df6da01dd51568ce0120049e54fd53b31b5baf2c554a9b5252afd004db0e8480110d5e9212d059a18d11034541fd7bd51ff09992b0bb0645d1d628f381984a14b426775993902296829bb858dfed58e469af105de1f053230c8eb32d88717fd1ae7d5976be4c8d430b98a0335939f18b79d6c4e3ac3025169dc7c2adbfe9bdc5e1ebb0ab1771cf45e093f1fc914df7a79b8a6640a63739d2a0c4966460ab1a516e930afd37de1e1dd6a5ae5627e17d4d1a84ba9b5d3334b2d76abd915c9a6079c24e6e4cb7a3f66de8ee828393eaaa5ba7c00013e1bf96b87bc05ff39c7090e75cf96126a0197ab45afa87150d24cabcec9d1b927f230273c333a08bf127f5d2d41ffd8b56e017767fa15a56aa05f79bed0820a73682654fff82210b4e8962d8ae8ccd1bda9a51bbd457934d8842d1a12ad6874f6ecc9bfced8acac24e28f567820dc036ef5ca781a43561ab324dc15168f565e1529d13d41d6bfdb2224),
  (131,[5,13],0x347807bc8afa77c230b61e0f78b2f2a4c380f6367710a238ae26b5e1deb62e8cd8da5069004166b86c812190e3808e32009c000027029fbedcbf07db8c842f7e0acde1bbf7b8e496204030bf3a7930a482b594a769d2c77e43e9dda2a195310b174dc24ab9934e4b869a425d8f7196dd7b6e2c846320af95d14456d7970c05fb136394676522f6063fa58cb8d486c1fa2d3bad2c43e5f8c12d160b0e15d4c9ddacb4a3d67838adf45232422a8ceaf1bffbaa3e375be72c1dd869dae75bd3f64a35858aac4b4962a152cf7794fc323c6e56b227d2383820e2a33509f575214de4d42e563adf57f27d9eea824caf39a8bbb9c3ef46334dbd9f76975536db9efc743dc6f0405b7896917f39085b679e0f6993ae627febcd66f2c1ae03450d25),
  (1231,[2,163],0x21fdcb1ea23b3484e895bcceac571a1904cdfdb88239200877f82117bc30e6a77490848b7af4ce4ece653542b0a29ea052e09e260f85bb5ecff7fc1ea7ad19e51bc0cfb783bbc830523b1618c6cf80cecc4a603d31957421bcac8fe37e40bfa4df9e58acf996d25ffe7e403accfbe51639d320ae60a0197565f47087ec7dcdf2f3bb9bd5a83a4de8aa359c38d6f561f7d4a99d72600e79bbaab2f30eb217e7b53b00c0003f71fa7db3d391a398963b12fd56258f71567d13e309ad2c86bcf2da59f30d664afbcc6667db8d965c0d2702ccfb86db2a1245bd5bfba8bcb419b27e2db26d130f56866fa114b3642d1c4e4c7d3dbe45624832a431ea09362c48939d0e620e01f69a5d5510392e655fe8a8d4d83f7ca20bca4da0cc96bfb7a27d37986d60bbf8bcf9bed524be06e75c950fccd107609df51f0ab66a6f2364e66d7562cc95d857df5fc651f0a1880b35c8b16fe5ff04902bfaeff6e2721609a732397f7726ec55b5d111168bc8a6036f593113c60d73c7c8d9e006b9d5a05c16ecf7a71b1ef3cd5cbf81056043327835c8722fda6e3373f6d3ea1c28ed21d3e1f4942d8dde9),
  (1949,[3,109],0x10ba960637ae414defeffe59952c2e55754646018bb4977a18b6a1575b57ffa360b6935fde48adae31f076ef3f117c6cb6612e6c29e4d5152e4fd9b299af9be110ffa2e7d49c2c5a0b0338ad3c722730b1e1f2c47d3877348bfdf4ff0290229516bf787da86906fa0726a3dc02c7d68e2e936eef97b1760a473105d6f9b039d40bfe5c5b52109a6a5233eddaeb2e14181732738a974ad6a19491b13cefde25e35b83e9077054862c5d0f8fd23f6829b071c34c28e291d0cea6d7c8b74e9529d5e088cf6e70736dc07e1afd8926a7790f437e7e656fd245bf9d828c2ee1aea8fcf7e34359eb716158a7aba26abf1a725b675b1bde1248eac1c0ae26219ef511999896745f0761cfe053b229672843fe33e0c69d90e19a9123243700eacf69fd6b6dd0a0941c78bef4b9e0af42e2c0baa3f3a21b5e14e20df6986a340b4edb7d167a938a8fbc6584cc0a5db158f40651cad18792408aca4f3d821e7acdbabf0e81f62124bb3587b1447c8a82d05c7d60676b0318290204e44a4b5f526188286517c495a57252df4a287b1d01808db05e52a1a5b528c2e5f02051e213bea77c8a890f3bfe6962333bf898793d3f489a3677f3b9abc694ac2b33afaf3e48084bab),
  (6619,[2,41],0x6def5e6ae443f9e22ebdb16d68a56cdc2dd405a3481fde8ff24bfb5c086d8232be58e35cc66be2b9706f1471fafa221e3a223caf6bc4204a523471d0f1bb81ff2bf6499a0dab5686a9df3214e9caabe9bdd108316e96e2a2fc89d56e9f6638c3669c42f1a6032beaa0bfa2f6c07efd400936d380f63d1053af387e96b2522e61fc29aae0630ee8f3e2ca63edb22b591d06e10baa844b9c2f1c6ea88b6465fdb8e0b1ff78710583f6d1e18d8a0bf97e4a91e3bdffbedec9b0eac46c037529958ed65377c547ed7961ea0d07eb211b2ed1d29a3dc53e0b7dfa51918dce7f9401a6af47fccfd5dc2ec0ec45ebf12653878f08f627ead9c9ee3530b1bfbd0a5e925a01774675fbbb33a6fa6e1e280ab1eb1879a47bd84a3d06a97afbe80a01b52defd0df8adaf448fd24cab84284db452a15330c039a24960884bbba448848e70943c75b8884ae498920eecd4b7989a38a7520a9939a4205111e74ae1f480dd6ac38e65cdf7f3ea181b4beee96bbcea0581f3ac4dc80fefc50b51b4313fb69bbebd3987fe2e4336f19d5d817772e1fdae2ea588225d46aa908b0f71aba1b6d6f485f12eb5874094dc55a62f6ab301bf4e037d4f9577871d0cdd70f087536428b7703e94759e35fd4f674cd4f7e0b1790f88536c1dc0d56f29e823c80f37fb197d8c7b4833ce36f6f7abb0f98a40263556577d25afe4a59e4a02ab5ab287e7de7c27e096e75bb35507f52d),
  (37,[7,47],0x2f30f9ef548b646c044f14f7c939de2437d6b0c6bae44a4dc3eeadb7aeaa1dd5670fe931806bad4d6ea1d1fbbd92178aa2736dbf1e82f51b038644acdbc4a01df1748535a7bf70995bbb81740689cfbebb5071752b01ed3cd6452e250e47ccccbad04265c288469b3f2a02eb9f6f6ef22d7018d6f0a316c253d578c6309ec6d9fe1f121558ccb0e2a51363a1c76c7a425db24be0c0a691f510f1569882fae0cdd8f3bd3c18249d382669074bd1ecf599cbf8a7801dd477c0bf9750a74e1e028b9dbf3517852870cda06b09966b4361d101354d70694fc),
  (2,[2,3,5,11],0x71509cb46ee9b73692d326d7ae30b4883e8f8a4717344e602d7e5e1289bf10285f493433f2da33975a),
  (3121,[331],0x4390694fc9c14d407cb28848e44d9e7ae8d54991874a25b007695b247d725b04d7771e8cc1306f5637667ef3cdf6eff6b5f2d25b96aeb333f9b7dde0afda7f97a24454b7063f7336004fde59072c40ae75fa70ed85b79a82f7c6972b883b7f44591fe4e1523ee31cf60f7c3a6d6e9c6cb29ac9645b09ec86c2c7b8b8bec90af90dfed8efc1fbecb4459b6a09d0119c923c14962a07e7c1b667a1e37ef0bd6938017c1ac3dddeca1f1eb0ed99760323e907c5671fd8a918066361d071283af83e63366f564e39126952a359b2d110ce6fdadfe7b27a2ea3589cf038689aa508a2792948b62065403ab9b2c3bd4911a42538848b3a4f91fa940ac945257a157c2d3ec4b8bd89f86188b34576f73e2365c545ac9e6ef3d50a24ab42c3591aef0ee377311497a5140ca101a4ba1b5a9ba83715145d03b471a96d440d005888f267063e02d5fc90f4c47c1616ce7020c6437179238b776bf3ddc511373ee88af4ddd43f1007fbc968d3e2f3405be3945634bb3681d36843fe6fc3927cff2cd3e092cb1c0b7c499a7d75f6b74705ae708b24bda529860661f12752ce54726d54c6ab082db980b60fba3038139bb69152b823f8d730e4691dafdfb51410264cbc57b1d1fdc80f5ae5d3db1ee3f0899ed0c8e73ee5e54470c909bfcccc13e4ffaa7e506be),
  (1237,[2,83],0x50699c983619968d80183443af1ac70d391f5b4525ce689190456279cd75871bc57289b02cd9d0587ef3a7fb531096cbd25c13405111c35093dc27f1b1656976de5da7d0dbd16f7d0ec33aa1ca646bee065e7a75d740c1eed1e52d5b61c5bc268de4274d5a70bc481e701c73d5dc60b329c9c7f4ce474191d73f6ab0cffc96c8e229d1b4aa78246d051a11b35c4660cfac31e35c5cdbe713cc854898250e490cd41b3e296f020137b681ff9f1157794c673e2061be177ef6eb3927c8ae5e0a6945c403c3a0f1bddb14b02504fd50de6cfad90479c57eed63d007ae80c004723c8287b0d5b55972440db5d60f9764ea268ed691a22417d0abecbc3805d56693f4e95b732c681698afb751ce4f318a8a34441f0d1dca2b90a6bfd8b30ebd3617aab2242c419d763e836af33d27cdccc65f9834e5e6a14e63b4a6c8218298a526a6051addd9b2d8916d8d3692e7a63b1baf2b433bb6127958911a8e17e953964ae4f94fa83ac919b780c75d273e2c813a1ee6cdd354f2aa5d2931d673d9b0c3df8f7f650e09cfe60fdb5e745e1e38311333c1ff29f151ada59b2b38e53ff539eefc068e9220013f16987422f),
  (5209,[3,37],0xc760a85773305495678cddf920996bf34b685b626a02b2e977bc62582478a30c9b09e73ead4a856bfb7c53d5d90216700eeedf5248b8e0ee7444db9db9bb94bdbd0c084f185a5c9985f6bfe97ebe968c4f01c1d9c7c2f3f601b3769185248c72c882ba6563f9dcf1e6cec619630ea8aabc0bbbb403d205d1fb8406b1fb4ed47cad1ed3a495dd9f8a9c57ea2c53158a0750f9b8d37d1cb12bbf9778e6d45c3ec816d747d0403f3ed36b16ab412002046df80f0dd66a407da8e0f82055935e1741bdc5e7cc181780791cce3d0862a944a45be334707eeb6883fdc12afcc32af410fadf8ea65fdb09d8d24a7bcb67bf28783bd6ddfacaeb972853215c83fdd0cba62fe8da8ae7a48a97030dbf480dc893d43b4bd903eae0c011525fa87376b94df48ef5bd46709297ec1d12f32505f3d3f1701d4ed57a6eb1705f2eb50aac864775cfc559a4dc223176ecc2424b886a3a2b8a29f72b5f4dee300dde0063adb5e8493a485753d37461e7884b5b02f25306f0b3f8227c72f80836e01493b4585465024b3d154e400c0e2368d5cf1badfd1a17640a7e5b862ffb866be09abaada71aa4905d7b055ae6d31818267b34af7e8a493cb46d8a402c370a0d7aed93b954f39b0df90f5b5a584910797daecd88379e98f8ff44c4c77b67968072414f0c61d3b7624cdf3a0e5a7674e6393ab5b7383604a03e1630c5cbd451c138ba47af83e4e7888),
  (10651,[2,167],0x77e40fa7eeaf9a232ad0dd4543b6718c2e869938cdbab2c8decee773f869f99ce7ca8ef7b141786a0be7c40683451f9da954adee95b5ed9812a886f889152858bcf8a58b6585bd3db69b5a848760cf9ae1a9e192391189a9e56d6b28a6fd39407c37e55f90e373e19a60ff11bb735117e831f431fa5f37b4a736607a15c2a98d3c3e8c47f2145e9d7d75755be1452085809073e3620ab0f7fee05df37262718ce5e02a1d9624d030ec3cf9a45d1c28b1095499718a7afab14c7b5e332a86ddf5c720ef695dbfcadeda481bd8c61ef5b9cee6daea6d5310df0e5ff200b5ec4458c66318f8c57e8ba7d9c6f5f1626e16a64b6c28f4dda98f92c62c082ce262080ad4c000583ec7d58df5e88adafaf3c3c589c6142401c02c9c5e46e6f7e2b7a1778954b66698efcf965d8643140918576b1ea8d84716f606b3aa0d2d20bc3fcc6e0a80b6042c7574c00df815bcba701ffa0865f41b2dfd007424b45ae95ff2820df4c15e806cf516b3c1a44aab21adb18a1e60cf2570c93b6fcd4fe09748a8afc2966d24c4b235a65934a0d605a66d0402b36d130d318339dd37f80e95b43f3118c4de1b4c42f93f27f13d7f77ab815a6458be2512c3a6919411d9c687d717ff438ec439a722f644a33a5891bfbfc6f9e476b2886675df8b4d7fd2b51e5bc618daac09f104d9e99c5ba9674cefe7eb27bc19cade065dc8370d4031957377272dca8e1c0db9ad78f905548f514f0125f8db82fa69566f81f3a55b3f5498deef06b96c257893147e851fa62dcf085815c),
  (877,[5,67],0x59ad1cfc7e4504db725f4498808766e711d2a45a544cdb990dd6ff516a349e690ae45f826465a4a0dfaaa17e5a6762c873a697b4b1fe191af7af5a0d7eefe23713f4affc0f497c60af4b2a24f0b352dab7e5b83e5286f54c4d56fae3673d72227725ff876f9d49b9aa70faf5598b1c559b99e2e9d4aed641dac09e9f96a2d3df4fbd3004f0f733ae643269ae4008d120dd704c29c8ceacaeac7f097c88f68ee16aa941b08a6e1f7bc4370fd9fcd1037242e213b39ce36f64ce81c9d92b4f384eab52ae1c062909633ea10e44ea51d642ce9e86b8e889667c206201000525fab4c820c49c3dab994a43683096e8b8153e816e9c38325fbc208610d094417bd19faf560fed14923c27066d8d7f976cc7408f3d7199a0937b932ab71efb11e31bcafd9a073c59cba73d0d6ef93d6b1365a0c89bdad8121a2bd8d57e190c9aa6b88dd8ff1b22184f62e71fda26278633808cc7534d78bb637f54799c0d817f7bf4d6aeaaec5a8d3270c684a77d1873cab492dbc5b158fc4993b0b1cd6e67dfdbb2eccc21dbcd7bab1c7f6b786de7bdea4ccd9669a7722c5095c1713)
]

private theorem batch6_ok : checkBatch 311 batch6 = true := by decide +kernel

private theorem batch6_len : batch6.length = 25 := rfl

private def batch7 : List (Nat × List Nat × Nat) :=
[
  (3671,[2,3,7],0x1c4f6cb199c00c41d266db393c56d4bd91afca098160677842d0c61fd3f6cb9c821788e70b2952ea7dfeac5c6060ee77f7a278e825da2b8666e9a4cd6318c7c47fef99f1812b6ca8bdc205cfd4b5d479b8cac0979c2af169648aaf8da37e0164a23f1f394bb975cc61122358b2567e6153ac9581e8feb64058415230b22ae5eff702a121569296d503854a25a69b79429fe4d5ff58f161a69daff41dc50d6c22596922939f3e214e6dcbc35631049559a6cb8c610ce0fa863632415c81127d7cca3e74ea3eae93b6b7375a2071f2838e981d0e75ce00e3876a8b64da96a2a63b8990ad59f719da7b10e1572263e18e31e0c5cbeefa86c67bd27c9569932fc95b94777bec69037f6dc0542b8196180fd7df2524c2c695d9a1acf0d6fcf7673f526b84ff9fee881ddd81ab2ad9b30bd10137f12ba4449d0505c444aff19d7b61d9ea0a7077158bb7a162f749e766bd59b46bfa3285a80c124785efc118df335cfc7124bb6392a54fa9c4853ef969c7db2e1a1682383d050b6f36b9901d4b57544c08c50baa5c4794d093d6557b69db07463c3bba22c65bcb497e610309fc8bf5c91aad3e9f7a51891f3fb7a12ca37b2ea624f478e8a06d0f18656e906b2833b88c81fc97428592f1d5c0f0389b4ceb01e387c8b8b15efddf18a4cf0942868a6f3cddcd7ceec7161ee9f80d9dfb4590a74d3c1),
  (257,[337],0x1b3eab1400ce797e8f6772a5acafceb727dac4bd39ba1ccca0377290a3d0145014e2cf6ca4c455a57b76b803144ac399c3c06843535f85f75e31f91fe1559362b52924c61923332764c273ac28cd24eada3ed36c0c59861c5eb7eab7c97efa208b8797f184746bb857233e14eafb18039e14d8f2fe44e6edece7deb8ee3205399b65b311920acd08014b5a99b70103fbfdb63b664501596be0364f19562eeb85786902f9ad1425fd237095335fd4511706eaa2b55a448fe9b560c9db49d572b13253b459a51dd3cdd9f7a72b8836ace121080b8fdfd1d88ec030fb67358aa0ac1d405f91108911bc179c33a65a89465b4184388152fb49cd48ac9fe977ffef7ac87fcb9e2a7fffdb753a2317c223b63e238dbe679c5a9c80e36c5d5a8393784bd9e46ecdbb86a8df8554aed8e342da69b36281294e535b2a82cdf8cfee10734f7c110fff4fac53ce53bb8f26296f487035e),
  (1297,[2,13],0x7ec5ede4d4c246c31ecda36abeb6164b28f5a5562e10df489c5d49ecaf2144b77fd0b56d3b8d648bd8a93be250a2abf3841efed26744651b7df23dc61cd639c11e952a06758e9eb2697e123981269c0a6ba5f9f1ec7e08de0cbd162d72a052a9161fa94be68dcd8108ce6764fde5ea353e55f6c0faa58bbf9a472254c6be1d74fdd3d1a4a58520ccbe1d61e39a7c56677536a6b08b63ab5b35791054ca5461c42789a6df86b911e2cc8bfad9e285d3f516fec6c953a7f698d7b99320529b3149a35274beffe5baccc77cd5e2fe495cf1f00b37d28df3dd994ac429519e78e09f14e3b0992167e18c7b58493b806c918a8e3a63e8465c62987d9e5313c4d66c1243467b89907056124ccf0497768ac909982dd1b20e3cd7849f70df5813a2226790100d3220b336226119ce099be14150d2c6d3f3501e94e231b5da88015b486bd4418f6decf98b844c15a6e3f64737d94b34d6b9904c4ec491cbdf7e539e90a93fed059317de27a00e732445e371396d788af9cd8412cde76adf5a969b115ab1c2105d5cf2e4cd3ca080184cd734ff7e46a0e380c75976571ffb8f91b21afb49aeac7e085fbae33ee3238eb6c3b39aeca20560b258),
  (241,[3,113],0x46836f622102fa774e2b8ba90aac52fa5b53ca385be88eaef3ee137b59ebe6ae61975245e5caa924e525c3a04bd212b97bab14193f94c1e0c9d0a1a5d7b68084034155aebd08f8692543cbf4d87652c183dc70d5182d3925915a76741f223de33359e0c17fe6bea7f865731ccc86e121446ce5606024cfe4fe447b20c8aa32dd8e5f3809cbc460921a795ecc146944a5ca8f41e070c9e0b6324ece171cf9a67175ad3dc3b4b72cea23e29e3e0b27e929fe7e0fb1782c4d4fbba6d9c1520c81202924cb2adf7328ad32b9236787c20a1cf6add9d01df35c4f53111c2262a95f888e7dc36542ff92beb6106c009bd8824a6b5361fd739a64ee25ac7cb44315a7a36b72e47239f622ce8994cccfc863b2c501cfd177834f44015e575f80f214497127215805a100a2e021fd5f68269a7b8d5ed8afaf7c2ed1f415919a6d4e82ec42209d84d1604a027c58015e7a0160dfe),
  (881,[2,5,17],0x358a6f95ee0553892e8bb014fd481923d907f1273c7f56b4b563c866f5d0b8ea5c3afa3a8d5f51fd95d98aa8508740206d5e7a176d8ddee72752e379177a03c1f8a3e6ff34239b35d248f209272297d65cba17d794f7018f3d9f2122ad6bc5c1333642f3762d1ba227cf6623d0316834b297639aa8e078be8332d54f1adccc670f6675f5c143a5f8b2da2a1c1987631f9712828cffc6bc677579f1f36b132b661e612764d6f1e950a9739398eebb6c1f2062a99482d8d1ce0c2b847965a4efc5476794fb6dc2bd3d5c42642da665d1adff267360025ab951de7710093a13a322535a18d3371cb04cb745a519d664cfbaa9ccbb7f51fbb8176bfa3217b96725317b92d37e5b5186f99476f49c91ce4151b337bdf54864a3c2fefc5227d9292e4ca38e39acee7e5284681cbaf356d12c0ffb3363b6300b8b9506bb20cbe4f31c5a8a0ae31e6d1d1e429606eccdb36799d0729f5cbcf3b6af96252b8cc7564e2f90e69402e4e532266dfed243634329024f645f1e3218212389a77d876d5706d9fb9b5dc11bbf83cf9d1d488a725ecd92f8a670fc4c4776d2b8c68ed269f74072b3),
  (4409,[11,31],0x316a952a78ef2a279ad8409752448b11654e8b320859e4185d865f8213b40de04665cf7ba8eeab4c2279088bc5aba87424df4b71bcdf1986e60c6972f1a9e30016c465d511460370aadb78f176ab8b3c8b2a4bddef2a9563144ac2d3f96ba4e4324cad674fa0f1bd08d4268ea8efec776fa72dc5140207366f1f39d3c27557c901068cfa5b084b59efb4bbbd6d5f40b2e192bb7af224c37ed6f5ea27d7f8651881d94a77cbc9a7d86728006e0d007c67dc9ce3563bede6ae933bf5a132950afc7ef93255ddf1dc36ba2854a55927e8ebe073baca236a9a867bcc334f9955d588973a8a45e763fe819fbfa4138b8bf02a0232044fd2cfb6e8ee563be24ed9f08b9988c322eda0c549efd456f36a14d3bdc79d0000fbeec426840ec19a53939f771ed63a33b19e8d784c2cac59e585c4d18df7d305c8d1112f938a4610ad3615335c4bdedce40f43be8815d980cbb7b0eb009434f2a29ebddd95b13720d9b8ff3be54eaebca3b6c634dffef55e11e80c8e7ffe5df5c08b554575980b6818e9ea501c293262bed96ff1d6ebdc03ed0a8525079cc15dd6972f15e533ac44dc0542e819fd90fd71fd0ac3c3149f6eaf741e7d99ff7d2078ea0969b9affacc815d0592c36fd50305aed2993b1972b3848e4156bbb411a0fab2eb53e4b7fdddde51d033e337f0088db1fac9697897403ba8ac5e018eeedc95563a52d01f19ce5d799d80defcdec9),
  (1093,[2,3,19],0xdb6ddf0377f80e7b887ad646f19642a7d8a752bf9432f93eb40058e9775570ccd498065e33b7cdabb2941d45439b33db84cd4b4e2d35836414c26d99e8a6d7322d85fa571b54ab3c2f844ef21dd93a0d6fd6ab5f3d80af0e10cb167a9450d437cc543044e92002a05a8a72600f655df7d331bcfc41860b54c3064aa29be61a1d59546dc74a738f546e1522ccd9c40d5b20098ea997511aac9a5cc474f8a10e162107c334b3eb735d16b2ec0fa41fd288200a64d67bf7442d5e05923e8d39e74d89c23a1cfb44befbbcf5c4d3d178207a33f9c21de09721200bd773f8e3f599f0d67299a1b58d8e4704b42f6fac97efc5cbba291c2ff117b163627078b2338ebc25b0fb5494c7ed5331a5e1412c1a307cead6a9e917a97f0c334604bfb8234ded935441dc8cf2aca8986565cc124d4b2a386039cb27b826d8a75b12a5c874a9192960de306d17abbeb5ceda7378a2a70c158ecdd0a2772ad832322918cdaf6f098a45b7a5ca8cae4c4cd7763c567bb48291624b725d721ce77080a5f40768217943570f9834f32b2e397563ccb3f4d6bb42056582d95552ed59be4acc5665847b28f9e89cbb43a2a93c1c781291f34dc),
  (389,[7],0x6c32beb3fce6daa41b90cc15f97ef32e4dcda5b854bc9897a13e93221f7f149ea376ec399e16d866d08d987e00b0fc09ef5dcb36d22f117788b6022c4f4378962bbfb616b848b6bb681d1a89544c95395bde12e32e88687489aae58f36de6d7c7ff8de7d8a53b921fe62f6d5a208b5c8b9ceae5f909552e273bb45f0c0c7b869bd5c7917b07c8184e5b30e6bb4a20851e54c52d4e57416c6702171447b284c0f3adee8d6ebb37803a92a9667e10f8937596f5e7e05539add3fdf0c57aff786a12ebb3643ac60b29a31012b9f812e289e7d481df9e9609dec438814f4510b0824ec63bb48ac6f1e28c7167ea5e4880a318e39c8affb35b66cb6241046ab4c2a5cf65137967ac6a28f5bc24ac040ef51c82a7f886a582eb58bacaecd8f3fb97235f54aceac567cd1f8342470e2f7461a90f4b5a5dddd5b28d2c0ea67d01445ae557e6c8878fa3116604a1ed5f2f7ac4fb514c528c1d38c82a5764cf0e8e92aba282f8907460c3b2def350bfea4e9800ebc85),
  (3803,[2,43],0x136bd24e3fb94c363b5039e8096eac8d711af097e2b08aa2ed1bc61165806af08e286aaaf8ec8e17376897040164d8ef1157a2ca315ee6c3d4cd7392efed4b9656fcdfa0e3980559582b9a02a951db0a5e0d6bb6916edece2e857dc3dd4aff0b26eec5b7ac352f615a2cc9932eeb1a0a4ff9d6015547589cd3920fe5e0fe7ad869839c7ead1f44f08d3d1f5db3a1aad09b1a59654abe79208d616db1de369aa72bf8f962826fcfb2bf379d0eafd64283624ca53fa2fa587d1c0ecca8f336d4da98c638745746b8158167bac968f790b1c15937c2af524ca173c902aaebda4e6d524bd89078c45a39aeb65491a0a651336434bbb3921f4bd562b0113089a5b3f1c6cddebaac4801714d64921014f6c12e05d891b3b6e059a62c88d766abdab9860fb5a7cf767b83025dcc08bdf7db3b3fa404e20263c1d9f4c4fee368448310c68e30b37e653c74ee2dabf92dbcda0889a657590d8c0844da896168a3d8bbd66ccc74dc0bcc243a11c97fdc7b7139164e3ed1281f4b2499cac0958ca9291a872e9ab79a473e56c49881e9569ff5aab05ac570ccee906b68ebd1e11222b79815a8c301551f2fa61aaf5f42877a2c177dd3e71018fb4bfb3f22db765ebd20b3b4f11abe00a17ff035fabe5cc911cd0afb6c4686547f5e97e4dbc3b94d356f231f3626cea9e8f20499ab2a2e1011872fd02a2aade6335215ec4bb6788fdb819ac5d),
  (337,[3,5,23],0x1b5e700aacbdbfa8043d65d8b17a462a379dc247fff94351853fbf1ff5263cf908001368b1300b46edf65012b25d74c8b217a026decd7a1a194e6be88c7930accffdc74d2df8d3f8fc664895571fa61e6e0e734a3d72ae4df2199c466248f628361a715b173addf9df05bfef7379f3bf5ed5da3c360cd12d17ad78d21ed9075877903b4fee5346e2fd9c14dc13ec140025fc947d83e8d1e653bdd016240078ac8ecdd80c1597bac8a3cd2a33bbced09d83808f897dbde08d58cad7ada357117af59ece42fdb7269fdfd669f2d08a01c6efc4ccc0009984a9ff69dedc25f49f0ddd84bb8544a08975d1eec2d97cc74cfac035826af45bcae35b7b6cb65d7328d485ba492ae12dc158f0a9456b06556315ebbf201cf7e934bdc3f45b5baf026a096ee5a6e67119392ab6302c50f82a571ff381853a34ac8b92d7bd6c7d36bddfc2a63841cba00b1787af04949667ad9b94f734d5cdf0c69b9f98a983e1f25373b156757b0accbf59989486b),
  (1087,[2,173],0x25357a0530649ada055cf164b2a1d0e6e760e69c274d9591590698fc35625e027f9a94c1d116163c1d9def98739affbda577dc341b468b1e2285d7154bc3451fb17b7715acbd02387b7eeaee47147dd0fe1e1b7c789a9a4eb94581d2c0fca175ae0fbd956941428159e2aec03af423be82433653b6c5d9ceee6aaea97deea7a877f623b5f512de410f92fa83233045fe8a01ee64f336c8a7b305abb4bd3a1e365cc7dde6ce8a551692891bda94fdcf4c41d5f8c630461414b57c7a7abbc467f566d978a01d9e268d717a67625ae720747a205574d4b7ecbcc9701e95edc46da12982d3ec27bf89fdd96daecc212e6a7082d625b3b97173e306f8c141f100461681c0e8138be57ffd0dbe8d4012dcb2e769854e22c5b2a456782058e71592e335aa0db093a351d71ef5355160a0a6adb5f3ff06e470993e44942ca89103675ea4b540b6175e0593d5641b1252565b28a41856016f2c5877346a388088e17f6b9df26bd561aeb376c137936af517c6babcebdecfd6da10823b9407b48e71da13e59aa8acb5e5b1b9e8ece7704c5e12717840b984f4d59ffdf0b0c4bd55ac3964b6f59bd21f62de0af1587f621e77fc4c4fb522a7ae6),
  (257,[347],0x1f549123b2bf7960c215d046b9b590b466bf6656b7bfb7dd5af188d59772c2773b22d5d65fbdad177eaa9a2de0fdc33d85b31a7d16d1766e034bd111b12a288c7e1076c808dc55b5c7a8872b9b83af3537a8dc70d0c395665e1f462816535fc492b1a5fd79c6ca269d954dbc67af81794007850df5210f4c7de01ae13230345f4ebb198c7576ce2f9f229501d8b630905ff6add4f58c4b3f1217b59ea1385ff5f464127ffaa7792bdfdd6b5b434287bd1e988eba591ed76981ac8ad59ea8ec48c05c61cea4534c99fa606498a8d785e3c93bd5c6fe1ca00e0bbf504ec868b3ed8910fe46ef0c1cf7894a08f062c39b4bb12b2a1f62a8d7582abf977b207482a4de45593db60215da0699b0281b2529643f6f3ea442f366bfacc8f178abd1b9bb4b6950b4f5f2f7e813e9f00a512cf91a47219f54f2084d337e2df0bade9e8bb15cb18d5cf06e3adbe4e8765a58e8da1ead881d7d2cdc44a179feb5d),
  (397,[2,3,29],0xbb5ee7962c4e5ed68e16a9655428584cd7aec8231d905477ad2622825864063a3e00e0a65f2504b2eb0c45abd0d7c2887b3f0708c29015264ee74ed87fa11308353d855551834ef7de9732a8f02f3f1617df9348bb7bba4426fd776aa8a3cecdd6188a1421a4f9f065872f5c1ef86dfa33a881a599bf9f4d0bdc8a1186724008f5282d29c62534a94804681d8e0e8233412a5c226817a6d7e5765cc22d23af252adb7e5c5f8005b5235250027cd1c9610deede1aea8f2ce3f2780c576f5592ba351eb27bcada14455df75e915e77a361200f09cb275be48708c6488be41b58905f3016c3cc431bf8a8ea6cea7a6ea542df44c63465b50db4432392f4ea362a13b875f9f41e4ab1164f36dc711dd37057f4de3f1a5b8c56b0cebe730781126d493e8ea0ff1bcf9f0db00b8143e010579eac8da6a63dc873aad70d1b08de5bce376584243fdd502762baadbf53a8110978205699c79bc29cc3b39aeb9b20b9d731633839d0386d940fe1562c8a4d3f903e755827349b0948b),
  (1901,[349],0x127a9d28be7222b6c59c8205de735cd9a397907759e25f7cacea1115323ad9a7f3d1bfa04f6692729420002fe252a8779019ef8258e2f731436571143270303edf3787b7d7dc0d6b297d44ece967bd242e0b12fa364b50968e2725469edf91ac2ef55c971c61ee91127ac86fafcb7ccb4129642df039e8687a309248627f2dc98deebb210ee865f691c4fc056f4e535d249664593718bf1da30db779ba846d06e5eba1ac3ac5ebdbda68331c1917fa21f22d88f0eb75a04cd1fd008ffd3562fecc0a021a814a6502bccbfd5f3ba5c4342341fc831c85952ee42c86826a8241f2ed22c6d56adfefb4600fc937e2aaf24f0b289e993dc7c397badf313996c20820f4686d6f52dd0d46bd4f70b4ac2dd349e699e042f438a082386192313c2e968e498bc5f8a435d7a6516429a373f2e1b8aba52b33c85405f8bcca253dc2adbb37f275dbe49ce5b82eb99f705cd9bcfe6d5828a09bc093838e62c3e787f65f77b2fa50c8d02896f2bd98031400449afe209cf1f2f590bb4debb5ea025cb1f3dd22d46290e28e2d6074864fa5183ec869424980de8f31734252a69f3a32a6925977c3e849c1b6ebe937123814e108d7236e72eadbd76de2b9dc464f34c664f7626e8c093c1a31dd729e0c8b70acdec5592776a50020bf1760a1ba7d4b9),
  (107,[2,5,7],0xa4f5764cada520ae0aae819bcfaa58e641deee242b0dc288e21b0197a894889a372c0cd1fce1d8fa06046d47796eaa6054551dd12893879f7a046dd628b4335673a7495cff48d6bfd6fc1370b2234f55d96a7b915b0328ca2fcedf091fba5dacac1a53ca017719f77c37fed1349f032a3f7dc94e341e14c2c154a589f79a8dff6e469ed07f19ab21e9c19e9f2a902f1958a1e8bf65b355ec19c6c5bdc42b3c218dc68d982b78e440bb0574e6253a99058a6fc59a52f2d027475c26dd91464c60d7c86dd0e2eee8baa5585b940f30abd6da28f48203160d70a8aec63a3029c2be27b7e24e089e44fd2e5ac08f2c0ad1ebab9d70be7fd61f3f9d97f55e3e075134b2f5b18d883959712532e2f4317e5b5f186641d44c0b91a5953df07c9620ab034922474a9bfa87),
  (2657,[3,13],0x1066d95ed21bf7fb2aa9d06c8753ecca622d0edbd1cda259f6d3ce7d83008597d8a2158addde8c32049ebf5cf27dc7bb4fdee4fc8f293ab619938d9962bf9b67e3f7548a9e627ee9eb4dbd6985d90a6c03da5dfed9a53ae9cfa06a73bd8c69c79a5064a914bcc7a53435c305149d4c578807a8cd7beb8ee452104e13519da37fa68abbe032d5d93d5c1f8c7f91098cf9bda2bc031c72fcd0d4682c8dd0fcb58f0e7667dd746eac89974500731686135bcbd6b750e1234bcdf3765fe0e5e9bb205bb2e3c6778127fed6a2dfd3702889e5a4638d66fb5ac6838488da1bd5fa22965536f2137e6e7b8ddaae76848a3ee7b53fb0353f246fac0bfa9d3e3bd0266259269f12b1279382809da8dd6bbaec7c53024f5e98df6b8db011f9e5560b2781e6ebd62918aeeafa9e60c229a11a591e47fb9c4ef2fde8d542fbf95007ae233ecddf1f9f4f645f1c2262c2085042a5636aadb6f46d052744c392be0b12cd820d6d34f816c398c331b1f8c750658e537ea8d4be06aeda30124046a521a35e4cd37e3ade08dd64d404194528c5371be8efe07824fe8ade771a9de4632320ac3e845347d1e19d4a537c056ec4a6f2a74e5e06967d1983e8be6ed894e4ad64a8d51d78d3d5b7c797c6129452ff6528234e2de73c91d1f7bf830db38931e6068832b80ac3ad2ff868bffe3a45d0792f9a3e6cd246733c6),
  (3527,[2,11],0xac1378f27cf0360197ecac232740b7bb9afd9c85754c47e9340ddde920bc7f25466a054d8d90ab06f49ec19cc301d6d694b1cdbd7334de19df65c765d94ba4d33676c5cfce53b8e70fa0939237be63c21731e58182c9f8dd0e0364ed3b13f457d16c629f55eecae120c14728914943d6428f106acceff9c148cca592aa8377801e8e285a8fa7ca3b515f37a88d47faee7a840c5df38f66ac832c085852d41a301b1b10e12aa82a93e3ab09edb0130ad9108312ce6547230ca1a3aea06b6b58dc751c1fbf7b818db0308cb4fb88987ed47fbe74d647758469a93d4ac5af0d4b58e68c866f2a0a6dcd79f622d51e49115dc937c691a44bf7733dff47b547acb7acaa312971cf5c58f926710595f8c9640ef72d0b9cb4ab5fc52b4bda8ba69e88b64a4acc7d441ef4768c1b3ecd9fd6c137197d88de1eda3de0a2cbb62bb5e7ca6196c6b21398f6758c53a3ba257fd83b9fa984bd0a11c7365055ca0a067d9b7fac34ef0c7b92218c5f42e9daeee7d78c23d38b49d27243679c7864dc59ed0c5bd20293dd883de523c4b17c05c285d04d860777a9eeecfe782256fcbde29bcfb8568fa33cde42521905706057e6ca6835752fcd6dd62a8e7c84b6606e19f39bdebfebebf643d7019f05919d1787b06c54cac55ad755c5f8cb232629f00ebf6e74d661a8ff541522c13df6c69cd30410000ff4e293e7c1b20e68e502b1a201cb7e51aa2d6a4d28d1c),
  (1489,[353],0x18525248cd65b8f5ce1add04576e3d5eb328c4690c8ca934d267ab3822d059ac03a174b58ea9186670503fcd8155733361e180154aec44c7bbc2edf643fc7e328d27753fa7d19f06227eb36c7f3c09eb41757f0ec9079849d9b62e733f2f384df746ce0b5945c92f174a1582ddc3b7f8bc3d097a13bfe1460acc142ac95dd2bbac1c674386a12a2bb73da236cd3effb28b83c33da4173e03c0f49107ac1eed986d224de5473d4cee9acc4bdb7aa4e40ac308f07d3c687121bc0c068c7da3c7fb3789cc7e22390ecb36ab13438ca52d214bb29e8b335dfabbf9945ad1bfe901d2db702e4345d58702791201b9b19fc42a2522031998a3616595a929cd8f8130ce01433a28b3fca26af3df98a2da0eaca86d7f9a6d5586623cf109f654cc5da61e0daceee2ed02147b84b32a9bfacb954d2a6c9b15ca98cc1aff217c507589a61cc247d9be9d436fd472d2500b8b32b05c8b13b8bbc0d2a44dbfd3abcd4088ccb0101844d293a8292f33dda1fd08ce875138d52a5701d28e13499d9f2780673fa63c1773216ee85acd3a81990fc905a53f1730fb342a098a8726bf38daa8e28eef80b0a1e8bffbefb671875e6dd04261fc81e46283df559f60dd9259ef1719c621ef26d92cc38a09f3bba82f18055927e88ba),
  (647,[2,3,59],0x2d27bc5164b0b39a70fe25f1ce1ebf71296e7477d98f5b88fe837c6991e6404a6ba41b294553030e21898c5b24cf8176963f8df7e13a3798738950c4ec89983653442d7362737b90d8a4ed90cecc0ecec201751f4386083762194556788e64c1911fa79439e8e225db4d68a331728102f35af3673a4bebc98b9b87a63245c37bcf0266630e0eccaf30e73c55a7a817a232f9ba6363e822aba2b896c46368ee77c520af34085782370c497000464b7abc91aa1b7b7a510ed1e163c754f760e4aca1fc0fbd135e224fc5466fbd7e58973c070b439ba09ec173fe88f6218c67bf6771a7fb5c12d2290b16b8c58a364344bff4f2a52a101421ac487ee23098eb5058f66d863ef4bbe864dea87b33ea0504fd8df839d8918744e2df5225ab158de9fac1d083aa0a892760d97f4c63f65b635baccb22d91a5ea413e50b14ae080cd76e1b908c8fdfd76038554b28154cc75eb438410448d5f3002f0fae3532d08f12c5ff34b9e0d4e16d2f86082aa26239e4d47d2c6ce5a8050c88a1d9a917437dbcd51ee11f2687ee7f0796f2415be62d8f58851e23d558d42e01a85ab99fa65),
  (109,[5,71],0x48d272f1e9b6090ed3c177ab274b0e1a3b61ecaf16e8d323f98547bb87e8ed89c21a3764ddb4b0415232b1ff9a91701bccaa2eebc8acae027068d87caf8e5b7978387cb82d2739e9b685c8c284b7b2491c5c4dbded2b9aac851ecc627f014d414d63f27802404920e90078412c20527789c99b5a0e6b059ff6c3a442fa4268ddeb9ead8e1324eb05529f54ab4ac57c447d6e958ef2594b191c1b017c535823fa76a9a0c824b1f694764051d87fe22f76450582f3af0ec06efe5ee1007addac49c3a202b67a8284d6f432f2ef109939105164c9f53e0784e2cc6489ad24120097f70f95cae3e3a6f2ff6eda345e7ba5b18e9b7398855b64d45348cc7926e072fd5efb674bbbe7eb66175a59167ed6d0696fc51817916f20cb4799a6de9282476e48e3a9df8e9fe784153ab57c1)
]

private theorem batch7_ok : checkBatch 336 batch7 = true := by decide +kernel

private theorem batch7_len : batch7.length = 20 := rfl

private def batch8 : List (Nat × List Nat × Nat) :=
[
  (2423,[2,89],0x4dd165f88e3d08e84541ea4cb46ae2099c43536f2d46c16894a964c79f2ab0b3c3e5de45c6aafcfa291f62b45345fc5f0133da7b70aff1bdbda2739f888e1cd6fb543488ae1631ee9f2fa59bbdc26babef5f256a1d1b8006d50940ec304c9ff89df286671b4546d1f83fa6ea808bd82c6db3310b94d7263e113e411da2a7e4bae6e7752b5768e3a049ca1a88b366fdc7bf3f37e1a18b143c2a11159fd8f80fd890a43453652e7f0332be49bb9ff9504a4f0c1c2a6fdd54add44bb83e3ec4fcd93853d4fbe433a718c120d8ac6ea78ea15702ae230623c30f9d543c6dcd529f506cc9135527ae3ae8d7e0eff1605e477c839a56febcedfeb72e79025e1210926be07f8ca1b0e241e704f0d4e92ae9820645e7d3c55f1f18ebacc3431547cc3b32ecd2bbe48ca3fc45ab9cb649031dcb59166c3274cb20eec89c89e6888a24559bf7f2fa22e4f7e8302a49dd852bd4c38f3bb58f8729b2ccdf57c5febebcaa2d34a22fe3e1df9d43fc578d8deddee077082dc1231ddeacf03f902345ce8fa3c998996c4a9889fa6551eb970a858d5c7cc79bf5d80af1725f48021d4ef2378a7f8d9ea2488680ec2db625414009fc03993c4a7b68249f846a8aa360ed0f54cbf6453c21fa1264c70c08170850cb1723f1848264a8e8e3001e1a8a46aa0af8592d116f08c98294f97fbfec655285321a3a6389f860a3d),
  (1453,[3,7,17],0xb0ef40615f2c56ad204ecd6e8bc4a235e0163e6b0a5b0cf2494cedba53cf615e7c2aafb057912d49969b89232ec9188849f7263e787db0be23d8f804b2d2aba785fdf7ecfbc6d469f235d7bda9af37373898156a539590a907f9f60b2b489cba1a3fed66cc279f4200d7fddd6faa570483a3da62e997f3f7e7c246f9041ff47c6c284245b9658d7fe232513286b65c7144ee85fc27119f8221681926d9bd8b785b907e966f14ccd7816d9a5b5e9677e2682a36cc9633cce28b368071224f66ebee0d633a6a4daa234ef58646d1e72ae5cf4d6693cf5d4e5a45b1fa5f74e74d5f4db28d8649f2c4c888d05937562f42836acbbca4d663a44e839fe90a359fadb24cc5bb71d8e955a2de24669a05c5137276188d179dbafc31f998858b7c63b46abe8cfa29f56c9770f528234e462795ef3345e8238f6ec8e77af65d0ba0dfd45873fbe4c22041e3601ee2e46894029f95b771a40d0d0703038fc8a37740d281b6a01a5df5d7e18eede83ffae253e13f721ede0e6a4b707cf3742c3ff9f15ba8ba0767943aff5fc040178b76c9f5c9288c08136d9b22ee891e820cad2157080407a911a3c82d40b2543b786d5ade15fa493d74ccbd7c5a33966e301dc4bae0f868e001834419b0a530bf6545a4af1850a1e970f6702),
  (1151,[2,179],0x3da87574c3449374d3cdfbd7a9d05d99356492dffe64edfb3656b119789e49bdaa8e18d40a37d67ef3cfc770ca0c8bccd7c394643e0c0f116d726015f48cbaba6e0b19199058308467fe1f3e317db5b8e2ad8eaa58f01a7e91e494054e53cf168ef8d47da8897ad443f86e6ca09a537bcb0cff2fb5975e165441a63ba90815e5825c0500b03f0be140ba89605fbf9ec677f60e3ce20d67891eb2a2587e670374fab86e99fbfd424a25f4fe861099b8c7f0273879ab84925d87d673e6123080abe4e7c5c5a7c18ccbaa0d6a726a9b891ff4bd0a30914c06ef8e2acd7126c8dcf38ff0a2cde942b8f4ec49618eb8381d78c4c5e2ac48f8b7d3bfeec0bb26ec92ddf47932e7f1bdcf981792570bfb5a4c10a63ea66c0086e0cd520e7f66eb97465826bb8f2a77cfd2b55ae1581ec84d4c8b74781d0c686cb9e1787d5f83bfa91debaeed784356bc55a0eb6ef15e34735f9846b3d00cff638b2c7134c6177e0b0fcb3e1f1d9a8ef052baae5ef83ba673ed41f1989f9b6c074c67c8318005f39439db33faf20e1f99b4f5caba8d2fe99f104136297b4e001954939b428d20f2a13a897ab7d8dbb10ddfee60a5cbe1759c0df1f986684c563b2da5cec3415f337c02087e92b72666039b),
  (6421,[359],0xc7075d704ad1867756a067f9898c90fd2a14bdfda8f85869adbadca297c9cafa0a9600f6c6fd6700c5d168520b3f76fa920344c5f27d2f73d3911036f703336115e41c2978f98b294368cacd8350eb69b1219e66cd9b060b6ad113b946affdf986a7cd72cb8dde11ab59f275f3a65ba60f08f711419fe597f0e28f7c861e4af75da86a2bc47b3ba1e8d8fde3dd02769db8207c53cadd6b457d0862f412bbd07ddcb314c99659002787b15a7d8107b87de805c4c7b29d81ae2d671a88e5568d459a6a19c435d0544575ca3489a84bf8089ca6cb3f5cd5b4fc8a870f178f4e82f334e388d49355485523b8f5992d120bb743b1d94648ccebf8f5b77c284a390ccd17a3f467c50bebc8a5870ab67d156f66667f89bd8a34aaa9512a97c3adecf09276df2243478988cbd875e84d6d1f6ea0b8e2514cd3b0514c51bbffcc95521f07a05ac60fbffc05ec2f9260dfd8d4b16f1036d0393f026394f1d32ba3483d1244c37bb31ba110643f42199ac667470ffdda9bb62cd46fa2ae7f81e0e0e9288000a94faf3cd1dfc893f368574762b68d77522b063ef64d09fc8efa67aea02ba7ec5912e55efa39a7774cc9db432ebe14668d70b2f650311a3f9f73719f7caa4128a40d0426c7a8d2769c9b03d011da39d200db94acdae9ca4870e7be72f52cb998ddefd235f02584fcff46ae4c75c11fe4ae75f695944cc6f0f37623e11d3aa204d800a8f7b4fd7f5dc6402cdc911613e87805ef16b548d207e27076222486445842cb7edd83f0128761e596d90619935577086547c28cd77),
  (827,[2,3,5],0x2ce252543f17f65c556aec40d129af4aafe6245f7c5017d6f592d7e70491640d18dde19ef19d7f6e2d5929b12e1311764edf920f785cf591b1c3832164d98f627f302447327c2605cd5fadd46c85fd3fbf0ee92cfee116e6391648a0e63c751fa8d361c26c091f2d81b155cb36f6ea461ea9da30e8b79b541e957bd371dc6353c2986bba8288ff53482a2c66fa430022b5840622d6bbfe3955cb7d0fa7d218719c78465891631ed563388d579bd601703e928459d73d3120904766dc3fc0b071a5404f37abf10453ddf1bb0eef19bf3d5870b4782fa4dd68867fa823415473c4ec3f3a2d9b00237a3ef605b25a624d21459b9e977afd8671d40bf411aabbad514009f494d69d9dadcd73e538701285b8d4c1b981970f51c5c42dc3efcacb825268f87ee977d77245fae14652a6658312f46abbf4ea6290755aa00b8482f3354ba6901eb3e761a2139a280b40ce6e6ff72ba377746047e08e896b5c690fb6c6cf4346f04aa2d8bab7420e4dbd2aefcc98ca681b4116314973086636087da39ab209df60835e978f7a4b0da05c596a1dbc148e37aef631623e1e61e4ac78aba68d0feb4c80e0d317f91da1a2f92fd83dcd400394ba),
  (89,[19],0xc402024d179928f1ff877d912df54e3cd77ca8c161baceba5cf5c66cda3a50534a0701c09981b2238bee99db87bf3fd032599ea8da3066088a361b37b63e3af771abee0ae37950c830ba827d1f40483b181bcc57f2f2a82e6737f2caf2bf292b7bf54070c28cb30372dca9452fc20d923bcb9200a91f965ba5c64e2dbd6a8ccb8bc79800647ea99b10a9707996ebd4f78cc8382aa33c28719684b6aefce7dcdce70a6822b7098441597a941d46ea154d92be8c21b6725628648c3a890f5aa05b612010a5e1a34438721aebbfe6c6887a46e313f34e5e6d114b97b38419cccdc6e2fc62dcb312783d9830f611d26a2d5a83bc9bb11c0a366deaf48c8e0952e0a7bcf6707cf13904e2b59ec8989b50bc4d1da5ee352e3cb5ed2bd0d84d82f11dd6b228bc96),
  (2417,[2,181],0x99e6b99af500348c4f3ab7034748a47e223b829d31af149ef997cff241fd4354594eb6e91add66cc566ba5a6ff7c7f7f9024db9d7d1746d0f8a0c3c047d5e59a09d874e32db40262f29eff8d200da0c063213072cd462f9c28d9ce11e004b84dcbc6d41b80a95189dd6821c1f327b899f431cc69da097eff83ce446dce1bc590c659dde19dda1f0e537b3fcef9dc343cdf892610b199d122104010317215729890e111740d3fef88711e580dcac369f5c06ec681564f3fea736869948191f2365ed3f3d845c0ea450fff08c8158ec683910bb834757c0c53e5b7c7abf33d2330c0e5d5d9b732dc047c9b92a67cc22e16f36871646adf9797853b2ed19d16a01c4d3f258295628bf9dc5537ec076301bc6b400e093de1723670fc0429d798565191580dbccd09737840551eb98e6e21161e8f4b6c251e1d5c903ed9d8d967b51d23044fdab0ee54f8bdeaed267e8b95448deb00ceab90638b8e6dd0195dc95890026ae65644112d4358770a084c3a013f07871808c200648fa97f9893bf56a06ac2afc070a5514bc2a44efaa5eb9e72a1d2bf8d147258fc31559a4c06008cef116ac741618455563397a97db794163cc2a6959cdca5790544745219c6def338393ba00064b1b30083bbef84301b57dea4560103e0051340e0e65807473b8ae5ff398f9a97de75d4538c855adf1c78cf9bdc191630d88a37b637b65166f),
  (967,[3,11],0x49b6f913d5e0c5e2e5c37ce8586c904081eac96cfb98c1b4143284ac42ef1b663df7250cbb1adcd86490ef47d69d18232074fb6bfcdb54a835468e4529633edebe0733311068de260b5c1173b0f1b4fae9db4a6689ba09b0af997af2c98e40de8069c5ebee2e0d86464f5306cc11eb4e1e8ee2f3e6fd664313f8f8515f15085f888dbd13e5e8cc534351d26c8e0ee2f4c7f05d557c8fcb5c160fcc181dc15442c6732b50c9d84d4b56b9fb5b8546c85c2c422117eb1a402481cb83739667964a733776373669a55aeb6c8d223934ba2196b7064e3156652dd9a6a2794c6395b5c52b275b4fc5efeff9c4dbaf1f2c823f71ecb376ab1ed10ce4d952312e69164aeab9a2e039e3378646c1253410263752e96d47b994c42bb568d2b184ddd59a1bef642cdbcefa2947b95aa6d3ab276868462ea312bcc0a9207338cc695e97231f0e98282411a778fc65ea5485e9692bfe17b2f805cee27991ea04215a99bd7aced761db175d007e293f30239ce27f7ac95cc481e376d0ddaa2c278762cff5a0ddb8f96aee9eecd0e72f1ea18f6af2d12c6229c03f7a51a6a8bd7eab1dc628ee758d2c5e1e2dad7fadc90cc5d3f0a9af9314367a9146b3a19b8c9d3221cad977f48c7a),
  (719,[2,7,13],0x391ee2416d07ae7c7d311de81db4ca52a2b31cb6823a0aa05792982e1c2a05f2fd7fdb07599d2587cc21242eb0135411db530d054437ac28eb7f5e67caa6bec1a4651f30963612d6bc9c6ec662b6e170651070c9f701ff31299a38e38005b26758f1175de8a2d71aa1437a5f49ab1d43354cfebf104093c686244403873149b284568ca2d5c4f81f6ad2bbe912c41ed8d5d94c6c55e30c67dfaffbf39277407fd648180f3f679889e04d0db0b1a259babd3c71f368be194dc6bf56864f40ab5693deb52b2e60957d6d0bed6d9488eadeccc65afaad1b5fea0d676a0650bf6f016f0d4aa8af2b5bd3b5b50bd11857f54bf027aac5cbade6139db276d14566f437479f55cf3a24d63ab09d767ea8ba188c1fe01b1c4cc82f7578cab7b4113d7615916c0a2dfc0eda795ca7a7f82255d2b9abe41af293a6b09d614b5099b887e88179143f67b5dc86ab617c563139dd6b75c05e6a6f72d0024fc3dbe80308a6b11b7c5d0612b22fee4f1e1f224a1e556345fb653ff3fe180b43061b2e3d50816bad2e9d7e3ea02ca578eae76acfeb7289c1ae4eae42f8c4498ed680ef14f16cd87a5e169a49282c6ebfd69c179324547e5),
  (541,[5,73],0x1cd04a632c649a0a7ee2313a082501e86e18cdc716c5cf526c9e8d869c64181e652c9087aef32f26668cfd77d84aa7aa53b78ff04d3b89f588210ccee384b64e42f7d194d87954f664c2e74bf41163ffc1fe442b2f608ce7789f59600608cf20e2b724ebbf47ec4f2331dade82c0febd7e983d5b863c3710b31a227f4372314efe8444886a90344768553b909869294ace9540e39973ef08854c258c74a1cfbaaf9b4ccf53adee66c5e0d2255257350ddce6c4a4f695f3beec18738fbd5f046187bcc43cbe011bbab11ed32d25f0745cfc9fbc4def1ec5343da3ae95b4d1a105a261623d446ca34c6f5c877ccd796adbcf701e664a2179fc6eb57b4fb3cfcac45783b26fdc0c0411300d4d71e0aaaeb4fc8dcea9247076f09f448ebd6c8182116c58d4652477da8e0c5d4a41950e0cef0853e491000fcac0d29eb61fa3e00b1c4d31b4991fd637ac38acf2a9227d3a262d10813098b4840a05758c6413bdb43a0440b92f838e93bf8a5968c2d5ae893d9ba2e4a280705bea86cb8722aaed7edab8966713a7bc0709a88f28f1b76e46653acea6a2da2a64dfa95a5762a0e27),
  (7213,[2,3,61],0x35b74902f482ba2dc2d04dba97010a9f047a3eea991062a8bdc6edea92f87d8ede2dd2f3d9937fd6140656ba05e3a05f9ee111a86b1e6da24099ef8be460b9b1be88f029435599d8ceda9cb8b2e1a739c8025ab6de0dd74df46229f5342a273de3cd36a69abb0a9b94eede63a6517f2c26866912c5f09618dc106f79a551389b89dddfe82fbeca41f5f9479d1946bfe941a714c67ba00f91f78754e75a6c7892a72dffd0006c2bd7a1e8d20d77a1e512c22c5341e7f029b0f090641fa611e046ca8579e4ca639641e17a1df071d972ae295d16de10fa0b4955e2d2eb9c1282ba589af1ff54b6559291bf7ea6ee8741416ff0c252eb0109c4b763ee5ef86486e7de003356c115ec54317897b82ad4909f4d172e05bff40882b23650fabc15960e4e62c41b967f96d713d31eb545682497dd2c0e6f723b702c40778ea965b6a5e771fac75702ee5ea0b058ce90677aba4c76d5eb0a8cac573a31fd7e8d0c4ccc0edd5eefa0d8aa332ebb81be3de19fad22b8389a28282accc8db96f268f4d07825cf453e03f99cadbfb4a70e7d44704fb36601e3c37937bc4889f6b40c09c6f3e1a423cc052229c8c236071310017f8f9847555343e826fe80bab617c227c9e31ed47887c2470addd4f78d2dcd2b399ced307dfbe748841e2a4a249736aac36b3f3f91503384ef635544163536aa23a4146ce38130b9fb43a55b2245e974d3fad5dacadee879d950d889fc6c4aaa573baf308ee89da541f08e0660bedb0e5167919cf131047c016905c18703e5cf139b7f7a95510b5c546e1bfcea56f8ca5ec7830f5a2a9c62b4f3230872),
  (337,[367],0x28a266066ced32e3a653b78b716d75e85c7a89803aed1b986da73c345c3eac111e30ca280f53ee0b8bb66800d1f0eb7510086d2a407b3bdb5e816d75f5a07cd8ec1a1e230007296c71cd0539d34dabeb95998317176d1f21496084afece4809f7886df4cf3b3ecb8bb7db4f72d9258e39301e2504bc9cd23a794dd79325e5fc5757746dfe84a014c9d1b41287219a397cc97de1eb2723818dc5c3964499fc6d70f81893499556aa5ae448f676aebb8bea87228fb4d65a71101e5c0e02cadcff47f1665f0f25f271cfd696972d8fe5ab9152f1787736a5c9ee31178917773b9f6d11043ce169e68b48fc25fc63e7f9c16196879cf867726af93a839433eb41b4e22c66f982031f5cecc8c308e384b8b0275dffd82bdf37144edcb287f1171d021fbed17514b8a4c1ce5162119c98a469965df1707e9818de2bd5ff33fd50fa4bee4f96c3bea97b5c085c8b7c277f6a978d25470c19ee06c3053cca0f033203938787de40aa1a290effab4c7b594fa3958a12963978645ba8636981368b088f39d24a),
  (281,[2,23],0xf2f4d2a0f42bf444ee07f7e8cdf58332b6fa9405f4599917511559b6e7bd1500fb8a141d64e58eb887c2b0c5c543b3ab40f68b4647022438501d2f8ad918fe9f4afd02519956295eb60a334a029457d07e08b6d7ea45bdfc72bbd8dbd98662110b38a4668391e461d060d9fd8141a707218ffc7c65beac56818130e6a90726d2a87509197661a88fbe9874c0575cec88e9cd09591bdb9b08873e959a3e43b2244a2eb2403ad82b8565fa9c865b299fb895fba2528484e3e72ab202ad0ee63b68b8d864ed176b4b9b7599d6b5ee23e50d8be11d44f419c2811e271a0a9c07c78e3f84c0e4dff1133431833ee132dc6a99a6b478cb4413d844b96fb3fc036342aaedf7f3d47952b3485bdd3b3ef2a1545950c9759a8165041ffa5f513e35c274f7651a0a5bc83bac9e4ab0f480f41b6d951352ca1a854a4e0d7872c9728d5c8b0ea2b6f1f208a2db0c79edaf29fb22ce636534acdcf7305404380502f90d12fd7f5b8a3f7bb620a22774c6902e048d19c871f3f36134d6),
  (2243,[3,41],0x5a01125b5f2fc40ecb56d56a85499ce4a3f56f29f74b149c29c166b6bc1b31b1b4471e77adaf0bbe03a667fada8d0f3b5a503ef4d14913abf8a4f6d253df8ed963f1780da467a56941127aabb4edac636fb3ae54bafa5854dc4193bb179164a1ddb2815a7e39f33b8ed6759a6b638a963771bdeef610b5984f4b912a1425e0a730c117c6e0105224b26ebbb4408bcae8cd6a8d9b7c0ac3b2372b295e743593300105171936c6d157995121f4b218366e834c990a14e0ca5f8ebc0ce497597c6a386528cbfe61134788942768806e5c202eb040401d3f648ade400b8e3d798ebde4cfe01fb50e2f5189a252ae5513a899874018c30a58dd2930e807639e2d3e674bddaf90f83273f78783d3ac7b0bdec3e7b8df94ba911eb0ecbdb00ce09aad7d77a11f96ba2e49b2e2d3b0c8e9b6200ef225b23992faf259eefeabad098469dbb7c3913e57744ef80089af4e5a99d3c91015b76ce421ac9f31bfdf8db2ca058602713eedf9409c895c84df656223dea86d23a878e6b5b4d591fb4b1d78bf525cc12584532b1e9dadcd69e456606b8f12e578fc44aa3b603c1bf9fe6b13b9816392112303d73e27650e3f7b8984d817c8454ce98c1580b5f3c48331e9bb7d0389bf8e571f627b3e82f602abf06ab0727bec9832259d61a623d2ee37fafe99464bede7d603ce2927e471181af029d8cc983cc95ff5f466acba34068a6e801ea4439b9),
  (229,[2,5,37],0x10685b5d6407681cba42b137e70a20496c13be4de0cebe294d2f40152cca6669dfa2ea12f2d3f8b42c587ef0f57915873a87b35eb097d5e6e6a1b90eaebd4d140d233c4c3a2eb21778a565970159da1d865f6524a8ce027ace1105f26784bfab5caf17d3790d959079314117c3bd41498506a8b9aa0b874abb861b075174f1bab4ee35f8c96cdd1872457a24539469028d54c8cf31c6d8f2a84176c2857225023eeb8f5b9807b514229671a1013aea3da94ce90aa615c782d1c760b84e2a2de35d3450f1234e1edf59a4ec39e43a559dc5437d7219654e66da27aaec2093590f4d5ef270af7f639d58b4d876ea8d7a2d92cc5ee7f81cd9d92ae761b995ccb725e9dc7a34c50ab03d53d52e4166ba5d5db269f2e47dc8d280853fb84e0e5c1cb147c81e080e45ebd79ff88da2e51e555ac51b19601d1909526b45501d5f97d9389586a021aa11ee5db986703757c50d6ff30c4bbd2a40125da3483c9cdbe62ef10e9a9462f57d3e3de3d12c),
  (5297,[7,53],0x71ee72d801174a065a53137a3bf97702b1d2725f273492ac0a81a2234a13a0a816eecf91f6071e46a86b4fcfcd0a2582bfe966255cff3266c4b63f5010d82964e142fca2357ac6a7d0cd80f31a17273f5d575bcb1d074092140ac4d93d7d479ad1cc4475917f06b4e4c8b83d6d97cf7b9718b143836a199d297e349544c7119259b29b46c531b3740982c1e1d6d67a130a1ef8a2c1497737bee838faf5c6b7abab3486525446b144d328dc36edb14c06fed472528f6a8d9913d2d6987ed689ea0550e99b48998ee06b720ffae63715a41afcef8c765b99c70f51f3167eb9e2c00faf9711fa051de4b2acaaa3506237a8de8704132943158fb5651da1aabeeba89c2c499552d80548a038434d4a8ede20fe47adb47dd67b28d5382be5755268a0d41bf2384a66487b863c6a9d74b491f2e278957287f5d12fdc357862cd93b044d19827b4abebb79daf838cf58a690dba56226e93f5e774d516f3354b13edb668900e749329d50b1d9a74f4e33ff83c08f5164dc1397371b74c152dfd6b68c811543340793e3b4fbe12c082c05a2702d707191f173359eab829cead317c0612befb7d97637adc3c07eed0a2303606ee62c581b3dda7888cb6d1845fc7ebd0f2e0a2fce925ad7006c236d3503f205e781fcdf44e8bedd9832c4e2bd0fed1a791b406a0a5266b007ed1c649a078e5dc8b1b3a53764e4b66374af169ce4cb4b00efaaf7bd3c3e5858523c0a9cc0322a0818f32258ae6936d9046c8eeb24942e7edbf539a8a6c20ebce672e79a1988dd1325fd195db329629bf8b7ab25077258),
  (337,[2,3,31],0x5e3f89117870830eda81472599c7aaa1485ed24e16c87655dab89342a412c4d01c8080c5b7e6b0ddf503c015aad8be8f737283216fe1c1e106a80054b86f87cc91718558fb8174ff348b530f14dad16717f8cebbf33f141aebac376516828a7d360b8e987df15ffa27eb39b3a1c366ac5eb10994543022d7f58b1f3eb0f5b4a0b1b5351b540ab92692bfde966213bfd0de830ebf1f033509ab6991fda2eaf01278e270269cac937b059afbcdddcedbf1c6d8625504bacffa3be026691a0a883cb5a400f1631ebe87e92d3088e863d2cf6e7c7fc03f7b8e10ab25f5561ad0ea6fa85257f5f955d7fd39a7bfbd7db28155ea0743ec821d3c30a8255fe5f02c33773c577e737e8484d5ebfc33f23ec3290a65a91b8ac9dc2a21c76a13a43c0bd24b42e780432a82da7b32d1f16be5a44b60075fcf18f048b7839a98e4f9bd8d5a1e11279dacdbdb422f2cc3d55085b00b77e8dad6781a4dc6a5b2361630c864b0b9f6f1d29f5b6d9c3cd8db65c04dd4dbed1d361050ae61351675b1b4587fea34b30c941b77dc7d4)
]

private theorem batch8_ok : checkBatch 356 batch8 = true := by decide +kernel

private theorem batch8_len : batch8.length = 17 := rfl

private def batch9 : List (Nat × List Nat × Nat) :=
[
  (2161,[373],0x64be295553b1b3fbe738de8aa7b1b08cbae4b49ad836a3915ca2e3a6803ab63a948744afee947621b025dd910705fa06274355dc36b52d2bcdbcdd689f1cbd5689536c390952c2d61708aa4bef4e69e6b0360ce592db0e5095daf1a8934ea05ff538e5ce9cef58504fbda56ef209a4c822921250e201ffc2754ebce11a78c46e5e4e4f0cbda448c5181b05fe8f6593c478a1ff0f0c461b11b657a7c6a1e16ae0990b8ebdb896b3975d7cddf4c7ca4a99fdc2176856fe3ea94612f00e89bdeb8abf716c04037e24dcbcdb97434713eac3eaa8250de1d09122c41e59d94876264a8893b57d67954694d2739de0c5c3584067d4502c5465474db13c85464751657439e05ae62d834259bbb25e69d29b3a4e277245e192846f2a61429538dcdff4829d48f2dc4d26829686c8e65c1bebea60123056c6bc040ab29d51cad8a2933519088a55294aea7e0d6ad6a9da3ab44fcf228095dd03495437fc8d4f9bc5deee497108b420620c76167281e4034a6df01d38556c925b2cb25d9b51a4d76f66516002302a946eecf9a7b055fb09ee65953f2394a544f93a7678eb466ff9233b8d9ab4290597856e3524a10ea92cce07aca5cb2357b308a0ee0b8061bb5c637094fdc8271620ce43bf4178798421f853fc473b026330236faa8e525f272ca9c338f5add4e34775ee3d8bb30368a8958c3e05c5bb3bdffb5c42f16b22d76d97914c74f2c9ebd1d),
  (757,[2,11,17],0x18d812e29e722eb7d4670efd24b5b8922ede5d8881b0d573f7ce65078b1500769182f0dce5ae50997dfb75b84948a0acf39e9c80032c2d907a4f3a1f97896c8dd0c4849456c455aba2da976d9e0746ab8a4c31e42e20010c7a4bed742499fe42a7f48614928aa052febf79c7cf654a0f28e011583ced16e8f970bd2f1149f351ca722387cce50cb23f4f1c6c5107758f633527ed9245a4e3ac5e4defbd6e4a3c9d12cecb7bc0239258b67f9330edff3267c8aca7231e5d702d39a1680d828266baf45ece9615a742bbfa9217e6ed0104eec717fe4b6faf8263449e2d04c9a560c2f5960ae4c1dde8b2840978f61df8f23a456cdece096aec1d64632f0fa05fa09df8b9d210728c31f06678023e63e1b1a4ad196d8f63f78d211c06aa98e8aa1c91cc735cf1262aa8731830558c4a1343299be282d1e7b5045f8c9c33f3829d771501f7e5c2b4d4b1a6a8e3c8e0f39dfc1da6b761329ed3c34c2f0fd5eb7d3b372210f4062d4b60ad68233f166659e963164ae1b8346a875887792ef02e5faef4f9242876b33244c015abb88a6b3a0eb0649f668411bde8cc46cbedf2939893645f9895ef20cc44787f62cbb41cc3d63ad176c9b77eecb510e1bf047b65e826),
  (2297,[3,5],0x4278fdc6bbbbb22c48c3f31819597d44d0364a24e330c597dd01855c969967df11b62240a074bc241bd9ef297bca02864efd79d15d18f0dc8def79f4444f9fb6e7e267610874c7940d0a853a720fe4c997807248012b61f3260792cf6f7c7cfac3309a905a24686f051a918abade3910bf27ea369712d376ea320c636f74096bc70f5daf60bb0c7aeaa6495f8d7f059751df3580e2542baac16b8f4f07a93195ea93f0a2ca8bc8ca455a9e853734118da8559fc8a0a1b53722e52d40aaf884ff53a6620ccf29135b65f54c213087d11c6f71a8b810bf4bd94639f82a3dae8d829a06916b43f36e4e898543f036c6b9bd1209a3182eb52860310350240650a043440fe8b99cde69131eb1684fecceb796bc1695f18f8febbb46817a5f6cc289c308cf8daa83e57f48ae04d50f22d64fd3bc1a397c16df795a2619859eccaf470c84022cdfe2f080044a3052c67574c252f68baff50d687c62b1377a7724ede8a3d64786d18e4bebf79a3ca4de7678c62fa123f9848b73bb1ca90ef07c68a7f1641371a231a528ac3267703414b3a40855d20f31fd5250c7d35a49cf95bb0fbd518ec4555d8a7066acc5f954e6cba1b8a2cad63078292cccf7c8df8692162d0b931e0c6774805685ff959d1a2bfb6f9dbe9020d73ace1ba432ae963a9550ad800cc2588fcaa6a7a26d455240a0a7e2352a82b01b36049da4ab473b033153911e0e0472d3628deff32efc5c778),
  (2081,[2,47],0x57d7b0d7f4a6871af7cf42aff6e5af3a32dbba268d5a262454d0cd903d938ba5b3a00a6ebd1694b6682b2a4a5bde0ff85e2790c0250ad901fc3b29f1f4bfad47f2702d4ad1ccd7d2db07c591fa0fa393955beadebde5e245964c74edbba418391475702a9f2237f408c41fd04b06cf67334eef867cce52d2a8752377537ab13bfb832fac75eaeabdecae12ac97b55fc3c94f37c4294a2aeb0d0203285a03c35eca1400b27487aeae9f1a117639c2364593fe8d580f0ccc6f2639a34f551d4a99bd0984859dd51110a97643217dd358f9aaeb0f1ffe88590f7645aed3fd21b10bee2ce7aa737bb6c3a3aaa16299f15f22b5c9337e0e54e9ee236da6dc1f6bc5606af8f5a421530328ca8a0504f7bbcb5c3fe1ff4dd5b1ee830b4dc9a763f6129c40953d96e694f20faa9262e0d9b5f36683dfff4212a58a40c01a52981afa8ff21d3bef050d42fb72eaa341349f26b6f781b51ada45b7842aa8991bff1149cee1f1c71c8fcf91218fb22a8bb35546b1d6111860e8933f72529ea86504e89f317fafc2a16830a8867e4efe1a0fde121b2fe43c2e4e81cf9512a3d41c6d2c3e768dd89173b7623baabf99b5c60ca74d8981133acc11bfeb0d2ba19c8e9c6951483fa213d2e8911d10a1f8fe6a7e3be359b9db35aa7915844bd2e2681e8dc831952ec127f21d00e5735a2b0ddfa9d39a5ba314791c5fca07f8072f0b760dab59b09c521742b65481),
  (5879,[13,29],0x13accc7ecfcc009e3fa1eea65b8a5e32a1e10065697ca3da4e68bc4bd87d980415d7575c9543506493a7d82bb2779d0fa6bd3ceb9a9026dbd672f62a11064ebd4e4264f4aa5d90ed8fffff64c56fb7906e6e394ff3a72018da9b468ac2ddd51d63b3724ad22031c8241561e5cbe6413d5857ac5fb30e7257fe8e127ad84a5c1220f9e62fe06ac73e22af999a6ad32c1c2e1200a815b9ae6e690b863dd5b659442158032c1c15a7d90c84cd034a51f58f931e4eb47d4edc66b146646c6e5ce04dc2c0960a7652c0ec02598811eb25c587a3a12172e7229950dc4fe1c2368300dc18a97fc9d15129fcfa41c2e0612b502f77d62fcb8cd240cc16917dafea31b52ae02e2bbde50a2138b49ff092e120a5f89534fe0d0411ff5bb5714832f93c36aa3ec1daefbd8f7d354587b5589fa28153cdcb227f8899a4a12ef203a6927c1a02d76daabaa28697382831beb7ba51c12884010293b8b83b6f869d9b990c69278c963fca7793bfb5d8e74ad2ffcd3326f6fce473da8703e7397c196aa291a2be8746dd5e1aee33575616ef88e308ddee4b3f0161264fb55b8af5d735926ef9bdd3cfb555f1a4d254448617324c9ed1e0389dfbd1c1c5e4dae5f6c63c08da7eb4e5c6fa146eb40e4ab006c4d8dff00fa74bf25978966a79e6042099d5a947677553bfc015c02e33fd038169fe9e14dab5f795d760544201905fd19d9b822a77948a43d65202c1e334153ccf185079392a4a11d0e7164c561536ed361f7f2ddb755255e7b6c8013a83467d889dbb830757f034607744fa681af6ddb4e3d792437f6e56235c64c50e0affe86a0d8682fe2),
  (5147,[2,3,7],0xf64fec6b38d6e5894a0969728868686ee072abd5160a836f28cca29fea4436edf6c19dcf347ccfac2a87810f92969b1a48860c5ace6a0e7424564cbd0a61b5e7297915b105e985f2c1b071402dc84e6361ed289e96fedadff199332fccdd7552ccf1150dbf1d828212b14aadf3a5be3b033fee8c12728bad2b0884ddf7117d2933b3c113730a80f560386784a9ef414b87fed1c13a3691d8de2e426b31a5d02719f23d30023ea8cef5306c42a13580059375133aeb3c45d5f35ef52e809fdc8a977430f05c1883cb8940512a12255da1a161a8ddc4576b91b046b378c6618d0412a90fa2c9cf93415441a4875dedc513e75b996e9cbddcf1a4496a9189d35ae1710ffc74bd2bb478029e7891546ac588ea3e3427b33dbb34d697c45109b3b2044208711ab03f62870713ab2e738f9fac1045fc8d777ea551726172b4ec3e7ef64bb3e9d8f8749afccb8b907eceb7ab93c27ed74457279170f650911ba13b35e6063ad75f06a3429be99204764e01e261dc9c67bc2af75f222e08b920207420181323d864fa839093706484f2c520c3fd245bec2869d7b4294bc1a3674b0e045c96f9a9183f1b9ec58ebc694a9f3ef164de7a88cb4b522cd49a5f2b737a93deb7916fd3df6763dfb2f28cf969175a88bee1c2e13f0ba5cba4e38ab34ac0bb6d39205b5260f86a6854cdf4f0843634cb064da7470249d10fdfcf9b307ff79f6f5ec75bad76df969c2d54b38d02263ef4f52f2eac46ea56c3803d3afa7dce364ba48a419334694954a870bd71d6e878a34a5e055954b6c6ede434ee916b1f3a051c066858b54af31),
  (631,[379],0x17226f27a99a677d3a8ca2855c9d481c5b5d35b1fc15fe99f1d2caed60029675fb82f76cc81f3ef19d0a98e3cfcc5a046e57207e0edf6781aa632f29bc84b8387841d182c2d4daee6b6fe2f7c55aaac8dee6046a0cf9c12a78f9c7a743571785850b6d69a51d1d4bfe711891e46a90a780fc649ec24ee382d2b042dd50750bac468c904357094c9714b9fc632c391feb12f00db83afbc631decbcd1a725683b86f42d7bfe03c74880414faa08cfd0e77b8a1013ca24a64fdae72f30ff45db5d2b5834611d1e77816d4b4174ffac21eae858c69daa7dcd53bc9a4384cfab4be8fac1e6ed3e26f7d823a7add93b72f6638c0d18aff2347c8e410e71fa85c2ed84fec45fc5a2aacf2cfa742f87564d393e238a91ace854fe83c3d5f1c86e0a110b9b0180b615dfebbe018c3ebe232e84a1f6500ea2a6a6d28ae533ac1f0abf0da22c77c02727c3fd187b50a7a5833eed535e0084d4a9ddbc4da553f8e7b8814a91975d0518265b751b60b59de5b6f92a5ab43935881326f9f9f46d8ad2cc4f0e9d1471f688b63e6c6f6c30bdfbf93c7e45908dd84b9da7a646b299049244f2a0db6b4ccc9b572ea55e9e391cf7695eba9c36e58bb48cf3dfb0235),
  (2719,[2,5,19],0x9c751608a1ba68cbec1bab0f207f5e42a0d2c6bcb0cbbcd2ae927e1e0d0708f3b393807403260b7a1dc473ed19b5e7d22acb925e0696b06fb14e81fcf0a82f7da3a634ebef37473218b9a07cc9035fe8d712340a1210934080fa2ed6c7919c1fc5fa7eac7e41e572b057205aa955b48d7b5157cc88bf4c964b2852d97bfd4d61787aa95081488a39f964164dcde50c0549be750b8716e36ca822579f8e64488b9aacb69d1c42db3bdcf1a606e515606d9493042c144fd80661d27dca8abf54a3ac8ff799bc270007089d7f04cc8815301d75385a46e7f4b703aeb5903feab62165bbc1b49251c00fa5acb36f6db7165e0ca0b006ee54f365042c1fd235143976d29606db1da4361706f61a599a99ea018f1917dd07ac452a3a30166833e690f9f0650a73c779d2dde73416f8162b835fc52d909d4d93629ec154e930cce45fe195ee88a973615769e1da0387e8e36f68289a0c92d0b6bc9b2fb188ce04149471fb1deddd27b6a3ced311a4454834f267e7e2bcd9ca8e2789d1f97c5e412bb12a0fa6854197e0de247946a27fde63ad4fd2056afc9f5e32c5932f4480193984496fe062d40268238960374c4dd891f878608fddff80747ecd5f140edc1edcabb7873c7b16625e06c6ba1799427c90557627cedd0db822145186c7f4013e41153274f03c827696f551816cb16f79228084dd728415c4eea9bca8537bbf85c6615913046e590b298d58b929205f053e4f0d3b1591ffa1aaadb0e0436f54c58a),
  (2179,[3,127],0x2e9a936255003b7c52e8314e5773e8bf00408f471e6fc7449dd0e980cedc6bb8b0413b1125098f1d10e1d73e559d506f2ca896c379a2bd3ce18d68269a55b708a20200772fc762d48f80f24ff5d2a18bd1881e776721f00643a9a1ba9950e87759eb4f0fadb5649df1ebba1f2e5c06969e30dcfc0e7aa3ce95c28ff342c3eb2118a3b0ea6a74b3f47561c20b56bd5d80e318a01cdd163730bc4b0a5c987429cc4a7422325d5b7350023a56c486924cfbfa7fb4ca679ff5ce5493ebf1c0c06dedc08bf9dbf172faee429cf0c4086ba5646668bc61ee43b8b7c58f31220cb80452b76cdc6c17c243024ba226bee5ef78e21525df72993cdf5d5f0274b54508586ddb87be88dc32bb9d16cd19d6d13df7ce962c43f5257a3f94b0ee8bb665de1aaaca312f7e59a5ab77781bc8d0c2d854e57e3b4a037921b792cd424e80da043ca0b84058109eaeedfcc5f802802ca8a504071e30d6124b99f786dc732e5f26f15dedaaf1e8d422c1307656e57ed4fd22ed84bb707cc6e7f7192deff33019a207b6f62d0370e0e8007e1c76d90d143a9991a2558877a7f5c0001f268e27eae44ba92fcde519c83e72158cf1d556e36182281f62d6ef4d9007c6ba26c43b2539525c72d34469f3f19ee86bddb362f64bbc0cc5f551a6792c4b812aaed8f3e658fd7233781610cef58cbf1e63c036fae18e56c59607b2db4859264eebe056b096082a08303a3b3e4c7c621528a9d4a6869577),
  (2741,[2,191],0x19b189ca209d38e76b01e97f5403a404492d96f6be4695361e2862e838e86400dc867ccf46196afc257454986a2af9c580ff58413c760e5debe539652b8b85d7501e4355625ed7791e444254158674140174a55168b03fb3215c46cbb7d7016069f88f926c336a543131ce5ac582bc621fbe0694efcef95154e42b42a42c2b9b67fc0e95459dc0a248781f3a03d5aeb31717d386bd85e8a664355d723b2afbf9942e8963e522c5ae14af2120e6ef1c04c443e57a9212c33aba439ec31f8d61e0528843e687f052b362a9d67ffef904cd8d8d15913cbc69e7fbb0f86181db4efc7163084472070020b1b8528c6e48ea6dfeba6791b14d41b61143ebcf9dbe4cd8b5739bebf491a8032839f6dc6df7587fb551e7e973019f1b7bee353827be7181d4c59b7be217ce1843a4bcbf981762088b1260007d568846b3ce88c33d74508bc9853e01990eb7f45a9e9a412bba484e3ac8f6d2ebb3fc8d3bd8e919fa808abfdd8dd7062c910a2afc376f849b280cf3d80495b3448864e62fd7d40a7ac4c505347668120c1866832ef59c624545395062b1a4488bb17ed5649a56a8d4b4c0fbf3f42f33039cb973ab899271ed5130a132897b57dfa898ab9a304ed3e6be29740f2ff330c512a9ec288bd8b2bc6172255d0a91c6d6f0b82933c8baa4065f1cb9696b13d2207ec0e395377b81d01e5ff19b2f74f22ffb2e3f1b00e5c0e77560a0b1d0e6e681be4b2ef89d04b3f99a26aac332ed252a67ca5459fe301bb9513c4fdc6),
  (149,[383],0xd473a5ec12684df4b7567e374612c16ab18a999c125d195187f647b1d09af538407acbb8631cd3f6ff191518fe2770bcaec9e9b90369848fab8ccd1574ca5c11f7c9ee5f51dc0390043d94712e97e18c94122b451acaa1494f6b315524e740a3b56d46b934c909932942ab8f93d0b69b68af0ee14c7a57ea64736f2f790a5492bf643e6f8194fee4fa2555d36c1586bab5b6cddbc7fc84220233b9226dde267d0871dd78be082ea1de95579e735414493adfc107570f46946e522489680d43d2cbd1047608bd4981aacb313b02583abce2b929a78ab5c6a51b2e0d65f00fb9d97319f754651388afc52131492fa233a14c0c65dc813c84c6e766872a1c3f0060cadc43a80f67debf693ec945b39fac3d4700876b7ec97cfa6a0200de4432c731d4bee6ab14d40e9e1ce59f328e5b5fc9fa2a07c319b158d04d011dfb1175f14ca40cee20be9299cf031d0abf2b9354d54275da0481c64d5bb4f),
  (619,[2,3],0xe97da11154f3e2f5bc638a1a06772c87b3ffc1cd1e8c40f8b8dfec7ea3991ea076a6fa61f17558351846c8a7c6af49c3a6e379e5904ce2bed4ec0fff700a68900190bcb1b6127a3c4a67e88078a66946a6cbc3dbe24d1c27ac9ae170f314ec968a51d9da3d6df295dd64e7cef44aa43f631a7f98724c75bbca9caf046ad301ac3a2e536d8b1d9677a7e229167fc381a6dbdd1f78b376971b6a95b35f95513bb8f996f384a04aea65481bc30d67fff782a46ffddbbde560df7f8a2099354d404156e19e38ad0676065bcc2619ff3f93c1047ae8adfcca253ff47cc88ab6a7eaf6e2ada60f4dd9c25eba804ebfa3844c0e4b0fc1a5bdecf88431e7e2a2360169c577ba71088419506ef62fb4868549ad61b2cc31c5f056e21f4ce9bb9cb7a0c7818e9ea7278b354546f2356931c514dea5d51345c58ba32e7b90d73b20c705e52e2faa260ec3eaf217d29b9bfa0fa59a3d0f647dfef3497438bfb8f37431685b2cbd2991bc0757dee522bc689f9c01688c1607c612be4939b1bb9df302db614e1d3ea7dcf6bb827b29c162a48089bf42a1ccc0b91fd45195d67d2a13413b6cbd7005bcec3f6787c48161fff3a2882111158f3cde9a5fd1f70930624182ab),
  (2381,[5,7,11],0x1ab734dde876cb2bcfb8b73daaf934f7ab5212d285813cf5fb060a77e5aa21c787cdcaa10193e1ce4e8cac12902d0852f0904c93e1e6fe979642aba081e2343d254e9db56330616ca20794a1efb6c827fe6397d12648b486e87280fa1e6200fc916e860aa53573b30ad39471d2beb1ac1ee966f3ec4e2e91f70013b4eb922f195a1f10ccf4369ca5427160d0b8e9000be7daa936d3bca59919d717089be48cf4908e2a0d7c5be733647fa0e5e5e03b31a1c6a7558dcc46310644ca2eea4c5ed0b9a4eb05c665aab13f7f9528a44854be58901a5d838c3520858ccfb80f7e9848bae5a49279d6ceb3230862f021fc64c9f90503721ba0909c3205e437dc368e6b9e0b7b22e247e9d9aa18024a44839d038deaeeb68e05e8f03e9ebc5eb10da8648f74c9fe923ad03d70b2a97d5e79cd971cefc8a558ed22a5684814d3040837355909c5bf178980623ec2406fe3ae469b5bb5a72d1f8e3d1bfe08e4a257e32aee2c13c3240a96929ab3f11f08897e7fbfd87805a4d1b7f9e9bd3e80fda29b20b6ce6c66032713ab78314e6c85794e7f34bf02b62bf7b0668530ccde18b6df641bf02a4548db8fc147d31c2f5c3bd4b8ea1073ce7976017009295606c055fd90f0070d9152dd12e30bc34cae3eedbd87129336af689545823bc85cd9ba02ddc1eaac20020407fdb942a6cd4a45c73edb44717acd9b5cd2b44bd29d6957aca54576f6c97d23d9c401d91de6dd9236711690cd2c24b564ae1bc6856e4438),
  (17,[2,193],0x34246adc61427de5672c522ce95bbfaa9566800da9e4f72fbbf0534b4e4da444f8a57db87f1f0c26dc30e7f08c9088c454f3a0aa216f0d38f5f85194f0f8c3d9eb64d897c2b48ba8f5b42ef79254cbd40f41179ed8f2ed9123cb9cac2ce3c60226ee937304f68cfd5cae459e87889393717ecc11ecff4c59a162c7625ceb86ae4a3ee43e0a9527e374061f571c4ff84f69c64710ed7a24ded89cc9fff67f31a95cc64cce3eb2397f5e1a7c5ec21fda89a679c58d82d8cc92093570f7306154f96744739ad9c),
  (3671,[3,43],0x1980ae4a011822cb638dc4e4dcc7dde291a5d8f7346bc027bb626c0b7c5c1e019f7ae3e886619e5fcd0f81f42efbae0ce9e74d69d162073adddeea4de3ab5ffb29fe4a2d90435cc223066271ba8860db37493069de77d1e7e82ce474425f9ac82e8918602b5461abb708f01e96c5ae0d515c2963acd6d1f6c19c2b30ecd3db41ed2c32c496e4bf43e1c867b136ca45c7d50c19c4fed7ccaf6f1178aba19e7e25ba61f76f4b8060d6ae0df7cd5c5b137555aa01b1c9602c80af6f7ac9ad2983f21acea7374d26ba4863abc7b33864b464ec58db8f5e9a2d7f1d77c6fa932e88d1c172deb15edeb14d77243175510f0ce25bdb0fa543393ae840f8710917a625f36d76e1ef48656f4f2f286c0ec7f12eb22ec48f4841ead6368bff669a8fb8fc2ebff52909dca0fae82cfbbcec704c23bab05cfbfda4e1fd40d4fd6335d7619bbf58138fd6e96ad893ff79d611a78d76d4ac36cd812ae78f050d24dff42f62291ba165c45b447a21f6cf24102e049d28d60b824f02abc65879a78f10b061302b79fcc4e4e9dabd694b51f61dc7f82dcd3b80ce4994e977db531b448467e79a7ab57352b5c63a61c9c8973fadfd8f3d946b899d9f544f98641aa22fe210b75f97a83fd66f0af70939373c56e6c5ebb81fa053f34af2d37022cbc46cfb2e85975f9c454063b981e6fdce5b712e503612e0f0b179a85734ff24908e7ea6978916a01f54a367d540e113fc9bb2a5b5a84f55b2d6e2ff6f9597323a6d25142141d8b4672e10c1073f91465133f38f16f261f248db49e5153327bbd4f225fdcd41)
]

private theorem batch9_ok : checkBatch 373 batch9 = true := by decide +kernel

private theorem batch9_len : batch9.length = 15 := rfl

private def batch10 : List (Nat × List Nat × Nat) :=
[
  (4259,[2,97],0x1ae16e67b5e8e5a8e4cdae4ed2d104fbc8210a1d36fa6d86cac905534038aaaf4f7926f544edce4b04dcd2470bb56b3cc44cce24b5fed403c093ee3c68d3c73b7f462416d8717900928126d225aebd91112352c19a7fc36b4a3be4f1d2eab89aaa07f723b0f93b4d953d47dbb875ee0c93b6c9ab1761815a61a5894978f680e836a349e76b5be84abb7092c31f493a087d26d44ed4d034a944a9c98b21fd68d8b2c4371c9fdf6c26a2030914517375b45d56ddf288ab9f38a42377e0da5ab71f62716397ac0071769937102f60714fd4e123bfe979d4304d55c5500704a08ef6ba821d6d43d133355739b9c4f19db136af43c79d94a1ffff6196e79742d7b208c628bd20be01459e2ad2613bd389c8396be2ca5049d090494792b5379ed579b6983a16dfb749c97e343baa9ff756a7d293409a62210520bfa5486774f495511bd05d19bf9dae2b1452498e70b8bf119b91a7186c2d0c45ba5e98e219a057687ca9dfd095f9dd3ba755bfdbbd588187483590d37730b092be4cc489272e16613ed5d52e65134ae27230898f2aa566aa5054cca30c33778b07ea1ce4cde4bbfbb33e8b5d0a790d454d60d97a879c25d36833637fb6ddfbc332c35d248a5ef44d467bd65412d16272fbb8ac02c16b347191ec1aa2f40caa4d44d38f984c59a1c41469aa7a800445ffe65e6ce86431b34972cc43149acd3dfe64860f3e57cb65365810a4171fd68dd4a44a9c58443d49b899097bb3054cf1c134cc1c506d42814dc57ad3ca4f27e0456930ae3a60244bbd0e2980f7cc9fce56fc052e73a0f8697616afebde0e9c0f3de272),
  (719,[389],0x30030a6e2d41fbf20f791e6ae52221266d2e530562e98b743c474f51fdf2c638724c6b8cb5ea72ff1cde5fa5b442b3b2b7eb7d5930a39381516012d2fb683067de090f95ee955621df4ade9dc3616b2a4db28655663209c6a781922590c5e790d4ed6191d170278040dd95204f252fc214f4ba4780441af800fa39cc98d375f93328126f0de1d26e5b3ff1336171f70c09de6bd19290254e45a72ed0de99a05c120eab898d9fa6a9c3f76c132b3a4cc98d66fb20d6aedf2168bd5523b6dd74a08d2a2c2161323db107f685a44d4370461215bbbd99e89b6b6b8f85c46873f3c96563e656b41bc809ef7e9654f4e5284ef2e6eba68c2695704bcb1bbca10719bf15fb3611ec5eab8610399bdfd0533d95dd980b587e75064a2ea8a6f9d2917b0438f960831f6597a401bddf599d0fbb2b1d8d18080d2a836e1f9567b005e6ae5c4ee10decf6cc19738f8b12f6bfa000bafa3ace5bbd67e231e0a13979841b3d68e05c9226626599dd9c46356f63d0d0d126a444a13d78c365a680f93e0ab7e813c94598d5bae255956dd401edbbc01cb7b9a454ae632cc03eb525f2e3ecca0da76666ef459f2a83b3c1e7d82a1a75fb59af47c309f1e0c8b5f4dc869428d776c34c7a40bfbeb3a9a9c0d33467f3c),
  (677,[2,3,5,13],0x26a3aa5300be34d4d8382676f5dde4dcf31d1594450f033c38d5317feb669f0e5cbaf2afd15ee78cbedbca7bc7e5a8ccf0e1cf2f5240c953decdd066be5a1e0053f8974e3ee5f4a67085a6a5efd354ec0f3694b254e521caec328a871300ea60cffa09e38f1e43b0a779f2fce41b03eda8ddb3e067d3d47c3ec7cfe9f8a0f84892ef5321646b0ab31e97461a4f27b759842f736034f41536137ac974fa31e86e18cba4ec8c0432c2d0e5e911452937f673028e7c2c8754a525c0971005966f00120454b1b4c365e77c0048c85759ac5ffb006268bc78d6152cd590996e77327d30b66a1d94d61cea6bd727b49d331dcbe8426a3c515fc16dc933095e96d7387d9d0c44c0e145a6efee1eb161ec2d66878ce68b06c85d2b8a681eb6ea60357effaae2629511d39c2b4a80879b63d497be7579a8c5575c648867dbd01e19adbe8feae17279aa160851a2c65e23a31e479a2680a4ecc48d3019c81f0b588409243b2faac6ad8de8b25a8f6596ea8d736232f690782c2b05525e7d843ae6f9abb04c779eba5a2ca7eeafbbb7029da8f18cba7b762ff9c9200d08cc5718263a042d1c7868f62aef6fc5fa172ffb6f66cf9321e4d98d9b6344fd27f9886e70518331d99cf5af7ea58dc19649270),
  (2081,[17,23],0x2a9765969fc03a8a74e00073e4befe31e20d4c9b253518375da1e4c6457d3dab12186695e1be867448c9561855d853b097c77284f16dff71aeae70a732e1e84eeff3144d2764ece337a239e3966f4a19ed9ecdfc9a8127c87e7b7a327324e9163da684051d2524be1dd6bdc9871413a975cd62734c92b4e4ec790e65b3aa712cdd456319ab8f8e4dba0746b8f9f6d23de258f5e3a4331305293d72e307f49438b0762b3355fb87d0d1a424806a56629c62bd512b72f8f075ad0103dbaa31c4bab9109e0a096310b367a7ff3fc64ae04107032439b3d30dd81774bcf21da41c9d21c2160d6e32c508d9dc84b6e04e8877ff6bc3300c0be92cd7b18e779bf5ac094e5f4eafbbac89f4c355322b25c3d1d844333601f8df81a587b58a40d083db1d98217dbfcd7c51504eef268e4cdf3d62370f11fbcf8943fc3182e707c91ccf9beaec5ed3735bc76c90fc04f8038c2da7b88ac375c715246b69941d455c5f0048e7fc99a399cf7e76cd42f076801f16a6a5b922cc8b01f76b386e04ed98826c08b3ee2d7a7b466b4d97825dfdf4a98dcb88dbf29c1ef0c61eabe5dbaeacb18327de635cd87f6e17025e44cf6ec1962f37049f33cd9aaf15e1d399852d6ace4c48341650314dcad02420b6e00e721544d9ebd79fe605346204ed2b45defdc6010a692dda9b340a0f0385341e76bf790d1e90cbd5c9529bd3652a7747ef37bdeafb2cd6e99a534fbc6ae5e6f970a09b334a2856b3d2739d84b4cb9767),
  (521,[2,7],0x18f26c5ad96f5439fe31045607d10dc56c13c7a47c7e97e5de72877b2ad6087ace77135e3c150828afedc13a9cf880c055c6352d5d5ffe6216e6316e93deeb5d100793aa6b8a1717bb572d2685cbaf4e04356acd2db5fe60d2bf0d642b800c87ee8342d8749f320da04c0686e8c169272b111abcb1b9d2bed939de7bacbdced87dd67bd507727b6698c0dc271a706d359f4681ec468719069d8854b729e8be53d7cdfe9d7f26b1423b1979f68b3147c60bc0313f52b46baae5c6be34e4ce09edd7e0611f4c6f5809bccb5a27cfb2af91c211576b526146d7137ec0f423c276d59fc559156cd4d4778c75868d54c878242add2d5388b40d929736d5c5a5b76a985e168d8828fc6e9adb1b6f48a497295d67903d4e2fbc0b9f52ea6165713efe1b51b8f62f132aa275a038efbeb1598da15678396ca2ce706252a20609024f5fbbdf8d0131df9bd0d0b93ea7c674cd40449dca920c710c6d40a3fb71d32ea765d3d4c9507ccc97ed7540a42e0c58fddba3e8e404fd252ba1d3dd7832db5e332dc41144eb93b572f34c683e09c03a905f5331f1446af0debd1b5357e5f2031edbe7c8d72869ac995af8a9b6abaa5e48698e727c8d2627d5ce22c99f),
  (1217,[3,131],0xadbf807b1bf35e919b3ddae630f56e375ee858216504eed73ac5b3ed0366e8ef1321e1b645d52d6ae043ee636fbb0b12d02947583cd9350347109595146f40a4e5bc464167db72c1af31c0c6b9d7a17509226993ea5947bc1265ce042d40a3c712b4da66c1a704b0f977067429768ba3f2c23f1e1e0e24d83401943d7d2007f5b7440084974272ba16c12a7d463ba5dbba5d6a57976217841bbe90e9c22a612f54018512196d94e042d3a79561f9861c07a38b8ee71f70a9f112980e940a5ad76e8939d423a2f2b3b27282b285fc009c8518dc292e24b34d811deb8bd8ec717b703a610d81a365f08afced06d46985b2697e1959b2ee79e837b3eabddbedf4df5946975d88f52f5ad8e01b30985a42c8db4ae60629a67c5c62b3cc7cdeb854903350ef8f6f7ab2f91dd987370b869780a2347d8236a535891a6a62dafac3fc6bdb7e674fef4393d76ab04c60c47b3ce562185eafee5af2ac194ff9fb2ddc31812192746a34c13fa0547a70efc74bd0194c1f90ba65287ca603062b3d75ce97dc5cb08e45ea77c0578be8e4516a9f1db4d1cfa61b01bf00dcb479e676c98f3c02e5adff841a94c0194e58494b3f13803f84668a5fb6f8215a02906b0b9195f23e61eb7ea805ba11cdccca2281a7ef32beec715e25a77a18c8bd4db69f41dc0d14ef02492f6798ce79d8500c7f5dca615bc6dc1f6b446b5e0),
  (2729,[2,197],0x9187ba10254efe273fcffe5e3241fbcc279f919faf654b11c6fabb88d49d6699628fc91ce3c595d971f15bbe285d0ceeaee16d43b59fa839b3892bf60024e6da628dae8058ae471fda2ecd47f8a1a6b823339a7d84c5451340cfa0a8cebeeb33af7e42e95472eb882a0d45ff7b1a9909175f60e42ea86b287967c826f68a03503047bf08b30854468713353201f4fdec7894484e4ca851cd578f0524964c24da08feda873cc295d67bb5cf84a6908b48d98e9a493d4da3a96717848a1a4b525edd50c1bfc643b9a063e223f8f3cd59f63cbece5fe0844b41896518e500bbdc2b00ac559678d2c3eec0447aa7ccc4c8ddb133d17af483b1ee62f1937f7d7ba7f920dea4d3f8dad05d3bf5be098a8a859154d07d38f5173d02182ff714eab90d43042dc7f872b4332276cf254d1d238799f5f53de279f188825fe812dc68ee2ecd9e61971cc8c6f14b2341348b8004a1c0b9377e88d1363ccdfe04a4f20f9cbc4588124ef66bf497bab4cea528c0405f288386d1911e59fb852b39d960e6c496e7cf99d9690e08d41015146bee5bcefb9d664de1ed1287514d4d8ea296fadf7983eb75ca311ab7b55ccaec80f66da83ece85d08007a281b2922566323f37c0a97b9298adf2c5c6364eabba9f7fae2fd2e8b43a0fa781f13b86c5fe45115fc53b94d578fcc2cc6d353bf1dcaefd3bee588ad933ff990c26bb9095f046bc51f57d1c923f9e6a1c5ba07c03551a80556bd1becd9fe8c57bf9413272e95e82cc0da99a763a4748e040625bb817a96bc503a64ede9f),
  (383,[5,79],0x14d073ea1d5d60ccb502f29630c810e479e9103623292278285bb9c9625fe0ff9bae93222293b50dde085a124dde7489b75be96b805fd208f8222099749f7ff679d30e2ddad724d40163c4fd2fa9e23671eb68a8f83baacd8d4d56e20bfcbbc43723cebdb5d9672495d423b9f762da315f7e59266ec99e750976a7ef1ac802b7f299fe2908a081151f83330bafda7eec1517fa0375661949b972ea363cfac310c482f2b341e4670a1f5f3336859363e9c849510cbff8596035039bd915bb3c811c08fd8e24e91a64d3e16f74c3d0b67cd7398b0eb38b514ebd8b4949f0f63fb6c0a1da0f21238be223f39ce8f70f6e135c5ca65b4bec396d159af6f6f339d9bf88d1114bdd9d273a89759bfa17a07087c08223420f1bb9b7bdeebee5d0dcb761f8087af5075111c3241609cdcef4bda3c59c9c608bf34cce5ebe0aa3a483fd8c1e291a02ef191705c0d39ae7752970ca9ed324aff906329daa80fc5098391785c3f8a0b6e2b3bf1485567ac37b7fa4a6ef76c21808638cbe6de38caa233e343918e837f3d07a20f958ea761080b3ee5ca59e9877a24af10d2466ba57b34615c4c3995c67ed3c029d),
  (67,[2,3,11],0x257c88741ca6ed295d5cb6a0ef09add357dce5b99139113adeea6d92456620390641177c32f3c8954b71230318d709c508d300bc1605a16362971b750102382a80cc9ccb850ee76557a6ed365b140c6e6f7f7437f448c5565b25710d921a48405912a5c273e0023548032f87f33f80e67ca249f7859eab20a1379723a311657118ff71b542ec4d5e2d0f082376f19ce6e3c515a904e91acf6ca4164f5132522ccf27a43b915ad804bdb279e81c73932dbce5127cfe1f8f286c8187f29d6cc043bdad295c0ae382fa882b6e96ae4ebd88c3499e7ce6fb7be836f3f07aacfdf4153492a728e35321938d60a4cac2a03dbf30a5774733af047a11742dccdc4d0cc50efdec245bd8a17aaec99d727854c7539687815d2e71dbeb1c72e5de3aacd3b3fcaeea7636ccba3ab6cff904),
  (2357,[397],0x896c9daa603e7cd6e7c7b043ec2fcc9608a25b6bb8779d4fbab815768a8072b9b0590a6be9f624276dbc4c4010a67d06107242d3922735f5b3e23d54abdd90b20a6d4ba780893320276ae2652931eb18eb62ae65832df409f70f3832c4641d18672874ae534a0ac85cdc55cbc6563f8d7d857fa29337dd485f49179ddda6d919ed15afbf6f368f8939341c79fc890b7cd4b52415ad77d202c13aa0ee9e8bd8d67775132e12f9891074597064ebf7f9a8ebeab07b088c83c668ba4acb03bb9a6b31485604b1125d49efa53757095deb26f483915c9159d79bdcb5a7be3d12e6691810b46db8fb1ebd3a413b037e70ce2c3dd2c2c07889b1474783c379afaf79621069014c13715683d10ae616c511409738255162fdd8b8ac197ee77848a06abb1eddbbc3a6db5321781e356e9d9cb0fea90df03dc14dbd5fc93d8041d9f5402b9b41fa92cee32025299bd3eef489ba279246a624c46d2ecbdb5834805a615274d71b25fe6a671989d4912228aed925c6001ae13b069e0dc2ea5e3101f4ecff3aa97501890c8b15d1bd9d44cd47892c06915d656a59c57ef98ba850ca86f1ddfc9924e71c8236c8397db879544e01eaf2a87470ab725087a87720f70f75e65ae844d394a75537cd7658209a5a964d57338967aa0674dda1f128cecbbc007bcda1d986a393e9d90cc8c07829e906b377c0ea446f4d6da0a81d5d3daa4ef37d6d7ad3e0995145f2a7dce572dfe7349a08f64dd3ba23bd26834157f359bff83da5ffd028cb375c079f66add36ff0),
  (607,[2,199],0xa7a09f2c4418f6907364f44fc0fd0f65c05383fe9764a8921111da17857c6c4a10ca81b360bdaac1bedd884eff0beb2affe6dabd6bee819cc759c3bd242fd5b34fca13ec10cf03ea57fffc8e5118ba164f5c66028b7ac9669ab57d02c00e9acfff6dd599de6d981d702b49cf7aa04b08dec6978163445097fc332b00fb310a7ce9fd50810dcae50743094086cc29fee5646894a32b055b575f92f0c22419b9996281e633b429a00cf4072da5e9a7c168233ea87fd8aca6a6b7236b144a1043e71e8e629277505e7e762c0c95d6ca93231a2b04fc8f06a6254fba8669a70b89357c74fcf105d7ac8668917ac8afe1351b7c36e3a711cc215d52486faad9ffb55e9837e52162e290360cd08169604eb41dd3a806ed929d3f13eba2afe49870d3e63e90561cb393d4c6de98a3f074ca2b18c9055ffe6cb8aea8fa1b6877f0a4e3610ff73bae26f71deaa282693d85904896350d9cadc448334a306c7cb2a391718320a52a2df754bb32d6c1e8d0785ff2ad7f29a92b5f5834f8b50e26dda0f5256352d276393e3fc9748718c33767aa501cc098f1ed625c384db767861c8318972104ce179a55d42049ae9e6b1fc87909013333959df2be25c9f07a9d8973bdd12954e6a0b9056348f44eedfd36),
  (9677,[3,7,19],0x2f9d896a1821965425645ae7d2ae6b69fd783ee7066523949d278a668ca327283d3fd0d6299eac8b593d1d2a1d0c6be6b22a447898821a08e8fa1d4151f25c268e130188455881bdf9f95ecb407396791dbed498086b2cd28850a84f8b0952117f4c7503681050217b003654c2e8fa9708ae8679d233cafbe2285db05c2b0319975b01c3188177e5ed806a18ce909613b4d9f2157f8a9269ec5dd2e736f91d4dae44ea736b9af6c3cf4558356925c36875ba8e770be3a40c1318eb77c3c00adde1d45a5bfd00fcdea7007211109954946e076abc4573457cb8670d77638585d3b217a2787f5a990405cf37857aa22f1b0ad8f1791107a9ed23f4790949d4acaae80aaef99ed835418b6e254d1e9e563fcf6e674f949dd616c6e727b7cfb3f01ef9d6fc372d5ce0133b1fd3a86689d67de563bfbd602621fb82735132aa548c9019bda3342c46cf70a4d8d5d97ac5fa472100da3f77479630dc8a1fc0ac4147d20f463df18071f435bdd858cd672ea1c8376014ccc6db1ba885f199c52dba5a13140e2944422e8164f8c7da75c95a0d49f1d6d4df2e0df99b9a5a2fcafd6c6a0305631c2d748e58827c423bd4ae58441b285ce5d83057e2e9171da92a9abc07181268999b71840bf8adf0998eb660f5787fd54b127540f0f85a95037aaceab9d6eb1f5dadbfb45652bd50fc4924c8b0d50a5a8041af3e2fc932db293c161bd2fd935d17b613c6ea0d1134ded2d506ff12d6741fd4953a58c4c608941c5bc4f467de0751b800b775ee91cefc5be02f418234395ea874f524c1a379cf1c6e611690edfa1ca220bdefd0691384542b2dd94ac2f9bddd22faa362b0cea42b946c8eb33ccc636b3aed40be9e44792567f51b1712882733ea03c0769598f9217847a6ea0196730e1e46c1b93595a04842a9aab3a0f719d93),
  (1097,[2,5],0x49a1fe3f3b494e23c8026905767a4da8b8b4d6ed46e5ad41f29d92c9ca136315a8d70c757c1c160bb5c074d622e5e1592f7013ce0c8bd70cafe221422f1654111128562c0fa4a811fafaf179a4f601feb0d3a967b9b989e874b7ee2915343ef3907f12b5af8d55d555dd5f2ec85bb0f2fed8414dce7f25fce93a62a58f4d494fb0b23164e33b7bd3c94f42d11afb344cb12006816789f2e4f2c44cdb3fa02beb49503c7cbf1394e23717ebd7b320c4c0f315f878e22e21c1454bb37bdfd3df69894cca50a9e868b0a2396313cce2c1461b1d5770f333a5ef92c8fed0aac8e28a6a5089846c086954f336a850b9b18b7bbe6513e5176addde572b4bb1e2675c719abfbdb52d1a03e4462246c52455192a1c811b5db707d9c1aacbaf20a802aa1972cd074775d3d338e289651d37e09fae3d188051ac784a89744d86de31959409ea7e83b6d26383763a5cd5bb9385e35f5fa028ef7f6d85dad78b930637e452fc923f80671983b51345808ace32e6801d39dae468bb6971c6e39f2b1c6692eec785adc3b9262ffdccfa3d2f9323161625b8ea8fa6038a3c530a2a993d4bc1bc8932c827e36e41fef11bb9580c73687041a9acb85ae26b62721e3f4e3445ed444f7351ddffa119cc35eef36dc2aa38e2005ebb7ad4df7c9186d5fe3469293c3c5be94348803b46b372d6aa9c5fff3065d0132b85c6cf93c48f93)
]

private theorem batch10_ok : checkBatch 388 batch10 = true := by decide +kernel

private theorem batch10_len : batch10.length = 13 := rfl

theorem h1_proved : OMA.R_oeis_a224418_R2.H1 := by
  intro n hn1 hn400
  by_cases h0 : n ≤ 100
  · exact checkBatch_sound 2 batch0 batch0_ok n (by omega) (by rw [batch0_len]; omega)
  by_cases h1 : n ≤ 160
  · exact checkBatch_sound 101 batch1 batch1_ok n (by omega) (by rw [batch1_len]; omega)
  by_cases h2 : n ≤ 205
  · exact checkBatch_sound 161 batch2 batch2_ok n (by omega) (by rw [batch2_len]; omega)
  by_cases h3 : n ≤ 245
  · exact checkBatch_sound 206 batch3 batch3_ok n (by omega) (by rw [batch3_len]; omega)
  by_cases h4 : n ≤ 280
  · exact checkBatch_sound 246 batch4 batch4_ok n (by omega) (by rw [batch4_len]; omega)
  by_cases h5 : n ≤ 310
  · exact checkBatch_sound 281 batch5 batch5_ok n (by omega) (by rw [batch5_len]; omega)
  by_cases h6 : n ≤ 335
  · exact checkBatch_sound 311 batch6 batch6_ok n (by omega) (by rw [batch6_len]; omega)
  by_cases h7 : n ≤ 355
  · exact checkBatch_sound 336 batch7 batch7_ok n (by omega) (by rw [batch7_len]; omega)
  by_cases h8 : n ≤ 372
  · exact checkBatch_sound 356 batch8 batch8_ok n (by omega) (by rw [batch8_len]; omega)
  by_cases h9 : n ≤ 387
  · exact checkBatch_sound 373 batch9 batch9_ok n (by omega) (by rw [batch9_len]; omega)
  exact checkBatch_sound 388 batch10 batch10_ok n (by omega) (by rw [batch10_len]; omega)

end OMA.Proof_oeis_a224418_R2_H1

theorem OMA.solution : OMA.R_oeis_a224418_R2.H1 :=
  OMA.Proof_oeis_a224418_R2_H1.h1_proved
