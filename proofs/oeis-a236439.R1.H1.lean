import OMAReductions.R_oeis_a236439_R1

/-!
# Step `oeis-a236439.R1.H1`: finite partition-prime witnesses for `3 < n ≤ 1000`

Proves `OMA.R_oeis_a236439_R1.H1`: for every `n` with `3 < n ≤ 1000`, there exist `k, m`
with `0 < k`, `k + 2 < n`, `2 * m = 2 * k + Nat.totient (n - k)`, and `(q m ^ 2 + r m ^ 2).Prime`.

## Method
1. Finite bijections (`Nat.Partition.partitionWithPartEquiv`) establish the exact recurrences
   for restricted ordinary partitions `P k n` and restricted distinct partitions `Q k n`, yielding
   the polynomial identities `Ppoly 559 * E 559 ≡ 1 (mod X ^ 560)` and
   `E 559 * Qpoly 559 = (E 559).comp (X ^ 2)`.
2. Bounding `|(E 559).coeff j| ≤ (Qpoly 559).coeff j < 2 ^ 78` via `r = 23 / 24` and
   `1 + x ≤ exp x`, Kronecker evaluation at `B = 2 ^ 80` modulo `B ^ 560` certifies all 560
   coefficients of `E 559` against the 39-term pentagonal polynomial `E_cert`.
3. Sparse polynomial checks certify the 560-entry `pt` and `q` tables (`pTree`, `qTree`).
4. A small-prime primorial oracle (`≤ 1018080`) plus a 53-node recursive Lucas–Pratt DAG
   certifies `(q m ^ 2 + r m ^ 2).Prime` for all 22 needed indices `m ≤ 559`.
5. Strictly increasing prime-power factorizations certify `Nat.totient (n - k)` and all 997
   rows `n = 4..1000`.

## Attribution
- Proof formalization, Kronecker Euler-product certification, partition bijections,
  Pratt DAG verification, and totient certification: `@bdolan02`
- Problem statement (`statements/oeis-a236439.lean`): `@JeremyDevs`
- Range-split reduction and numerical search (`reductions/oeis-a236439.R1.lean`): `@goldjoshua81-dev`
- Conjecture source: Zhi-Wei Sun (2014), OEIS A236439 (`https://oeis.org/A236439`)
-/

namespace OMA.Proof_oeis_a236439_R1_H1

open OMA.S_oeis_a236439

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

private lemma P_of_le (k n : ℕ) (h : n ≤ k) : P k n = pt n := by
  unfold P pt Nat.Partition.restricted
  have : (Finset.univ.filter fun x : Nat.Partition n => ∀ i ∈ x.parts, i ≤ k) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i hi
    exact le_trans (Multiset.le_sum_of_mem hi |>.trans_eq x.parts_sum) h
  rw [this, Finset.card_univ]

private lemma Q_of_le (k n : ℕ) (h : n ≤ k) : Q k n = q n := by
  unfold Q q Nat.Partition.restricted
  have : (Finset.univ.filter fun x : Nat.Partition n => ∀ i ∈ x.parts, i ≤ k) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i hi
    exact le_trans (Multiset.le_sum_of_mem hi |>.trans_eq x.parts_sum) h
  rw [this, Finset.univ_inter]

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

private lemma E_mul_Qpoly (M : ℕ) :
    E M * Qpoly M = (E M).comp ((Polynomial.X : Polynomial ℤ) ^ 2) := by
  unfold E Qpoly
  rw [← Finset.prod_mul_distrib, Polynomial.prod_comp]
  refine Finset.prod_congr rfl ?_
  intro m _
  simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [← pow_mul, mul_comm 2 (m + 1), pow_mul]
  ring

private lemma coeff_comp_X_sq (F : Polynomial ℤ) (n : ℕ) :
    (F.comp ((Polynomial.X : Polynomial ℤ) ^ 2)).coeff n =
      if n % 2 = 0 then F.coeff (n / 2) else 0 := by
  induction F using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
    by_cases h : n % 2 = 0 <;> simp [h]
  | monomial k a =>
    rw [Polynomial.monomial_comp, Polynomial.X_pow_eq_monomial, Polynomial.monomial_pow,
        one_pow, Polynomial.C_mul_monomial, mul_one, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n % 2 = 0
    · rw [if_pos h]
      by_cases hk : k = n / 2
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega)]
    · rw [if_neg h, if_neg (by omega)]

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
    have hrpow : (0 : ℝ) ≤ (23 / 24 : ℝ) ^ 559 := by positivity
    have hrew : (23 / 24 : ℝ) * (((23 / 24 : ℝ) ^ 559 - 1) / (23 / 24 - 1)) =
        23 * (1 - (23 / 24 : ℝ) ^ 559) := by ring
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
  have h24 : (r * 24) ^ 559 = (23 : ℝ) ^ 559 := by norm_num [r]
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
private def qTree : VTree := VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512]) (VTree.leaf [585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792, 10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130])) (VTree.node (VTree.leaf [29927, 32992, 36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698, 111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874, 317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784]) (VTree.leaf [671418, 728260, 789640, 855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290, 2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688, 5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856]))) (VTree.node (VTree.node (VTree.leaf [9617150, 10327156, 11086968, 11899934, 12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421, 29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704, 65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550]) (VTree.leaf [102614114, 109420549, 116658616, 124354422, 132535702, 141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048, 299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184, 619503296, 657667584, 698087424, 740890786, 786212446, 834194700])) (VTree.node (VTree.leaf [884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056, 1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986, 2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706, 4919887992, 5200062976, 5495597248, 5807301632, 6136027874]) (VTree.leaf [6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602, 9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744, 18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904, 33888946600, 35692320960, 37588326642, 39581557440])))) (VTree.node (VTree.node (VTree.node (VTree.leaf [41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987, 62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298, 114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212, 207839472390, 218259394656, 229184682870]) (VTree.leaf [240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722, 372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216, 659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918, 1156679479970, 1211664556454])) (VTree.node (VTree.leaf [1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216, 2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248, 3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092, 5925456572864]) (VTree.leaf [6193924614094, 6474200116480, 6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947, 8811829129614, 9206579974150, 9618503143424, 10048324132444, 10496798204736, 10964711585280, 11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438, 14857542052794, 15513418629884, 16197423654282, 16910729229128, 17654554915430, 18430169607104, 19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148, 24867441720078, 25949643542056, 27077619952640]))) (VTree.node (VTree.node (VTree.leaf [28253252977152, 29478499862528, 30755396009352, 32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146, 41328689179000, 43102487785006, 44950311372460, 46875164062334, 48880168540672, 50968570620480, 53143743957460, 55409194944512, 57768567802880, 60225649845546, 62784376939520, 65448839185792, 68223286792200, 71112136167457, 74119976256080, 77251575089318, 80511886581728, 83906057594564, 87439435240798, 91117574462854, 94946245905984, 98931444061528, 103079395713070, 107396568710144, 111889681043072, 116565710254336]) (VTree.leaf [121431903212544, 126495786222432, 131765175508648, 137248188100782, 142953253093376, 148889123320640, 155064887475476, 161489982646592, 168174207315550, 175127734845952, 182361127438194, 189885350594524, 197711788129024, 205852257695744, 214319026883034, 223124829910884, 232282884904960, 241806911798586, 251711150901902, 262010382112696, 272719944823232, 283855758565430, 295434344369603, 307472846894368, 319989057373738, 333001437357056, 346529143303468, 360592052080640, 375210787343946, 390406746862530, 406202130845496, 422619971245764, 439684162112802, 457419491051264, 475851671764998])) (VTree.node (VTree.leaf [495007377762304, 514914277284172, 535601069436938, 557097521610170, 579434508247040, 602644050950309, 626759360010788, 651814877431176, 677846321430326, 704890732521792, 732986521245024, 762173517537344, 792493021847638, 823987858076150, 856702428332358, 890682769618944, 925976612533600, 962633441984512, 1000704560035328, 1040243150979584, 1081304348644370, 1123945306048160, 1168225267521350, 1214205643293832, 1261950086684682, 1311524574011392, 1362997487228740, 1416439699443142, 1471924663429482, 1529528503167446, 1589330108554312, 1651411233432320, 1715856596955136, 1782753988462274, 1852194376012286]) (VTree.leaf [1924272018606886, 1999084582288680, 2076733260276736, 2157322897180672, 2240962117491470, 2327763458527114, 2417843507884236, 2511323045610351, 2608327191289920, 2708985556107624, 2813432400120490, 2921806794949600, 3034252791967794, 3150919596233664, 3271961746402048, 3397539300701248, 3527818029248524, 3662969612954798, 3803171849124234, 3948608864043776, 4099471332835560, 4255956706695932, 4418269447841280, 4586621272457656, 4761231401798354, 4942326821776384, 5130142551375961, 5324921920049402, 5526916854475456, 5736388175033294, 5953605902182496, 6178849573157632, 6412408569364172, 6654582454692416, 6905681325194186]))))
private def e559Tree : VTree := VTree.node (VTree.node (VTree.node (VTree.node (VTree.leaf [1, (-1 : Int), (-1 : Int), 0, 0, 1, 0, 1, 0, 0, 0, 0, (-1 : Int), 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]) (VTree.leaf [(-1 : Int), 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (VTree.node (VTree.leaf [(-1 : Int), 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]) (VTree.leaf [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))) (VTree.node (VTree.node (VTree.leaf [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (VTree.leaf [0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (VTree.node (VTree.leaf [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (VTree.leaf [0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])))) (VTree.node (VTree.node (VTree.node (VTree.leaf [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (VTree.leaf [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0])) (VTree.node (VTree.leaf [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]) (VTree.leaf [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))) (VTree.node (VTree.node (VTree.leaf [0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (VTree.leaf [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (VTree.node (VTree.leaf [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (VTree.leaf [0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 0]))))

private theorem checkE559Tree_ok :
    allRangeFuel (fun j => intEq (vGet e559Tree j) (coeffNzE j nzE)) 11 0 560 = true := rfl

private theorem checkEP_ok :
    allRangeFuel (fun n => intEq (dotSparse pTree n nzE) (if Nat.beq n 0 then 1 else 0)) 11 0 560 = true := rfl

private theorem checkEQ_ok :
    allRangeFuel (fun n => intEq (dotSparse qTree n nzE)
      (if Nat.beq (Nat.mod n 2) 0 then vGet e559Tree (Nat.div n 2) else 0)) 11 0 560 = true := rfl

private lemma e559Tree_eq (j : Nat) (hj : j < 560) : vGet e559Tree j = (E 559).coeff j := by
  have h := intEq_true (allRangeFuel_sound _ 11 0 560 checkE559Tree_ok j (Nat.zero_le _) hj)
  rw [h, coeffNzE_eq]
  exact (E_559_coeff_eq_E_cert j hj).symm

private lemma E_559_coeff_zero : (E 559).coeff 0 = 1 := by
  rw [E_559_coeff_eq_E_cert 0 (by decide)]
  unfold E_cert
  rw [← coeffNzE_eq]
  rfl

private lemma pTree_eq_pt (n : Nat) (hn : n < 560) : vGet pTree n = (pt n : ℤ) := by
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

private lemma qTree_eq_q (n : Nat) (hn : n < 560) : vGet qTree n = (q n : ℤ) := by
  have hQ : ∀ k < 560, vGet qTree k = (Q 559 k : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hdot := intEq_true (allRangeFuel_sound _ 11 0 560 checkEQ_ok k (Nat.zero_le _) hk)
      rw [dotSparse_eq_sum] at hdot
      have h1 : (∑ j ∈ Finset.range (k + 1), (E 559).coeff j * vGet qTree (k - j)) =
          if k % 2 = 0 then (E 559).coeff (k / 2) else 0 := by
        have hsum_eq : (∑ j ∈ Finset.range (k + 1), (E 559).coeff j * vGet qTree (k - j)) =
            ∑ j ∈ Finset.range (k + 1), E_cert.coeff j * vGet qTree (k - j) :=
          Finset.sum_congr rfl fun j hj => by
            rw [E_559_coeff_eq_E_cert j (by have := Finset.mem_range.mp hj; omega)]
        rw [hsum_eq]
        change (∑ j ∈ Finset.range (k + 1), (polyOfList nzE).coeff j * vGet qTree (k - j)) = _
        rw [hdot]
        by_cases hev : k % 2 = 0
        · rw [if_pos ((nat_beq_true _ 0).mpr (by simpa [nat_mod_eq] using hev)), if_pos hev,
              nat_div_eq, e559Tree_eq (k / 2) (by omega)]
        · rw [if_neg (fun h => hev (by simpa [nat_mod_eq] using (nat_beq_true _ 0).mp h)), if_neg hev]
      have h2 : (∑ j ∈ Finset.range (k + 1), (E 559).coeff j * (Q 559 (k - j) : ℤ)) =
          if k % 2 = 0 then (E 559).coeff (k / 2) else 0 := by
        have hmul := congrArg (fun F => F.coeff k) (E_mul_Qpoly 559)
        rw [coeff_comp_X_sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (E 559).coeff a * (Qpoly 559).coeff b)] at hmul
        rw [← hmul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Qpoly_coeff 559 (k - j)]
      have hmem0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
      rw [← Finset.add_sum_erase _ _ hmem0] at h1 h2
      have hrest :
          (∑ j ∈ (Finset.range (k + 1)).erase 0, (E 559).coeff j * vGet qTree (k - j)) =
            ∑ j ∈ (Finset.range (k + 1)).erase 0, (E 559).coeff j * (Q 559 (k - j) : ℤ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hjlt : j < k + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        rw [ih (k - j) (by omega) (by omega)]
      rw [hrest, E_559_coeff_zero, Nat.sub_zero, one_mul] at h1
      rw [E_559_coeff_zero, Nat.sub_zero, one_mul] at h2
      linarith
  rw [hQ n hn, Q_of_le 559 n (by omega)]

/-! ### Part 4: Certified primality (`isPrimeLe1M` + 53-node recursive Lucas–Pratt DAG) -/

private def P31 : Nat := 200560490130
private def MASK31 : Nat := 2693408940
private def P997 : Nat := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

private def isPrimeSmall997 (m : Nat) : Bool :=
  if Nat.ble 32 m then Nat.beq (Nat.gcd m P31) 1
  else Nat.beq (Nat.mod (Nat.div MASK31 (Nat.pow 2 m)) 2) 1

private def isPrimeLe1M (m : Nat) : Bool :=
  if Nat.ble 998 m then Nat.beq (Nat.gcd m P997) 1
  else isPrimeSmall997 m

private lemma prime_le31_mask (q : Nat) (hq : q.Prime) (hle : q ≤ 31) :
    Nat.beq (Nat.mod (Nat.div MASK31 (Nat.pow 2 q)) 2) 1 = true := by
  interval_cases q
  all_goals first
    | rfl
    | (exfalso; norm_num at hq)

private lemma mask31_sound (m : Nat) (hle : m ≤ 31)
    (h : Nat.beq (Nat.mod (Nat.div MASK31 (Nat.pow 2 m)) 2) 1 = true) : m.Prime := by
  interval_cases m
  all_goals first
    | (norm_num; done)
    | exact absurd h Bool.false_ne_true

private lemma P31_prime_iff (m : Nat) (hlo : 32 ≤ m) (hhi : m ≤ 997) :
    Nat.gcd m P31 = 1 ↔ m.Prime := by
  constructor
  · intro hgcd
    by_contra hnp
    have hqp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hqd : m.minFac ∣ m := Nat.minFac_dvd m
    have hqsq : m.minFac * m.minFac ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hqle : m.minFac ≤ 31 := by nlinarith
    have hq_dvd : m.minFac ∣ P31 := by
      interval_cases m.minFac
      all_goals first
        | (norm_num [P31]; done)
        | (exfalso; norm_num at hqp)
    have h1 : m.minFac ∣ Nat.gcd m P31 := Nat.dvd_gcd hqd hq_dvd
    rw [hgcd] at h1
    exact hqp.not_dvd_one h1
  · intro hp
    by_contra hne
    have hdvd_m : Nat.gcd m P31 ∣ m := Nat.gcd_dvd_left m P31
    have hdvd_P : Nat.gcd m P31 ∣ P31 := Nat.gcd_dvd_right m P31
    rcases hp.eq_one_or_self_of_dvd _ hdvd_m with h1 | hself
    · exact hne h1
    · rw [hself] at hdvd_P
      have hfac : P31 = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * (23 * (29 * 31))))))))) := by
        norm_num [P31]
      rw [hfac] at hdvd_P
      have hle31 : m ≤ 31 := by
        rcases hp.dvd_mul.mp hdvd_P with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        · exact Nat.le_of_dvd (by decide) h
      omega

private lemma isPrimeSmall997_iff (m : Nat) (hhi : m ≤ 997) :
    isPrimeSmall997 m = true ↔ m.Prime := by
  unfold isPrimeSmall997
  by_cases h32 : 32 ≤ m
  · rw [if_pos ((nat_ble_true 32 m).mpr h32), nat_beq_true]
    exact P31_prime_iff m h32 hhi
  · rw [if_neg (fun h => h32 ((nat_ble_true 32 m).mp h))]
    exact ⟨mask31_sound m (by omega), fun hp => prime_le31_mask m hp (by omega)⟩

private def checkDivP997 (q : Nat) : Bool :=
  if isPrimeSmall997 q then Nat.beq (Nat.mod P997 q) 0 else true

private theorem checkDivP997_ok : allRangeFuel checkDivP997 11 2 998 = true := rfl

private lemma prime_le997_dvd_P997 (q : Nat) (hq : q.Prime) (hle : q ≤ 997) : q ∣ P997 := by
  have h2 := hq.two_le
  have hc := allRangeFuel_sound checkDivP997 11 2 998 checkDivP997_ok q h2 (by omega)
  unfold checkDivP997 at hc
  rw [if_pos ((isPrimeSmall997_iff q hle).mpr hq)] at hc
  exact Nat.dvd_of_mod_eq_zero (by simpa [nat_mod_eq] using (nat_beq_true _ 0).mp hc)

private lemma isPrimeLe1M_sound (m : Nat) (hhi : m ≤ 1018080) (h : isPrimeLe1M m = true) :
    m.Prime := by
  unfold isPrimeLe1M at h
  by_cases h998 : 998 ≤ m
  · rw [if_pos ((nat_ble_true 998 m).mpr h998)] at h
    have hgcd : Nat.gcd m P997 = 1 := (nat_beq_true _ 1).mp h
    by_contra hnp
    have hqp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hqd : m.minFac ∣ m := Nat.minFac_dvd m
    have hqsq : m.minFac * m.minFac ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hqle1008 : m.minFac ≤ 1008 := by nlinarith
    have hqle997 : m.minFac ≤ 997 := by
      by_contra hgt
      have hge998 : 998 ≤ m.minFac := by omega
      interval_cases m.minFac
      all_goals (exfalso; norm_num at hqp)
    have hqP : m.minFac ∣ P997 := prime_le997_dvd_P997 m.minFac hqp hqle997
    have h1 : m.minFac ∣ Nat.gcd m P997 := Nat.dvd_gcd hqd hqP
    rw [hgcd] at h1
    exact hqp.not_dvd_one h1
  · rw [if_neg (fun hm => h998 ((nat_ble_true 998 m).mp hm))] at h
    exact (isPrimeSmall997_iff m (by omega)).mp h

private def MAX_PRATT : Nat := 0xffffffffffffffffffffffffffffffffffffffff

private lemma MAX_PRATT_lt : MAX_PRATT < 16 ^ 40 := by
  have h : Nat.ble (Nat.add MAX_PRATT 1) (Nat.pow 16 40) = true := rfl
  have h' := (nat_ble_true _ _).mp h
  simp only [nat_add_eq, nat_pow_eq] at h'
  omega

private def powMod16 (a e m : Nat) : Nat :=
  powMod16Aux 40 (Nat.mod a m) e m (Nat.mod 1 m)

private lemma powMod16_cast (a e m : Nat) (he : e < 16 ^ 40) :
    ((powMod16 a e m : Nat) : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod16
  rw [powMod16Aux_cast 40 (Nat.mod a m) e m (Nat.mod 1 m) he]
  simp [nat_mod_eq]

private lemma powMod16_lt (a e m : Nat) (hm : 0 < m) : powMod16 a e m < m :=
  powMod16Aux_lt 40 (Nat.mod a m) e m (Nat.mod 1 m) hm (by rw [nat_mod_eq]; exact Nat.mod_lt 1 hm)

private def stripFactor : Nat → Nat → Nat → Nat
  | 0, rem, _ => rem
  | Nat.succ fuel, rem, q =>
    if Nat.beq (Nat.mod rem q) 0 then stripFactor fuel (Nat.div rem q) q else rem

private lemma stripFactor_prime_dvd (fuel rem q r : Nat)
    (hq : q.Prime) (hr : r.Prime) (hdiv : r ∣ rem) :
    r ∣ stripFactor fuel rem q ∨ r = q := by
  induction fuel generalizing rem with
  | zero => exact Or.inl hdiv
  | succ fuel ih =>
    unfold stripFactor
    split
    · rename_i hmod0
      have hq_dvd : q ∣ rem := Nat.dvd_of_mod_eq_zero (by simpa [nat_mod_eq] using (nat_beq_true _ 0).mp hmod0)
      have hmul : q * (rem / q) = rem := Nat.mul_div_cancel' hq_dvd
      rw [← hmul] at hdiv
      rcases hr.dvd_mul.mp hdiv with hrq | hrrem
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrq)
      · exact ih (Nat.div rem q) (by simpa [nat_div_eq] using hrrem)
    · exact Or.inl hdiv

private def checkPrattFactors (known : List Nat) (p a pm1 : Nat) : List Nat → Nat → Bool
  | [], rem => Nat.beq rem 1
  | q :: qs, rem =>
    let qOk := if Nat.ble q 1018080 then isPrimeLe1M q else memNat q known
    if qOk then
      if Nat.beq (powMod16 a (Nat.div pm1 q) p) 1 then false
      else checkPrattFactors known p a pm1 qs (stripFactor 10 rem q)
    else false

private lemma checkPrattFactors_sound (known : List Nat) (hknown : ∀ q ∈ known, q.Prime)
    (p a pm1 : Nat) (qs : List Nat) (rem : Nat)
    (hp2 : 2 ≤ p) (hpm1_lt : pm1 < 16 ^ 40) (h : checkPrattFactors known p a pm1 qs rem = true) :
    ∀ r : Nat, r.Prime → r ∣ rem → (a : ZMod p) ^ (pm1 / r) ≠ 1 := by
  induction qs generalizing rem with
  | nil =>
    unfold checkPrattFactors at h
    have hrem1 : rem = 1 := (nat_beq_true rem 1).mp h
    subst hrem1
    intro r hr hr1
    exact absurd hr1 hr.not_dvd_one
  | cons q tl ih =>
    unfold checkPrattFactors at h
    dsimp only at h
    obtain ⟨hqok, hrest⟩ := bool_if_eq_true h
    have hq_prime : q.Prime := by
      by_cases hle : q ≤ 1018080
      · rw [if_pos ((nat_ble_true q 1018080).mpr hle)] at hqok
        exact isPrimeLe1M_sound q hle hqok
      · rw [if_neg (fun hb => hle ((nat_ble_true q 1018080).mp hb))] at hqok
        exact hknown q (memNat_sound q known hqok)
    split at hrest
    · exact absurd hrest Bool.false_ne_true
    · rename_i hne1
      intro r hr hr_dvd
      rcases stripFactor_prime_dvd 10 rem q r hq_prime hr hr_dvd with hrem' | rfl
      · exact ih (stripFactor 10 rem q) hrest r hr hrem'
      · intro hpow1
        have hlt : pm1 / r < 16 ^ 40 := lt_of_le_of_lt (Nat.div_le_self pm1 r) hpm1_lt
        have hcast := powMod16_cast a (pm1 / r) p hlt
        rw [hpow1] at hcast
        have hval : ((powMod16 a (pm1 / r) p : Nat) : ZMod p).val = (1 : ZMod p).val :=
          congrArg ZMod.val hcast
        have : NeZero p := ⟨by omega⟩
        have : Fact (1 < p) := ⟨by omega⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (powMod16_lt a (pm1 / r) p (by omega)),
            ZMod.val_one] at hval
        exact hne1 ((nat_beq_true _ 1).mpr (by simpa [nat_div_eq] using hval))

private def checkPrattNode (known : List Nat) (p a : Nat) (qs : List Nat) : Bool :=
  if Nat.ble 3 p then
    if Nat.ble p MAX_PRATT then
      let pm1 := Nat.sub p 1
      if Nat.beq (powMod16 a pm1 p) 1 then
        checkPrattFactors known p a pm1 qs pm1
      else false
    else false
  else false

private lemma checkPrattNode_sound (known : List Nat) (hknown : ∀ q ∈ known, q.Prime)
    (p a : Nat) (qs : List Nat) (h : checkPrattNode known p a qs = true) : p.Prime := by
  unfold checkPrattNode at h
  obtain ⟨hp3, h⟩ := bool_if_eq_true h
  obtain ⟨hphi, h⟩ := bool_if_eq_true h
  dsimp only at h
  obtain ⟨hferm, hfac⟩ := bool_if_eq_true h
  have hp3' : 3 ≤ p := (nat_ble_true 3 p).mp hp3
  have hphi' : p ≤ MAX_PRATT := (nat_ble_true p MAX_PRATT).mp hphi
  have hpm1_lt : p - 1 < 16 ^ 40 := lt_of_le_of_lt (Nat.sub_le p 1) (lt_of_le_of_lt hphi' MAX_PRATT_lt)
  have hferm1 : powMod16 a (p - 1) p = 1 := by
    simpa [nat_sub_eq] using (nat_beq_true _ 1).mp hferm
  have ha_pow : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← powMod16_cast a (p - 1) p hpm1_lt, hferm1, Nat.cast_one]
  have hfacs := checkPrattFactors_sound known hknown p a (p - 1) qs (p - 1) (by omega) hpm1_lt
    (by simpa [nat_sub_eq] using hfac)
  exact lucas_primality p (a : ZMod p) ha_pow (fun q hq hqd => hfacs q hq hqd)

private def checkPrattChunk (known : List Nat) : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | (p, a, qs) :: rest =>
    if checkPrattNode known p a qs then checkPrattChunk (p :: known) rest else false

private lemma checkPrattChunk_sound (known : List Nat) (chunk : List (Nat × Nat × List Nat))
    (hknown : ∀ q ∈ known, q.Prime) (h : checkPrattChunk known chunk = true) :
    ∀ q ∈ (chunk.map Prod.fst).reverse ++ known, q.Prime := by
  induction chunk generalizing known with
  | nil => simpa using hknown
  | cons entry rest ih =>
    obtain ⟨p, a, qs⟩ := entry
    unfold checkPrattChunk at h
    obtain ⟨hp, hrest⟩ := bool_if_eq_true h
    have hp_prime : p.Prime := checkPrattNode_sound known hknown p a qs hp
    have hknown' : ∀ q ∈ p :: known, q.Prime := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hp_prime
      · exact hknown q hq'
    have hih := ih (p :: known) hknown' hrest
    simpa [List.map_cons, List.reverse_cons, List.append_assoc] using hih

private def prattChunk0 : List (Nat × Nat × List Nat) :=
  [(1037479, 3, [2, 3, 13, 47, 283]), (1121839, 3, [2, 3, 181, 1033]), (1335617, 3, [2, 41, 509]), (1658291, 2, [2, 5, 165829]), (1999007, 5, [2, 191, 5233])]

private def prattKnown0 : List Nat := []

private theorem prattCheck0 : checkPrattChunk prattKnown0 prattChunk0 = true := rfl

private def prattChunk1 : List (Nat × Nat × List Nat) :=
  [(4913009, 3, [2, 37, 43, 193]), (7575077, 2, [2, 647, 2927]), (9177239, 7, [2, 7, 655517]), (12289021, 7, [2, 3, 5, 31, 6607]), (12637013, 2, [2, 43, 73471])]

private def prattKnown1 : List Nat := (prattChunk0.map Prod.fst).reverse ++ prattKnown0

private theorem prattCheck1 : checkPrattChunk prattKnown1 prattChunk1 = true := rfl

private def prattChunk2 : List (Nat × Nat × List Nat) :=
  [(14132303, 5, [2, 2129, 3319]), (45450463, 3, [2, 3, 7575077]), (46700393, 3, [2, 71, 82219]), (97043209, 22, [2, 3, 17, 237851]), (174280033, 5, [2, 3, 43, 4691])]

private def prattKnown2 : List Nat := (prattChunk1.map Prod.fst).reverse ++ prattKnown1

private theorem prattCheck2 : checkPrattChunk prattKnown2 prattChunk2 = true := rfl

private def prattChunk3 : List (Nat × Nat × List Nat) :=
  [(188793289, 7, [2, 3, 587, 1489]), (662825333, 2, [2, 13, 2837, 4493]), (938850139, 3, [2, 3, 1453, 35897]), (4180652347, 3, [2, 3, 13, 19, 577, 4889]), (5287015337, 3, [2, 23, 47, 331, 1847])]

private def prattKnown3 : List Nat := (prattChunk2.map Prod.fst).reverse ++ prattKnown2

private theorem prattCheck3 : checkPrattChunk prattKnown3 prattChunk3 = true := rfl

private def prattChunk4 : List (Nat × Nat × List Nat) :=
  [(5384840737, 5, [2, 3, 11, 499, 929]), (76753872773, 2, [2, 29, 331, 1999007]), (78248384497, 5, [2, 3, 43, 12637013]), (144765006493, 2, [2, 3, 19, 1373, 462443]), (154949898689, 3, [2, 13, 43, 193, 22441])]

private def prattKnown4 : List Nat := (prattChunk3.map Prod.fst).reverse ++ prattKnown3

private theorem prattCheck4 : checkPrattChunk prattKnown4 prattChunk4 = true := rfl

private def prattChunk5 : List (Nat × Nat × List Nat) :=
  [(516684596327, 5, [2, 577, 1451, 308569]), (762163759361, 3, [2, 5, 199, 317, 9439]), (1712462653537, 5, [2, 3, 19, 938850139]), (2500806045151, 3, [2, 3, 5, 7, 17, 46700393]), (7062477101221, 6, [2, 3, 5, 8329, 14132303])]

private def prattKnown5 : List Nat := (prattChunk4.map Prod.fst).reverse ++ prattKnown4

private theorem prattCheck5 : checkPrattChunk prattKnown5 prattChunk5 = true := rfl

private def prattChunk6 : List (Nat × Nat × List Nat) :=
  [(11156392705609, 11, [2, 3, 154949898689]), (44132088856309, 2, [2, 3, 47, 78248384497]), (132545193497491, 11, [2, 3, 5, 101, 251, 174280033]), (416715155841377, 3, [2, 7, 1121839, 1658291]), (1005468224452343, 5, [2, 7, 139, 516684596327])]

private def prattKnown6 : List Nat := (prattChunk5.map Prod.fst).reverse ++ prattKnown5

private theorem prattCheck6 : checkPrattChunk prattKnown6 prattChunk6 = true := rfl

private def prattChunk7 : List (Nat × Nat × List Nat) :=
  [(1155376961091127, 3, [2, 3, 43, 121469, 12289021]), (6685454199408449, 3, [2, 61, 1712462653537]), (21522804995086561, 7, [2, 3, 5, 11, 257, 5287015337]), (1651914075147401413, 6, [2, 3, 19, 673273, 188793289]), (3683679819939238237, 2, [2, 3, 13, 29, 859, 103289, 9177239])]

private def prattKnown7 : List Nat := (prattChunk6.map Prod.fst).reverse ++ prattKnown6

private theorem prattCheck7 : checkPrattChunk prattKnown7 prattChunk7 = true := rfl

private def prattChunk8 : List (Nat × Nat × List Nat) :=
  [(90688746842918317111, 7, [2, 3, 5, 22807, 132545193497491]), (185014376416508958257, 3, [2, 7, 1651914075147401413]), (2619311234816553052861, 2, [2, 3, 5, 7, 3023, 1037479, 662825333]), (4417708591443721926217, 5, [2, 3, 313, 509, 1155376961091127]), (35826053907521483974561, 11, [2, 3, 5, 71, 1583, 21739, 114713, 266297])]

private def prattKnown8 : List Nat := (prattChunk7.map Prod.fst).reverse ++ prattKnown7

private theorem prattCheck8 : checkPrattChunk prattKnown8 prattChunk8 = true := rfl

private def prattChunk9 : List (Nat × Nat × List Nat) :=
  [(1148391305226501730673189, 2, [2, 7, 13, 97043209, 2500806045151]), (7919659376846651994782153, 3, [2, 7, 17, 79, 163, 733, 11156392705609]), (45637286414212851928793924513, 3, [2, 7, 77783, 2619311234816553052861]), (74311071977725719340840912265333, 2, [2, 7, 4180652347, 90688746842918317111]), (82380395678519487741083356650463, 3, [2, 3, 31, 762163759361, 21522804995086561])]

private def prattKnown9 : List Nat := (prattChunk8.map Prod.fst).reverse ++ prattKnown8

private theorem prattCheck9 : checkPrattChunk prattKnown9 prattChunk9 = true := rfl

private def prattChunk10 : List (Nat × Nat × List Nat) :=
  [(8131505940162348195350966548630789, 7, [2, 3, 6451, 766187, 45450463, 1005468224452343]), (4797834244316974966040694691322965121, 6, [2, 5, 7, 13, 82380395678519487741083356650463]), (3054987614502726757705805527622070029707091957, 2, [2, 956237, 4913009, 44132088856309, 3683679819939238237])]

private def prattKnown10 : List Nat := (prattChunk9.map Prod.fst).reverse ++ prattKnown9

private theorem prattCheck10 : checkPrattChunk prattKnown10 prattChunk10 = true := rfl

private def allBigPrimes : List Nat := (prattChunk10.map Prod.fst).reverse ++ prattKnown10

private lemma allBigPrimes_sound : ∀ q ∈ allBigPrimes, q.Prime := by
  have h0 : ∀ q ∈ prattKnown0, q.Prime := by intro q h; cases h
  have h1 : ∀ q ∈ prattKnown1, q.Prime := checkPrattChunk_sound prattKnown0 prattChunk0 h0 prattCheck0
  have h2 : ∀ q ∈ prattKnown2, q.Prime := checkPrattChunk_sound prattKnown1 prattChunk1 h1 prattCheck1
  have h3 : ∀ q ∈ prattKnown3, q.Prime := checkPrattChunk_sound prattKnown2 prattChunk2 h2 prattCheck2
  have h4 : ∀ q ∈ prattKnown4, q.Prime := checkPrattChunk_sound prattKnown3 prattChunk3 h3 prattCheck3
  have h5 : ∀ q ∈ prattKnown5, q.Prime := checkPrattChunk_sound prattKnown4 prattChunk4 h4 prattCheck4
  have h6 : ∀ q ∈ prattKnown6, q.Prime := checkPrattChunk_sound prattKnown5 prattChunk5 h5 prattCheck5
  have h7 : ∀ q ∈ prattKnown7, q.Prime := checkPrattChunk_sound prattKnown6 prattChunk6 h6 prattCheck6
  have h8 : ∀ q ∈ prattKnown8, q.Prime := checkPrattChunk_sound prattKnown7 prattChunk7 h7 prattCheck7
  have h9 : ∀ q ∈ prattKnown9, q.Prime := checkPrattChunk_sound prattKnown8 prattChunk8 h8 prattCheck8
  have h10 : ∀ q ∈ prattKnown10, q.Prime := checkPrattChunk_sound prattKnown9 prattChunk9 h9 prattCheck9
  exact checkPrattChunk_sound prattKnown10 prattChunk10 h10 prattCheck10

/-! ### Part 5: Certifying `(q m ^ 2 + r m ^ 2).Prime` for all 22 needed indices `m` -/

private def goodM22 : List Nat := [2, 3, 4, 13, 18, 23, 44, 52, 54, 67, 82, 93, 139, 155, 166, 185, 196, 249, 299, 333, 382, 559]

private def checkGoodM (m : Nat) : Bool :=
  if Nat.ble m 559 then
    let pm := (vGet pTree m).toNat
    let qm := (vGet qTree m).toNat
    if Nat.ble qm pm then
      let rm := Nat.sub pm qm
      let val := Nat.add (Nat.mul qm qm) (Nat.mul rm rm)
      if Nat.ble val 1018080 then isPrimeLe1M val else memNat val allBigPrimes
    else false
  else false

private theorem checkGoodM22_ok : goodM22.all checkGoodM = true := rfl

private lemma goodM22_sound (m : Nat) (hm : m ∈ goodM22) : (q m ^ 2 + r m ^ 2).Prime := by
  have hc : checkGoodM m = true := List.all_eq_true.mp checkGoodM22_ok m hm
  unfold checkGoodM at hc
  obtain ⟨hm559, hc⟩ := bool_if_eq_true hc
  dsimp only at hc
  obtain ⟨hqle, hc⟩ := bool_if_eq_true hc
  have hm559' : m ≤ 559 := (nat_ble_true m 559).mp hm559
  have hpm : (vGet pTree m).toNat = pt m := by
    rw [pTree_eq_pt m (by omega), Int.toNat_natCast]
  have hqm : (vGet qTree m).toNat = q m := by
    rw [qTree_eq_q m (by omega), Int.toNat_natCast]
  have hval :
      Nat.add (Nat.mul (vGet qTree m).toNat (vGet qTree m).toNat)
        (Nat.mul (Nat.sub (vGet pTree m).toNat (vGet qTree m).toNat)
                 (Nat.sub (vGet pTree m).toNat (vGet qTree m).toNat)) =
      q m ^ 2 + r m ^ 2 := by
    rw [nat_add_eq, nat_mul_eq, nat_mul_eq, nat_sub_eq, hpm, hqm]
    unfold r
    ring
  rw [hval] at hc
  by_cases hle : q m ^ 2 + r m ^ 2 ≤ 1018080
  · rw [if_pos ((nat_ble_true _ 1018080).mpr hle)] at hc
    exact isPrimeLe1M_sound _ hle hc
  · rw [if_neg (fun hb => hle ((nat_ble_true _ 1018080).mp hb))] at hc
    exact allBigPrimes_sound _ (memNat_sound _ allBigPrimes hc)

/-! ### Part 6: Prime-power totient certificate and 997 witness rows (`n = 4..1000`) -/

private def checkFacs (minP : Nat) : List (Nat × Nat) → (Nat × Nat)
  | [] => (1, 1)
  | (p, e) :: rest =>
    if Nat.ble minP p then
      if Nat.ble p 997 then
        if isPrimeSmall997 p then
          if Nat.ble 1 e then
            let (prodR, phiR) := checkFacs (Nat.add p 1) rest
            if Nat.beq prodR 0 then (0, 0)
            else
              let pe1 := Nat.pow p (Nat.sub e 1)
              let pe := Nat.mul pe1 p
              let phip := Nat.mul pe1 (Nat.sub p 1)
              (Nat.mul pe prodR, Nat.mul phip phiR)
          else (0, 0)
        else (0, 0)
      else (0, 0)
    else (0, 0)

private lemma checkFacs_sound (minP : Nat) (fs : List (Nat × Nat))
    (hne : (checkFacs minP fs).1 ≠ 0) :
    Nat.totient (checkFacs minP fs).1 = (checkFacs minP fs).2 ∧
    ∀ r : Nat, r.Prime → r ∣ (checkFacs minP fs).1 → minP ≤ r := by
  induction fs generalizing minP with
  | nil =>
    refine ⟨by simp [checkFacs], ?_⟩
    intro r hr hr1
    exact absurd hr1 hr.not_dvd_one
  | cons pe rest ih =>
    obtain ⟨p, e⟩ := pe
    unfold checkFacs at hne ⊢
    split at hne
    · rename_i hmin
      split at hne
      · rename_i h997
        split at hne
        · rename_i hpr
          split at hne
          · rename_i he1
            dsimp only at hne
            split at hne
            · exact absurd rfl hne
            · rename_i hrne0
              rw [if_pos hmin, if_pos h997, if_pos hpr, if_pos he1]
              dsimp only
              rw [if_neg hrne0]
              dsimp only
              have hmin' : minP ≤ p := (nat_ble_true minP p).mp hmin
              have h997' : p ≤ 997 := (nat_ble_true p 997).mp h997
              have hp_prime : p.Prime := (isPrimeSmall997_iff p h997').mp hpr
              have he1' : 1 ≤ e := (nat_ble_true 1 e).mp he1
              have hprodR_ne : (checkFacs (p + 1) rest).1 ≠ 0 := by
                intro h0
                exact hrne0 ((nat_beq_true _ 0).mpr (by simpa [nat_add_eq] using h0))
              obtain ⟨htotR, hminR⟩ := ih (p + 1) hprodR_ne
              have hpe_eq : Nat.mul (Nat.pow p (Nat.sub e 1)) p = p ^ e := by
                rw [nat_mul_eq, nat_pow_eq, nat_sub_eq, ← pow_succ]
                congr 1; omega
              have hphip_eq : Nat.mul (Nat.pow p (Nat.sub e 1)) (Nat.sub p 1) = Nat.totient (p ^ e) := by
                rw [nat_mul_eq, nat_pow_eq, nat_sub_eq, nat_sub_eq,
                    Nat.totient_prime_pow hp_prime (by omega : 0 < e)]
              have hcop : Nat.Coprime (p ^ e) (checkFacs (p + 1) rest).1 := by
                refine Nat.Coprime.pow_left e (hp_prime.coprime_iff_not_dvd.mpr ?_)
                intro hd
                have := hminR p hp_prime hd
                omega
              rw [hpe_eq, hphip_eq, nat_mul_eq, nat_mul_eq, nat_add_eq]
              refine ⟨by rw [Nat.totient_mul hcop, htotR], ?_⟩
              intro r hr hrdvd
              rcases hr.dvd_mul.mp hrdvd with hrp | hrr
              · have hrp' : r ∣ p := hr.dvd_of_dvd_pow hrp
                have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp_prime).mp hrp'
                omega
              · have := hminR r hr hrr
                omega
          · exact absurd rfl hne
        · exact absurd rfl hne
      · exact absurd rfl hne
    · exact absurd rfl hne

private def checkRow (n k m : Nat) (fs : List (Nat × Nat)) : Bool :=
  if Nat.ble 1 k then
    if Nat.ble (Nat.add k 3) n then
      let res := checkFacs 2 fs
      if Nat.beq res.1 (Nat.sub n k) then
        if Nat.beq (Nat.mul 2 m) (Nat.add (Nat.mul 2 k) res.2) then
          memNat m goodM22
        else false
      else false
    else false
  else false

private def checkRows (n : Nat) : List (Nat × Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (k, m, fs) :: rest =>
    if checkRow n k m fs then checkRows (Nat.add n 1) rest else false

private lemma checkRows_sound (n0 : Nat) (rs : List (Nat × Nat × List (Nat × Nat)))
    (h : checkRows n0 rs = true) :
    ∀ n, n0 ≤ n → n < n0 + rs.length →
      ∃ k m : ℕ, 0 < k ∧ k + 2 < n ∧
        2 * m = 2 * k + Nat.totient (n - k) ∧ (q m ^ 2 + r m ^ 2).Prime := by
  induction rs generalizing n0 with
  | nil => intro n h1 h2; simp at h2; omega
  | cons row rest ih =>
    obtain ⟨k, m, fs⟩ := row
    unfold checkRows at h
    obtain ⟨hrow, hrest⟩ := bool_if_eq_true h
    intro n h1 h2
    by_cases hnn : n = n0
    · subst hnn
      unfold checkRow at hrow
      obtain ⟨hk1, hrow⟩ := bool_if_eq_true hrow
      obtain ⟨hkn, hrow⟩ := bool_if_eq_true hrow
      dsimp only at hrow
      obtain ⟨hd, hrow⟩ := bool_if_eq_true hrow
      obtain ⟨hmul, hmem⟩ := bool_if_eq_true hrow
      have hk1' : 1 ≤ k := (nat_ble_true 1 k).mp hk1
      have hkn' : k + 3 ≤ n := by simpa [nat_add_eq] using (nat_ble_true _ n).mp hkn
      have hd' : (checkFacs 2 fs).1 = n - k := by
        simpa [nat_sub_eq] using (nat_beq_true _ _).mp hd
      have hd_ne : (checkFacs 2 fs).1 ≠ 0 := by omega
      have htot : Nat.totient (n - k) = (checkFacs 2 fs).2 := by
        rw [← hd']
        exact (checkFacs_sound 2 fs hd_ne).1
      have hmul' : 2 * m = 2 * k + (checkFacs 2 fs).2 := by
        simpa [nat_mul_eq, nat_add_eq] using (nat_beq_true _ _).mp hmul
      refine ⟨k, m, by omega, by omega, by rw [htot]; exact hmul',
        goodM22_sound m (memNat_sound m goodM22 hmem)⟩
    · exact ih (n0 + 1) (by simpa [nat_add_eq] using hrest) n (by omega) (by simp at h2; omega)

private def rowSlice0 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (1, 2, [(3, 1)]),
    (1, 2, [(2, 2)]),
    (1, 3, [(5, 1)]),
    (1, 2, [(2, 1), (3, 1)]),
    (2, 3, [(2, 1), (3, 1)]),
    (1, 3, [(2, 3)]),
    (1, 4, [(3, 2)]),
    (1, 3, [(2, 1), (5, 1)]),
    (2, 4, [(2, 1), (5, 1)]),
    (1, 3, [(2, 2), (3, 1)]),
    (2, 4, [(2, 2), (3, 1)]),
    (1, 4, [(2, 1), (7, 1)]),
    (11, 13, [(5, 1)]),
    (10, 13, [(7, 1)]),
    (12, 13, [(2, 1), (3, 1)]),
    (1, 4, [(2, 1), (3, 2)]),
    (7, 13, [(13, 1)]),
    (11, 13, [(2, 1), (5, 1)]),
    (5, 13, [(17, 1)]),
    (4, 13, [(19, 1)]),
    (9, 13, [(3, 1), (5, 1)]),
    (2, 13, [(23, 1)]),
    (16, 18, [(2, 1), (5, 1)]),
    (10, 18, [(17, 1)]),
    (3, 13, [(5, 2)]),
    (9, 13, [(2, 2), (5, 1)]),
    (8, 13, [(2, 1), (11, 1)]),
    (4, 13, [(3, 3)]),
    (15, 23, [(17, 1)]),
    (7, 13, [(2, 1), (13, 1)]),
    (3, 18, [(31, 1)]),
    (7, 13, [(2, 2), (7, 1)]),
    (1, 13, [(5, 1), (7, 1)]),
    (5, 13, [(2, 5)]),
    (12, 18, [(2, 1), (13, 1)]),
    (5, 13, [(2, 1), (17, 1)]),
    (1, 13, [(3, 1), (13, 1)]),
    (6, 18, [(5, 1), (7, 1)]),
    (4, 13, [(2, 1), (19, 1)]),
    (7, 13, [(2, 2), (3, 2)]),
    (10, 18, [(2, 1), (17, 1)]),
    (5, 13, [(2, 3), (5, 1)]),
    (1, 13, [(3, 2), (5, 1)]),
    (3, 13, [(2, 2), (11, 1)]),
    (2, 13, [(2, 1), (23, 1)]),
    (7, 13, [(2, 1), (3, 1), (7, 1)]),
    (10, 18, [(2, 3), (5, 1)]),
    (6, 18, [(3, 2), (5, 1)]),
    (8, 18, [(2, 2), (11, 1)]),
    (1, 13, [(2, 2), (13, 1)])
  ]

private theorem rowSlice0_ok : checkRows 4 rowSlice0 = true := rfl

private theorem rowSlice0_len : rowSlice0.length = 50 := rfl

private def rowSlice1 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (12, 18, [(2, 1), (3, 1), (7, 1)]),
    (15, 23, [(2, 3), (5, 1)]),
    (11, 23, [(3, 2), (5, 1)]),
    (1, 13, [(2, 3), (7, 1)]),
    (4, 13, [(2, 1), (3, 3)]),
    (17, 23, [(2, 1), (3, 1), (7, 1)]),
    (29, 44, [(31, 1)]),
    (39, 44, [(2, 1), (11, 1)]),
    (4, 18, [(2, 1), (29, 1)]),
    (9, 18, [(2, 1), (3, 3)]),
    (38, 44, [(2, 1), (13, 1)]),
    (5, 13, [(2, 2), (3, 1), (5, 1)]),
    (2, 18, [(2, 6)]),
    (9, 23, [(2, 1), (29, 1)]),
    (5, 23, [(3, 2), (7, 1)]),
    (3, 13, [(2, 1), (3, 1), (11, 1)]),
    (2, 18, [(2, 2), (17, 1)]),
    (1, 13, [(2, 1), (5, 1), (7, 1)]),
    (23, 44, [(7, 2)]),
    (1, 13, [(2, 3), (3, 2)]),
    (8, 18, [(2, 1), (3, 1), (11, 1)]),
    (7, 23, [(2, 2), (17, 1)]),
    (6, 18, [(2, 1), (5, 1), (7, 1)]),
    (32, 44, [(3, 2), (5, 1)]),
    (6, 18, [(2, 3), (3, 2)]),
    (1, 13, [(2, 1), (3, 1), (13, 1)]),
    (9, 44, [(71, 1)]),
    (5, 23, [(2, 2), (19, 1)]),
    (2, 18, [(2, 4), (5, 1)]),
    (11, 23, [(2, 3), (3, 2)]),
    (6, 18, [(2, 1), (3, 1), (13, 1)]),
    (1, 13, [(2, 2), (3, 1), (7, 1)]),
    (3, 44, [(83, 1)]),
    (7, 23, [(2, 4), (5, 1)]),
    (2, 23, [(2, 1), (43, 1)]),
    (11, 23, [(2, 1), (3, 1), (13, 1)]),
    (6, 18, [(2, 2), (3, 1), (7, 1)]),
    (1, 13, [(2, 1), (3, 2), (5, 1)]),
    (28, 44, [(2, 6)]),
    (1, 23, [(2, 2), (23, 1)]),
    (11, 52, [(83, 1)]),
    (11, 23, [(2, 2), (3, 1), (7, 1)]),
    (6, 18, [(2, 1), (3, 2), (5, 1)]),
    (12, 44, [(5, 1), (17, 1)]),
    (2, 18, [(2, 5), (3, 1)]),
    (8, 44, [(7, 1), (13, 1)]),
    (2, 23, [(2, 1), (7, 2)]),
    (11, 23, [(2, 1), (3, 2), (5, 1)]),
    (26, 44, [(2, 2), (19, 1)]),
    (3, 23, [(2, 2), (5, 2)])
  ]

private theorem rowSlice1_ok : checkRows 54 rowSlice1 = true := rfl

private theorem rowSlice1_len : rowSlice1.length = 50 := rfl

private def rowSlice2 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (2, 18, [(2, 1), (3, 1), (17, 1)]),
    (20, 52, [(5, 1), (17, 1)]),
    (24, 44, [(2, 1), (41, 1)]),
    (14, 44, [(3, 1), (31, 1)]),
    (28, 44, [(2, 4), (5, 1)]),
    (7, 23, [(2, 1), (3, 1), (17, 1)]),
    (32, 44, [(2, 1), (3, 1), (13, 1)]),
    (16, 52, [(5, 1), (19, 1)]),
    (24, 44, [(2, 3), (11, 1)]),
    (3, 23, [(2, 1), (5, 1), (11, 1)]),
    (22, 44, [(2, 2), (23, 1)]),
    (21, 44, [(2, 1), (47, 1)]),
    (32, 44, [(2, 2), (3, 1), (7, 1)]),
    (31, 52, [(2, 1), (43, 1)]),
    (40, 52, [(2, 1), (3, 1), (13, 1)]),
    (5, 23, [(2, 1), (3, 1), (19, 1)]),
    (32, 52, [(2, 3), (11, 1)]),
    (23, 44, [(2, 1), (7, 2)]),
    (2, 18, [(2, 3), (3, 1), (5, 1)]),
    (4, 52, [(7, 1), (17, 1)]),
    (18, 44, [(2, 1), (53, 1)]),
    (8, 44, [(3, 2), (13, 1)]),
    (42, 54, [(2, 2), (3, 1), (7, 1)]),
    (7, 23, [(2, 3), (3, 1), (5, 1)]),
    (73, 93, [(5, 1), (11, 1)]),
    (31, 52, [(2, 1), (7, 2)]),
    (28, 44, [(2, 1), (3, 1), (17, 1)]),
    (5, 23, [(2, 1), (3, 2), (7, 1)]),
    (16, 44, [(2, 2), (29, 1)]),
    (15, 44, [(2, 1), (59, 1)]),
    (24, 44, [(2, 1), (5, 1), (11, 1)]),
    (3, 23, [(2, 2), (3, 1), (11, 1)]),
    (14, 44, [(2, 1), (61, 1)]),
    (14, 54, [(3, 1), (41, 1)]),
    (14, 44, [(2, 2), (31, 1)]),
    (1, 23, [(2, 1), (3, 1), (23, 1)]),
    (12, 44, [(2, 7)]),
    (23, 52, [(2, 1), (59, 1)]),
    (32, 52, [(2, 1), (5, 1), (11, 1)]),
    (8, 44, [(3, 3), (5, 1)]),
    (22, 52, [(2, 1), (61, 1)]),
    (11, 44, [(2, 1), (67, 1)]),
    (22, 52, [(2, 2), (31, 1)]),
    (6, 52, [(3, 1), (47, 1)]),
    (12, 44, [(2, 3), (17, 1)]),
    (2, 44, [(3, 1), (7, 2)]),
    (20, 44, [(2, 1), (5, 1), (13, 1)]),
    (9, 44, [(2, 1), (71, 1)]),
    (26, 44, [(2, 1), (3, 2), (7, 1)]),
    (3, 23, [(2, 1), (3, 1), (5, 2)])
  ]

private theorem rowSlice2_ok : checkRows 104 rowSlice2 = true := rfl

private theorem rowSlice2_len : rowSlice2.length = 50 := rfl

private def rowSlice3 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (8, 44, [(2, 1), (73, 1)]),
    (21, 54, [(2, 1), (67, 1)]),
    (8, 44, [(2, 2), (37, 1)]),
    (4, 52, [(3, 2), (17, 1)]),
    (28, 52, [(2, 1), (5, 1), (13, 1)]),
    (17, 52, [(2, 1), (71, 1)]),
    (8, 44, [(2, 3), (19, 1)]),
    (2, 54, [(3, 1), (53, 1)]),
    (16, 52, [(2, 1), (73, 1)]),
    (5, 44, [(2, 1), (79, 1)]),
    (20, 44, [(2, 4), (3, 2)]),
    (22, 82, [(11, 1), (13, 1)]),
    (18, 54, [(2, 2), (37, 1)]),
    (118, 139, [(7, 2)]),
    (4, 44, [(2, 2), (41, 1)]),
    (3, 44, [(2, 1), (83, 1)]),
    (18, 54, [(2, 3), (19, 1)]),
    (13, 52, [(2, 1), (79, 1)]),
    (12, 44, [(2, 5), (5, 1)]),
    (15, 54, [(2, 1), (79, 1)]),
    (2, 44, [(2, 2), (43, 1)]),
    (49, 67, [(2, 1), (3, 2), (7, 1)]),
    (20, 44, [(2, 2), (3, 1), (13, 1)]),
    (11, 52, [(2, 1), (83, 1)]),
    (14, 54, [(2, 2), (41, 1)]),
    (17, 44, [(2, 1), (3, 4)]),
    (4, 44, [(2, 4), (11, 1)]),
    (46, 82, [(3, 3), (5, 1)]),
    (12, 44, [(2, 1), (5, 1), (17, 1)]),
    (31, 67, [(2, 3), (19, 1)]),
    (28, 52, [(2, 2), (3, 1), (13, 1)]),
    (63, 93, [(2, 1), (61, 1)]),
    (8, 52, [(2, 1), (89, 1)]),
    (25, 52, [(2, 1), (3, 4)]),
    (20, 44, [(2, 3), (3, 1), (7, 1)]),
    (27, 54, [(2, 1), (3, 4)]),
    (8, 44, [(2, 1), (7, 1), (13, 1)]),
    (27, 67, [(2, 2), (41, 1)]),
    (8, 52, [(2, 3), (23, 1)]),
    (86, 139, [(107, 1)]),
    (6, 52, [(2, 2), (47, 1)]),
    (35, 67, [(2, 5), (5, 1)]),
    (28, 52, [(2, 3), (3, 1), (7, 1)]),
    (25, 67, [(2, 2), (43, 1)]),
    (2, 44, [(2, 2), (7, 2)]),
    (4, 52, [(3, 1), (5, 1), (13, 1)]),
    (14, 44, [(2, 1), (3, 1), (31, 1)]),
    (6, 54, [(3, 1), (5, 1), (13, 1)]),
    (1, 67, [(3, 1), (67, 1)]),
    (27, 67, [(2, 4), (11, 1)])
  ]

private theorem rowSlice3_ok : checkRows 154 rowSlice3 = true := rfl

private theorem rowSlice3_len : rowSlice3.length = 50 := rfl

private def rowSlice4 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (4, 44, [(2, 3), (5, 2)]),
    (35, 67, [(2, 1), (5, 1), (17, 1)]),
    (10, 52, [(2, 2), (7, 2)]),
    (1, 52, [(2, 1), (103, 1)]),
    (22, 52, [(2, 1), (3, 1), (31, 1)]),
    (3, 54, [(2, 1), (103, 1)]),
    (24, 54, [(2, 1), (3, 1), (31, 1)]),
    (43, 67, [(2, 3), (3, 1), (7, 1)]),
    (14, 44, [(2, 1), (3, 2), (11, 1)]),
    (19, 67, [(2, 1), (97, 1)]),
    (2, 54, [(2, 2), (53, 1)]),
    (1, 54, [(2, 1), (107, 1)]),
    (12, 44, [(2, 2), (3, 1), (17, 1)]),
    (16, 82, [(3, 1), (67, 1)]),
    (42, 82, [(2, 4), (11, 1)]),
    (17, 67, [(2, 1), (101, 1)]),
    (22, 52, [(2, 1), (3, 2), (11, 1)]),
    (25, 67, [(2, 2), (7, 2)]),
    (24, 54, [(2, 1), (3, 2), (11, 1)]),
    (37, 67, [(2, 1), (3, 1), (31, 1)]),
    (4, 44, [(2, 2), (5, 1), (11, 1)]),
    (12, 82, [(3, 1), (71, 1)]),
    (22, 54, [(2, 2), (3, 1), (17, 1)]),
    (15, 67, [(2, 2), (53, 1)]),
    (4, 52, [(2, 5), (7, 1)]),
    (10, 82, [(3, 1), (73, 1)]),
    (8, 44, [(2, 1), (3, 1), (37, 1)]),
    (13, 67, [(2, 1), (109, 1)]),
    (12, 52, [(2, 2), (5, 1), (11, 1)]),
    (49, 93, [(2, 3), (23, 1)]),
    (14, 54, [(2, 2), (5, 1), (11, 1)]),
    (37, 67, [(2, 1), (3, 2), (11, 1)]),
    (8, 44, [(2, 2), (3, 1), (19, 1)]),
    (11, 67, [(2, 1), (113, 1)]),
    (8, 52, [(2, 1), (5, 1), (23, 1)]),
    (35, 67, [(2, 2), (3, 1), (17, 1)]),
    (10, 54, [(2, 1), (5, 1), (23, 1)]),
    (4, 82, [(3, 1), (79, 1)]),
    (8, 44, [(2, 1), (3, 2), (13, 1)]),
    (11, 67, [(2, 3), (29, 1)]),
    (16, 52, [(2, 2), (3, 1), (19, 1)]),
    (9, 67, [(2, 2), (59, 1)]),
    (18, 54, [(2, 2), (3, 1), (19, 1)]),
    (27, 67, [(2, 2), (5, 1), (11, 1)]),
    (42, 93, [(2, 1), (103, 1)]),
    (63, 93, [(2, 1), (3, 1), (31, 1)]),
    (4, 44, [(2, 1), (3, 1), (41, 1)]),
    (7, 67, [(2, 2), (61, 1)]),
    (12, 44, [(2, 4), (3, 1), (5, 1)]),
    (23, 67, [(2, 1), (5, 1), (23, 1)])
  ]

private theorem rowSlice4_ok : checkRows 204 rowSlice4 = true := rfl

private theorem rowSlice4_len : rowSlice4.length = 50 := rfl

private def rowSlice5 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (4, 54, [(2, 1), (5, 3)]),
    (7, 67, [(2, 3), (31, 1)]),
    (23, 139, [(233, 1)]),
    (19, 67, [(2, 1), (7, 1), (17, 1)]),
    (12, 52, [(2, 1), (3, 1), (41, 1)]),
    (3, 67, [(2, 8)]),
    (2, 44, [(2, 1), (3, 1), (43, 1)]),
    (63, 93, [(2, 1), (3, 2), (11, 1)]),
    (22, 54, [(2, 4), (3, 1), (5, 1)]),
    (37, 93, [(2, 1), (113, 1)]),
    (4, 52, [(2, 2), (5, 1), (13, 1)]),
    (31, 67, [(2, 1), (3, 2), (13, 1)]),
    (6, 54, [(2, 2), (5, 1), (13, 1)]),
    (17, 67, [(2, 1), (5, 3)]),
    (4, 44, [(2, 3), (3, 1), (11, 1)]),
    (1, 67, [(2, 2), (67, 1)]),
    (12, 54, [(2, 1), (3, 1), (43, 1)]),
    (35, 93, [(2, 2), (59, 1)]),
    (34, 82, [(2, 1), (7, 1), (17, 1)]),
    (27, 67, [(2, 1), (3, 1), (41, 1)]),
    (18, 82, [(2, 8)]),
    (3, 67, [(2, 4), (17, 1)]),
    (12, 52, [(2, 3), (3, 1), (11, 1)]),
    (33, 93, [(2, 2), (61, 1)]),
    (8, 44, [(2, 1), (3, 3), (5, 1)]),
    (13, 67, [(2, 1), (7, 1), (19, 1)]),
    (46, 82, [(2, 1), (3, 2), (13, 1)]),
    (33, 93, [(2, 3), (31, 1)]),
    (32, 82, [(2, 1), (5, 3)]),
    (25, 67, [(2, 1), (3, 1), (43, 1)]),
    (4, 52, [(2, 3), (5, 1), (7, 1)]),
    (29, 93, [(2, 8)]),
    (16, 52, [(2, 1), (3, 3), (5, 1)]),
    (24, 155, [(263, 1)]),
    (6, 52, [(2, 1), (3, 1), (47, 1)]),
    (111, 155, [(2, 1), (89, 1)]),
    (8, 54, [(2, 1), (3, 1), (47, 1)]),
    (27, 67, [(2, 3), (3, 1), (11, 1)]),
    (4, 52, [(2, 5), (3, 2)]),
    (7, 67, [(2, 1), (11, 1), (13, 1)]),
    (6, 54, [(2, 5), (3, 2)]),
    (10, 82, [(3, 1), (5, 1), (19, 1)]),
    (2, 44, [(2, 1), (3, 1), (7, 2)]),
    (14, 155, [(283, 1)]),
    (40, 82, [(2, 1), (3, 1), (43, 1)]),
    (19, 67, [(2, 3), (5, 1), (7, 1)]),
    (3, 93, [(3, 3), (11, 1)]),
    (11, 67, [(2, 1), (5, 1), (29, 1)]),
    (10, 82, [(2, 2), (73, 1)]),
    (21, 67, [(2, 1), (3, 1), (47, 1)])
  ]

private theorem rowSlice5_ok : checkRows 254 rowSlice5 = true := rfl

private theorem rowSlice5_len : rowSlice5.length = 50 := rfl

private def rowSlice6 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (4, 44, [(2, 2), (3, 1), (5, 2)]),
    (39, 93, [(2, 1), (7, 1), (19, 1)]),
    (12, 54, [(2, 1), (3, 1), (7, 2)]),
    (19, 67, [(2, 5), (3, 2)]),
    (22, 82, [(2, 1), (11, 1), (13, 1)]),
    (7, 82, [(2, 1), (151, 1)]),
    (4, 52, [(2, 1), (3, 2), (17, 1)]),
    (107, 139, [(2, 2), (3, 1), (17, 1)]),
    (12, 52, [(2, 2), (3, 1), (5, 2)]),
    (21, 93, [(2, 2), (73, 1)]),
    (14, 54, [(2, 2), (3, 1), (5, 2)]),
    (7, 67, [(2, 2), (7, 1), (11, 1)]),
    (4, 52, [(2, 3), (3, 1), (13, 1)]),
    (7, 67, [(2, 1), (5, 1), (31, 1)]),
    (6, 54, [(2, 3), (3, 1), (13, 1)]),
    (25, 67, [(2, 1), (3, 1), (7, 2)]),
    (2, 54, [(2, 1), (3, 1), (53, 1)]),
    (115, 166, [(2, 1), (103, 1)]),
    (34, 82, [(2, 5), (3, 2)]),
    (1, 67, [(2, 1), (7, 1), (23, 1)]),
    (19, 139, [(5, 1), (61, 1)]),
    (19, 67, [(2, 1), (3, 2), (17, 1)]),
    (84, 139, [(2, 1), (11, 2)]),
    (27, 67, [(2, 2), (3, 1), (5, 2)]),
    (49, 139, [(3, 2), (31, 1)]),
    (15, 93, [(2, 1), (157, 1)]),
    (2, 82, [(2, 3), (41, 1)]),
    (19, 67, [(2, 3), (3, 1), (13, 1)]),
    (22, 82, [(2, 1), (5, 1), (31, 1)]),
    (15, 67, [(2, 1), (3, 1), (53, 1)]),
    (4, 44, [(2, 1), (3, 1), (5, 1), (11, 1)]),
    (115, 155, [(2, 2), (5, 1), (11, 1)]),
    (21, 93, [(3, 2), (5, 1), (7, 1)]),
    (13, 67, [(2, 2), (3, 4)]),
    (16, 82, [(2, 1), (7, 1), (23, 1)]),
    (89, 139, [(2, 1), (5, 3)]),
    (4, 52, [(2, 4), (3, 1), (7, 1)]),
    (13, 93, [(2, 3), (41, 1)]),
    (12, 52, [(2, 1), (3, 1), (5, 1), (11, 1)]),
    (3, 67, [(2, 2), (5, 1), (17, 1)]),
    (14, 54, [(2, 1), (3, 1), (5, 1), (11, 1)]),
    (51, 93, [(2, 1), (3, 1), (7, 2)]),
    (34, 82, [(2, 3), (3, 1), (13, 1)]),
    (75, 139, [(2, 4), (17, 1)]),
    (30, 82, [(2, 1), (3, 1), (53, 1)]),
    (27, 93, [(2, 1), (7, 1), (23, 1)]),
    (5, 93, [(3, 1), (5, 1), (23, 1)]),
    (45, 93, [(2, 1), (3, 2), (17, 1)]),
    (28, 82, [(2, 2), (3, 4)]),
    (7, 93, [(2, 1), (173, 1)])
  ]

private theorem rowSlice6_ok : checkRows 304 rowSlice6 = true := rfl

private theorem rowSlice6_len : rowSlice6.length = 50 := rfl

private def rowSlice7 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (2, 82, [(2, 5), (11, 1)]),
    (13, 67, [(2, 1), (3, 2), (19, 1)]),
    (83, 155, [(3, 1), (7, 1), (13, 1)]),
    (7, 67, [(2, 1), (5, 2), (7, 1)]),
    (18, 82, [(2, 2), (5, 1), (17, 1)]),
    (11, 67, [(2, 2), (3, 1), (29, 1)]),
    (35, 155, [(5, 2), (13, 1)]),
    (5, 93, [(2, 2), (89, 1)]),
    (4, 93, [(2, 1), (179, 1)]),
    (9, 67, [(2, 1), (3, 1), (59, 1)]),
    (4, 52, [(2, 3), (3, 2), (5, 1)]),
    (3, 93, [(2, 1), (181, 1)]),
    (6, 54, [(2, 3), (3, 2), (5, 1)]),
    (101, 155, [(2, 1), (7, 1), (19, 1)]),
    (83, 155, [(3, 1), (5, 1), (19, 1)]),
    (29, 93, [(2, 2), (5, 1), (17, 1)]),
    (28, 82, [(2, 1), (3, 2), (19, 1)]),
    (67, 139, [(2, 4), (19, 1)]),
    (22, 82, [(2, 1), (5, 2), (7, 1)]),
    (7, 67, [(2, 1), (3, 1), (61, 1)]),
    (10, 82, [(2, 2), (7, 1), (13, 1)]),
    (61, 139, [(2, 1), (157, 1)]),
    (2, 82, [(2, 1), (11, 1), (17, 1)]),
    (1, 93, [(2, 3), (47, 1)]),
    (24, 82, [(2, 1), (3, 1), (59, 1)]),
    (7, 67, [(2, 2), (3, 1), (31, 1)]),
    (10, 82, [(2, 1), (5, 1), (37, 1)]),
    (39, 93, [(2, 1), (3, 2), (19, 1)]),
    (31, 139, [(3, 3), (13, 1)]),
    (33, 93, [(2, 1), (5, 2), (7, 1)]),
    (58, 139, [(2, 1), (163, 1)]),
    (21, 93, [(2, 2), (7, 1), (13, 1)]),
    (94, 166, [(2, 2), (73, 1)]),
    (3, 67, [(2, 7), (3, 1)]),
    (22, 82, [(2, 1), (3, 1), (61, 1)]),
    (35, 93, [(2, 1), (3, 1), (59, 1)]),
    (10, 82, [(2, 2), (5, 1), (19, 1)]),
    (13, 67, [(2, 1), (3, 3), (7, 1)]),
    (29, 139, [(3, 1), (11, 2)]),
    (77, 155, [(2, 2), (79, 1)]),
    (4, 52, [(2, 1), (3, 1), (5, 1), (13, 1)]),
    (73, 139, [(2, 1), (7, 1), (23, 1)]),
    (6, 54, [(2, 1), (3, 1), (5, 1), (13, 1)]),
    (91, 139, [(2, 1), (3, 2), (17, 1)]),
    (47, 155, [(3, 3), (13, 1)]),
    (33, 93, [(2, 1), (3, 1), (61, 1)]),
    (13, 139, [(3, 2), (43, 1)]),
    (9, 93, [(2, 3), (7, 2)]),
    (2, 82, [(2, 4), (5, 2)]),
    (1, 67, [(2, 1), (3, 1), (67, 1)])
  ]

private theorem rowSlice7_ok : checkRows 354 rowSlice7 = true := rfl

private theorem rowSlice7_len : rowSlice7.length = 50 := rfl

private def rowSlice8 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (19, 139, [(5, 1), (7, 1), (11, 1)]),
    (33, 93, [(2, 2), (3, 1), (31, 1)]),
    (28, 82, [(2, 1), (3, 3), (7, 1)]),
    (51, 139, [(2, 2), (89, 1)]),
    (50, 139, [(2, 1), (179, 1)]),
    (19, 67, [(2, 1), (3, 1), (5, 1), (13, 1)]),
    (29, 155, [(3, 1), (127, 1)]),
    (3, 67, [(2, 3), (3, 1), (17, 1)]),
    (2, 82, [(2, 1), (5, 1), (41, 1)]),
    (13, 93, [(2, 4), (5, 2)]),
    (3, 139, [(3, 1), (137, 1)]),
    (1, 67, [(2, 1), (3, 2), (23, 1)]),
    (29, 155, [(3, 2), (43, 1)]),
    (39, 93, [(2, 1), (3, 3), (7, 1)]),
    (16, 82, [(2, 1), (3, 1), (67, 1)]),
    (51, 139, [(2, 4), (23, 1)]),
    (35, 155, [(5, 1), (7, 1), (11, 1)]),
    (3, 93, [(2, 1), (11, 1), (19, 1)]),
    (100, 166, [(2, 1), (7, 1), (23, 1)]),
    (13, 93, [(2, 1), (5, 1), (41, 1)]),
    (4, 52, [(2, 2), (3, 1), (5, 1), (7, 1)]),
    (101, 155, [(2, 2), (3, 4)]),
    (6, 54, [(2, 2), (3, 1), (5, 1), (7, 1)]),
    (85, 139, [(2, 1), (3, 2), (19, 1)]),
    (77, 185, [(3, 3), (13, 1)]),
    (27, 93, [(2, 1), (3, 1), (67, 1)]),
    (16, 82, [(2, 1), (3, 2), (23, 1)]),
    (43, 139, [(2, 2), (97, 1)]),
    (114, 166, [(2, 1), (3, 1), (53, 1)]),
    (59, 139, [(2, 1), (11, 1), (17, 1)]),
    (17, 155, [(3, 1), (139, 1)]),
    (45, 93, [(2, 1), (3, 1), (5, 1), (13, 1)]),
    (31, 139, [(3, 4), (5, 1)]),
    (3, 93, [(2, 1), (7, 1), (31, 1)]),
    (12, 82, [(2, 1), (3, 1), (71, 1)]),
    (19, 67, [(2, 2), (3, 1), (5, 1), (7, 1)]),
    (17, 155, [(3, 2), (47, 1)]),
    (27, 93, [(2, 1), (3, 2), (23, 1)]),
    (2, 82, [(2, 3), (5, 1), (11, 1)]),
    (39, 139, [(2, 2), (101, 1)]),
    (116, 196, [(2, 3), (41, 1)]),
    (79, 139, [(2, 1), (3, 1), (61, 1)]),
    (47, 155, [(3, 1), (7, 1), (19, 1)]),
    (55, 139, [(2, 3), (7, 2)]),
    (10, 82, [(2, 1), (3, 1), (73, 1)]),
    (23, 93, [(2, 1), (3, 1), (71, 1)]),
    (74, 166, [(2, 3), (47, 1)]),
    (79, 139, [(2, 2), (3, 1), (31, 1)]),
    (47, 155, [(3, 4), (5, 1)]),
    (13, 93, [(2, 3), (5, 1), (11, 1)])
  ]

private theorem rowSlice8_ok : checkRows 404 rowSlice8 = true := rfl

private theorem rowSlice8_len : rowSlice8.length = 50 := rfl

private def rowSlice9 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (10, 82, [(2, 2), (3, 1), (37, 1)]),
    (131, 185, [(2, 2), (3, 4)]),
    (34, 139, [(2, 1), (211, 1)]),
    (7, 67, [(2, 1), (3, 2), (5, 2)]),
    (5, 155, [(3, 1), (151, 1)]),
    (21, 93, [(2, 1), (3, 1), (73, 1)]),
    (86, 166, [(2, 1), (11, 1), (17, 1)]),
    (33, 139, [(2, 2), (107, 1)]),
    (27, 139, [(3, 1), (5, 1), (29, 1)]),
    (85, 139, [(2, 1), (3, 3), (7, 1)]),
    (35, 155, [(3, 1), (11, 1), (13, 1)]),
    (5, 93, [(2, 2), (5, 1), (23, 1)]),
    (10, 82, [(2, 3), (3, 1), (19, 1)]),
    (31, 139, [(2, 2), (109, 1)]),
    (106, 196, [(2, 1), (181, 1)]),
    (7, 67, [(2, 1), (3, 1), (7, 1), (11, 1)]),
    (11, 155, [(3, 3), (17, 1)]),
    (1, 93, [(2, 1), (5, 1), (47, 1)]),
    (22, 82, [(2, 1), (3, 2), (5, 2)]),
    (131, 185, [(2, 1), (3, 2), (19, 1)]),
    (28, 139, [(2, 1), (223, 1)]),
    (73, 139, [(2, 1), (3, 1), (67, 1)]),
    (64, 166, [(2, 2), (103, 1)]),
    (21, 93, [(2, 3), (3, 1), (19, 1)]),
    (4, 82, [(2, 1), (3, 1), (79, 1)]),
    (27, 139, [(2, 2), (113, 1)]),
    (26, 139, [(2, 1), (227, 1)]),
    (91, 139, [(2, 1), (3, 1), (5, 1), (13, 1)]),
    (77, 185, [(3, 4), (5, 1)]),
    (3, 67, [(2, 5), (3, 1), (5, 1)]),
    (22, 82, [(2, 1), (3, 1), (7, 1), (11, 1)]),
    (43, 139, [(2, 1), (13, 1), (17, 1)]),
    (62, 166, [(2, 3), (53, 1)]),
    (1, 82, [(2, 1), (3, 5)]),
    (60, 166, [(2, 2), (107, 1)]),
    (15, 93, [(2, 1), (3, 1), (79, 1)]),
    (7, 139, [(3, 1), (7, 1), (23, 1)]),
    (27, 139, [(2, 4), (29, 1)]),
    (98, 196, [(2, 1), (197, 1)]),
    (4, 166, [(3, 1), (163, 1)]),
    (2, 82, [(2, 2), (3, 1), (41, 1)]),
    (33, 93, [(2, 1), (3, 1), (7, 1), (11, 1)]),
    (42, 155, [(2, 1), (227, 1)]),
    (107, 155, [(2, 1), (3, 1), (5, 1), (13, 1)]),
    (18, 82, [(2, 5), (3, 1), (5, 1)]),
    (9, 93, [(2, 1), (5, 1), (7, 2)]),
    (35, 155, [(3, 1), (5, 1), (31, 1)]),
    (19, 139, [(2, 1), (241, 1)]),
    (100, 166, [(2, 1), (3, 1), (67, 1)]),
    (89, 155, [(2, 1), (3, 2), (23, 1)])
  ]

private theorem rowSlice9_ok : checkRows 454 rowSlice9 = true := rfl

private theorem rowSlice9_len : rowSlice9.length = 50 := rfl

private def rowSlice10 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (112, 196, [(2, 3), (7, 2)]),
    (13, 93, [(2, 2), (3, 1), (41, 1)]),
    (23, 155, [(3, 1), (7, 1), (23, 1)]),
    (19, 139, [(2, 3), (61, 1)]),
    (118, 166, [(2, 1), (3, 1), (5, 1), (13, 1)]),
    (11, 93, [(2, 1), (3, 1), (83, 1)]),
    (52, 166, [(2, 1), (229, 1)]),
    (51, 139, [(2, 2), (5, 1), (23, 1)]),
    (70, 166, [(2, 1), (13, 1), (17, 1)]),
    (3, 67, [(2, 1), (3, 1), (5, 1), (17, 1)]),
    (10, 82, [(2, 3), (3, 2), (7, 1)]),
    (19, 139, [(2, 4), (31, 1)]),
    (14, 139, [(2, 1), (251, 1)]),
    (47, 139, [(2, 1), (5, 1), (47, 1)]),
    (54, 166, [(2, 4), (29, 1)]),
    (43, 139, [(2, 2), (7, 1), (17, 1)]),
    (19, 185, [(3, 1), (167, 1)]),
    (13, 139, [(2, 2), (127, 1)]),
    (50, 166, [(2, 3), (59, 1)]),
    (11, 139, [(2, 9)]),
    (88, 196, [(2, 2), (109, 1)]),
    (9, 93, [(2, 2), (3, 1), (43, 1)]),
    (86, 166, [(2, 3), (5, 1), (11, 1)]),
    (67, 155, [(2, 2), (5, 1), (23, 1)]),
    (18, 82, [(2, 1), (3, 1), (5, 1), (17, 1)]),
    (79, 139, [(2, 1), (3, 2), (5, 2)]),
    (2, 82, [(2, 4), (3, 1), (11, 1)]),
    (9, 93, [(2, 1), (3, 2), (29, 1)]),
    (30, 155, [(2, 1), (251, 1)]),
    (9, 139, [(2, 2), (131, 1)]),
    (8, 139, [(2, 1), (263, 1)]),
    (29, 139, [(2, 1), (11, 1), (23, 1)]),
    (23, 185, [(3, 3), (19, 1)]),
    (29, 155, [(2, 2), (127, 1)]),
    (78, 166, [(2, 2), (5, 1), (23, 1)]),
    (5, 93, [(2, 1), (3, 1), (89, 1)]),
    (56, 166, [(2, 2), (11, 2)]),
    (13, 93, [(2, 4), (3, 1), (11, 1)]),
    (46, 166, [(2, 4), (31, 1)]),
    (5, 139, [(2, 1), (269, 1)]),
    (19, 139, [(3, 1), (5, 2), (7, 1)]),
    (55, 139, [(2, 1), (5, 1), (7, 2)]),
    (4, 139, [(2, 1), (271, 1)]),
    (65, 185, [(2, 1), (241, 1)]),
    (40, 166, [(2, 2), (127, 1)]),
    (31, 139, [(2, 1), (7, 1), (37, 1)]),
    (10, 82, [(2, 2), (3, 3), (5, 1)]),
    (3, 139, [(2, 2), (137, 1)]),
    (38, 166, [(2, 1), (257, 1)]),
    (65, 185, [(2, 3), (61, 1)])
  ]

private theorem rowSlice10_ok : checkRows 504 rowSlice10 = true := rfl

private theorem rowSlice10_len : rowSlice10.length = 50 := rfl

private def rowSlice11 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (5, 185, [(3, 2), (61, 1)]),
    (1, 139, [(2, 1), (277, 1)]),
    (10, 82, [(2, 1), (3, 1), (7, 1), (13, 1)]),
    (5, 93, [(2, 3), (3, 1), (23, 1)]),
    (76, 196, [(2, 1), (241, 1)]),
    (21, 155, [(2, 1), (269, 1)]),
    (35, 155, [(3, 1), (5, 2), (7, 1)]),
    (3, 93, [(2, 1), (3, 2), (31, 1)]),
    (20, 155, [(2, 1), (271, 1)]),
    (31, 139, [(2, 2), (7, 1), (19, 1)]),
    (76, 196, [(2, 3), (61, 1)]),
    (1, 93, [(2, 2), (3, 1), (47, 1)]),
    (11, 155, [(3, 1), (5, 1), (37, 1)]),
    (21, 93, [(2, 1), (3, 1), (7, 1), (13, 1)]),
    (106, 166, [(2, 1), (3, 1), (7, 1), (11, 1)]),
    (57, 185, [(2, 9)]),
    (32, 166, [(2, 1), (269, 1)]),
    (55, 139, [(2, 2), (3, 1), (43, 1)]),
    (82, 166, [(2, 1), (5, 1), (7, 2)]),
    (17, 155, [(2, 2), (139, 1)]),
    (104, 196, [(2, 1), (5, 1), (47, 1)]),
    (125, 185, [(2, 1), (3, 2), (5, 2)]),
    (58, 166, [(2, 1), (7, 1), (37, 1)]),
    (55, 139, [(2, 1), (3, 2), (29, 1)]),
    (30, 166, [(2, 2), (137, 1)]),
    (47, 155, [(2, 2), (7, 1), (19, 1)]),
    (10, 82, [(2, 1), (3, 1), (5, 1), (19, 1)]),
    (3, 139, [(2, 1), (17, 2)]),
    (28, 166, [(2, 1), (277, 1)]),
    (15, 155, [(2, 3), (71, 1)]),
    (28, 166, [(2, 2), (139, 1)]),
    (51, 139, [(2, 1), (3, 1), (89, 1)]),
    (25, 185, [(3, 1), (11, 1), (17, 1)]),
    (59, 139, [(2, 4), (3, 1), (11, 1)]),
    (26, 166, [(2, 1), (281, 1)]),
    (39, 139, [(2, 1), (5, 2), (11, 1)]),
    (58, 166, [(2, 2), (7, 1), (19, 1)]),
    (21, 93, [(2, 1), (3, 1), (5, 1), (19, 1)]),
    (62, 166, [(2, 1), (5, 1), (53, 1)]),
    (19, 139, [(2, 1), (7, 1), (41, 1)]),
    (26, 166, [(2, 3), (71, 1)]),
    (9, 155, [(2, 1), (293, 1)]),
    (11, 155, [(3, 2), (5, 1), (13, 1)]),
    (3, 93, [(2, 1), (3, 3), (11, 1)]),
    (82, 166, [(2, 2), (3, 1), (43, 1)]),
    (4, 196, [(5, 1), (7, 1), (17, 1)]),
    (62, 196, [(2, 1), (269, 1)]),
    (67, 155, [(2, 1), (3, 1), (89, 1)]),
    (2, 82, [(2, 3), (3, 1), (5, 2)]),
    (43, 139, [(2, 4), (5, 1), (7, 1)])
  ]

private theorem rowSlice11_ok : checkRows 554 rowSlice11 = true := rfl

private theorem rowSlice11_len : rowSlice11.length = 50 := rfl

private def rowSlice12 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (82, 166, [(2, 1), (3, 2), (29, 1)]),
    (7, 139, [(2, 1), (13, 1), (23, 1)]),
    (20, 166, [(2, 1), (293, 1)]),
    (27, 139, [(2, 2), (5, 1), (29, 1)]),
    (30, 166, [(2, 1), (17, 2)]),
    (5, 155, [(2, 2), (151, 1)]),
    (44, 185, [(2, 1), (283, 1)]),
    (47, 139, [(2, 2), (3, 1), (47, 1)]),
    (78, 166, [(2, 1), (3, 1), (89, 1)]),
    (13, 93, [(2, 3), (3, 1), (5, 2)]),
    (18, 166, [(2, 2), (149, 1)]),
    (13, 139, [(2, 1), (7, 1), (43, 1)]),
    (2, 155, [(2, 1), (307, 1)]),
    (101, 185, [(2, 2), (3, 1), (43, 1)]),
    (46, 166, [(2, 2), (11, 1), (13, 1)]),
    (43, 139, [(2, 6), (3, 2)]),
    (16, 166, [(2, 2), (151, 1)]),
    (23, 155, [(2, 1), (13, 1), (23, 1)]),
    (92, 196, [(2, 1), (5, 1), (53, 1)]),
    (43, 155, [(2, 2), (5, 1), (29, 1)]),
    (56, 196, [(2, 3), (71, 1)]),
    (43, 139, [(2, 1), (3, 1), (97, 1)]),
    (17, 185, [(3, 1), (7, 1), (29, 1)]),
    (63, 155, [(2, 2), (3, 1), (47, 1)]),
    (112, 196, [(2, 2), (3, 1), (43, 1)]),
    (19, 139, [(2, 1), (5, 1), (61, 1)]),
    (22, 166, [(2, 5), (19, 1)]),
    (29, 155, [(2, 1), (7, 1), (43, 1)]),
    (34, 166, [(2, 1), (13, 1), (23, 1)]),
    (11, 166, [(2, 1), (311, 1)]),
    (54, 166, [(2, 2), (5, 1), (29, 1)]),
    (19, 139, [(2, 3), (7, 1), (11, 1)]),
    (10, 166, [(2, 1), (313, 1)]),
    (67, 139, [(2, 1), (3, 1), (5, 1), (19, 1)]),
    (10, 166, [(2, 2), (157, 1)]),
    (19, 139, [(2, 2), (5, 1), (31, 1)]),
    (10, 82, [(2, 1), (3, 2), (5, 1), (7, 1)]),
    (59, 155, [(2, 1), (3, 1), (97, 1)]),
    (8, 166, [(2, 1), (317, 1)]),
    (49, 139, [(2, 1), (3, 3), (11, 1)]),
    (48, 196, [(2, 2), (149, 1)]),
    (39, 139, [(2, 1), (3, 1), (101, 1)]),
    (70, 166, [(2, 6), (3, 2)]),
    (233, 299, [(2, 1), (3, 2), (23, 1)]),
    (76, 196, [(2, 2), (11, 1), (13, 1)]),
    (41, 185, [(2, 5), (19, 1)]),
    (46, 196, [(2, 2), (151, 1)]),
    (21, 93, [(2, 1), (3, 2), (5, 1), (7, 1)]),
    (70, 166, [(2, 1), (3, 1), (97, 1)]),
    (15, 155, [(2, 1), (11, 1), (29, 1)])
  ]

private theorem rowSlice12_ok : checkRows 604 rowSlice12 = true := rfl

private theorem rowSlice12_len : rowSlice12.length = 50 := rfl

private def rowSlice13 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (51, 249, [(3, 2), (67, 1)]),
    (37, 139, [(2, 1), (3, 1), (103, 1)]),
    (4, 166, [(2, 2), (163, 1)]),
    (11, 155, [(2, 1), (17, 1), (19, 1)]),
    (9, 299, [(11, 1), (59, 1)]),
    (1, 139, [(2, 1), (7, 1), (47, 1)]),
    (52, 196, [(2, 5), (19, 1)]),
    (55, 155, [(2, 1), (3, 1), (101, 1)]),
    (2, 82, [(2, 2), (3, 1), (5, 1), (11, 1)]),
    (1, 166, [(2, 1), (331, 1)]),
    (26, 166, [(2, 1), (11, 1), (29, 1)]),
    (89, 185, [(2, 6), (3, 2)]),
    (2, 166, [(2, 3), (83, 1)]),
    (43, 139, [(2, 4), (3, 1), (13, 1)]),
    (22, 166, [(2, 1), (17, 1), (19, 1)]),
    (19, 139, [(2, 1), (5, 2), (13, 1)]),
    (76, 166, [(2, 1), (3, 3), (11, 1)]),
    (35, 139, [(2, 2), (3, 1), (53, 1)]),
    (66, 166, [(2, 1), (3, 1), (101, 1)]),
    (13, 93, [(2, 2), (3, 1), (5, 1), (11, 1)]),
    (108, 249, [(2, 1), (283, 1)]),
    (33, 139, [(2, 1), (3, 1), (107, 1)]),
    (100, 196, [(2, 6), (3, 2)]),
    (7, 139, [(2, 1), (5, 1), (67, 1)]),
    (34, 166, [(2, 2), (7, 1), (23, 1)]),
    (31, 139, [(2, 3), (3, 4)]),
    (5, 185, [(3, 3), (5, 2)]),
    (25, 185, [(2, 4), (41, 1)]),
    (64, 166, [(2, 1), (3, 1), (103, 1)]),
    (59, 155, [(2, 4), (3, 1), (13, 1)]),
    (47, 299, [(7, 2), (13, 1)]),
    (31, 139, [(2, 1), (3, 1), (109, 1)]),
    (10, 166, [(2, 2), (13, 2)]),
    (5, 155, [(2, 1), (11, 1), (31, 1)]),
    (113, 333, [(5, 2), (23, 1)]),
    (95, 185, [(2, 1), (3, 3), (11, 1)]),
    (33, 249, [(3, 2), (73, 1)]),
    (11, 139, [(2, 3), (5, 1), (17, 1)]),
    (36, 196, [(2, 4), (41, 1)]),
    (23, 155, [(2, 1), (5, 1), (67, 1)]),
    (8, 155, [(2, 1), (7, 3)]),
    (5, 93, [(2, 1), (3, 1), (5, 1), (23, 1)]),
    (46, 166, [(2, 1), (5, 2), (13, 1)]),
    (31, 139, [(2, 1), (3, 2), (37, 1)]),
    (16, 166, [(2, 1), (11, 1), (31, 1)]),
    (149, 249, [(2, 1), (5, 2), (11, 1)]),
    (106, 196, [(2, 1), (3, 3), (11, 1)]),
    (47, 155, [(2, 1), (3, 1), (109, 1)]),
    (60, 166, [(2, 1), (3, 1), (107, 1)]),
    (99, 249, [(2, 2), (151, 1)])
  ]

private theorem rowSlice13_ok : checkRows 654 rowSlice13 = true := rfl

private theorem rowSlice13_len : rowSlice13.length = 50 := rfl

private def rowSlice14 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (34, 166, [(2, 1), (5, 1), (67, 1)]),
    (27, 139, [(2, 1), (3, 1), (113, 1)]),
    (58, 166, [(2, 3), (3, 4)]),
    (27, 155, [(2, 3), (5, 1), (17, 1)]),
    (64, 196, [(2, 2), (7, 1), (23, 1)]),
    (11, 185, [(2, 1), (349, 1)]),
    (6, 166, [(2, 6), (11, 1)]),
    (163, 299, [(2, 2), (137, 1)]),
    (58, 166, [(2, 1), (3, 1), (109, 1)]),
    (47, 155, [(2, 1), (3, 2), (37, 1)]),
    (508, 559, [(2, 1), (103, 1)]),
    (31, 139, [(2, 2), (3, 2), (19, 1)]),
    (24, 196, [(2, 2), (173, 1)]),
    (35, 185, [(2, 1), (11, 1), (31, 1)]),
    (38, 166, [(2, 3), (5, 1), (17, 1)]),
    (19, 139, [(2, 2), (5, 2), (7, 1)]),
    (22, 196, [(2, 1), (349, 1)]),
    (43, 155, [(2, 1), (3, 1), (113, 1)]),
    (89, 299, [(3, 1), (211, 1)]),
    (27, 139, [(2, 3), (3, 1), (29, 1)]),
    (58, 166, [(2, 1), (3, 2), (37, 1)]),
    (15, 155, [(2, 1), (5, 1), (71, 1)]),
    (20, 196, [(2, 1), (353, 1)]),
    (159, 299, [(2, 3), (71, 1)]),
    (46, 196, [(2, 1), (11, 1), (31, 1)]),
    (5, 185, [(2, 2), (181, 1)]),
    (316, 382, [(2, 1), (3, 2), (23, 1)]),
    (23, 139, [(2, 2), (3, 1), (59, 1)]),
    (54, 166, [(2, 1), (3, 1), (113, 1)]),
    (31, 139, [(2, 1), (3, 3), (13, 1)]),
    (18, 196, [(2, 2), (179, 1)]),
    (35, 155, [(2, 2), (5, 2), (7, 1)]),
    (26, 166, [(2, 1), (5, 1), (71, 1)]),
    (57, 185, [(2, 3), (5, 1), (17, 1)]),
    (135, 333, [(3, 2), (67, 1)]),
    (11, 155, [(2, 3), (7, 1), (13, 1)]),
    (16, 196, [(2, 2), (181, 1)]),
    (51, 139, [(2, 1), (3, 1), (5, 1), (23, 1)]),
    (58, 166, [(2, 2), (3, 2), (19, 1)]),
    (77, 185, [(2, 1), (3, 2), (37, 1)]),
    (69, 249, [(3, 3), (5, 2)]),
    (9, 185, [(2, 5), (23, 1)]),
    (46, 166, [(2, 2), (5, 2), (7, 1)]),
    (39, 155, [(2, 2), (3, 1), (59, 1)]),
    (68, 196, [(2, 3), (5, 1), (17, 1)]),
    (47, 155, [(2, 1), (3, 3), (13, 1)]),
    (22, 166, [(2, 3), (7, 1), (13, 1)]),
    (19, 139, [(2, 2), (3, 1), (61, 1)]),
    (10, 166, [(2, 1), (7, 1), (53, 1)]),
    (1, 185, [(2, 4), (47, 1)])
  ]

private theorem rowSlice14_ok : checkRows 704 rowSlice14 = true := rfl

private theorem rowSlice14_len : rowSlice14.length = 50 := rfl

private def rowSlice15 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (6, 166, [(2, 2), (11, 1), (17, 1)]),
    (29, 139, [(2, 1), (3, 1), (11, 2)]),
    (10, 196, [(2, 1), (373, 1)]),
    (19, 139, [(2, 1), (3, 2), (41, 1)]),
    (50, 166, [(2, 2), (3, 1), (59, 1)]),
    (229, 333, [(2, 1), (5, 1), (53, 1)]),
    (58, 166, [(2, 1), (3, 3), (13, 1)]),
    (77, 185, [(2, 2), (3, 2), (19, 1)]),
    (22, 166, [(2, 2), (5, 1), (37, 1)]),
    (19, 139, [(2, 3), (3, 1), (31, 1)]),
    (12, 196, [(2, 4), (47, 1)]),
    (65, 185, [(2, 2), (5, 2), (7, 1)]),
    (56, 196, [(2, 1), (5, 1), (71, 1)]),
    (35, 155, [(2, 2), (3, 1), (61, 1)]),
    (78, 166, [(2, 1), (3, 1), (5, 1), (23, 1)]),
    (41, 185, [(2, 3), (7, 1), (13, 1)]),
    (6, 196, [(2, 2), (191, 1)]),
    (11, 155, [(2, 3), (5, 1), (19, 1)]),
    (88, 196, [(2, 2), (3, 2), (19, 1)]),
    (35, 155, [(2, 1), (3, 2), (41, 1)]),
    (33, 249, [(3, 1), (13, 1), (19, 1)]),
    (13, 139, [(2, 1), (3, 1), (127, 1)]),
    (4, 196, [(2, 2), (193, 1)]),
    (69, 185, [(2, 2), (3, 1), (59, 1)]),
    (46, 166, [(2, 2), (3, 1), (61, 1)]),
    (11, 139, [(2, 8), (3, 1)]),
    (2, 196, [(2, 1), (389, 1)]),
    (41, 185, [(2, 2), (5, 1), (37, 1)]),
    (22, 166, [(2, 3), (5, 1), (19, 1)]),
    (233, 333, [(2, 1), (5, 2), (11, 1)]),
    (46, 166, [(2, 1), (3, 2), (41, 1)]),
    (73, 249, [(2, 3), (89, 1)]),
    (248, 382, [(2, 1), (269, 1)]),
    (13, 139, [(2, 1), (3, 2), (43, 1)]),
    (80, 196, [(2, 2), (3, 1), (59, 1)]),
    (19, 139, [(2, 1), (5, 1), (7, 1), (11, 1)]),
    (46, 166, [(2, 3), (3, 1), (31, 1)]),
    (29, 155, [(2, 1), (3, 1), (127, 1)]),
    (52, 196, [(2, 2), (5, 1), (37, 1)]),
    (69, 249, [(2, 2), (181, 1)]),
    (119, 299, [(3, 3), (5, 2)]),
    (9, 139, [(2, 1), (3, 1), (131, 1)]),
    (134, 299, [(2, 1), (331, 1)]),
    (65, 185, [(2, 2), (3, 1), (61, 1)]),
    (108, 196, [(2, 1), (3, 1), (5, 1), (23, 1)]),
    (135, 299, [(2, 3), (83, 1)]),
    (10, 166, [(2, 1), (5, 1), (79, 1)]),
    (17, 185, [(2, 4), (7, 2)]),
    (40, 166, [(2, 1), (3, 1), (127, 1)]),
    (29, 155, [(2, 1), (3, 2), (43, 1)])
  ]

private theorem rowSlice15_ok : checkRows 754 rowSlice15 = true := rfl

private theorem rowSlice15_len : rowSlice15.length = 50 := rfl

private def rowSlice16 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (141, 333, [(3, 1), (13, 1), (17, 1)]),
    (35, 155, [(2, 1), (5, 1), (7, 1), (11, 1)]),
    (6, 166, [(2, 5), (5, 2)]),
    (141, 249, [(2, 1), (3, 2), (37, 1)]),
    (76, 196, [(2, 2), (3, 1), (61, 1)]),
    (65, 185, [(2, 3), (3, 1), (31, 1)]),
    (33, 249, [(3, 1), (7, 1), (37, 1)]),
    (7, 139, [(2, 2), (3, 1), (67, 1)]),
    (28, 196, [(2, 4), (7, 2)]),
    (237, 333, [(2, 6), (3, 2)]),
    (40, 166, [(2, 1), (3, 2), (43, 1)]),
    (137, 249, [(2, 1), (3, 1), (113, 1)]),
    (46, 166, [(2, 1), (5, 1), (7, 1), (11, 1)]),
    (65, 249, [(2, 4), (47, 1)]),
    (60, 249, [(2, 1), (379, 1)]),
    (5, 185, [(2, 1), (11, 1), (37, 1)]),
    (76, 196, [(2, 3), (3, 1), (31, 1)]),
    (59, 185, [(2, 1), (3, 1), (127, 1)]),
    (36, 166, [(2, 1), (3, 1), (131, 1)]),
    (43, 139, [(2, 2), (3, 1), (5, 1), (13, 1)]),
    (58, 249, [(2, 1), (383, 1)]),
    (3, 139, [(2, 1), (3, 1), (137, 1)]),
    (6, 166, [(2, 2), (5, 1), (41, 1)]),
    (11, 139, [(2, 4), (3, 1), (17, 1)]),
    (153, 333, [(3, 3), (5, 2)]),
    (31, 139, [(2, 1), (3, 1), (7, 1), (19, 1)]),
    (16, 196, [(2, 1), (11, 1), (37, 1)]),
    (149, 299, [(2, 1), (11, 1), (31, 1)]),
    (2, 166, [(2, 1), (5, 1), (83, 1)]),
    (59, 185, [(2, 1), (3, 2), (43, 1)]),
    (87, 333, [(3, 2), (83, 1)]),
    (1, 139, [(2, 1), (3, 1), (139, 1)]),
    (4, 196, [(2, 6), (13, 1)]),
    (11, 185, [(2, 1), (7, 1), (59, 1)]),
    (34, 166, [(2, 2), (3, 1), (67, 1)]),
    (59, 155, [(2, 2), (3, 1), (5, 1), (13, 1)]),
    (28, 196, [(2, 2), (7, 1), (29, 1)]),
    (31, 139, [(2, 1), (3, 4), (5, 1)]),
    (29, 299, [(3, 1), (271, 1)]),
    (27, 155, [(2, 4), (3, 1), (17, 1)]),
    (70, 196, [(2, 1), (3, 2), (43, 1)]),
    (47, 155, [(2, 1), (3, 1), (7, 1), (19, 1)]),
    (76, 196, [(2, 1), (5, 1), (7, 1), (11, 1)]),
    (1, 139, [(2, 1), (3, 2), (47, 1)]),
    (22, 196, [(2, 1), (7, 1), (59, 1)]),
    (231, 333, [(2, 1), (3, 1), (103, 1)]),
    (70, 166, [(2, 2), (3, 1), (5, 1), (13, 1)]),
    (17, 155, [(2, 1), (3, 1), (139, 1)]),
    (30, 166, [(2, 1), (3, 1), (137, 1)]),
    (161, 333, [(2, 2), (173, 1)])
  ]

private theorem rowSlice16_ok : checkRows 804 rowSlice16 = true := rfl

private theorem rowSlice16_len : rowSlice16.length = 50 := rfl

private def rowSlice17 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (38, 166, [(2, 4), (3, 1), (17, 1)]),
    (73, 249, [(2, 1), (17, 1), (23, 1)]),
    (6, 166, [(2, 1), (5, 2), (17, 1)]),
    (47, 155, [(2, 1), (3, 4), (5, 1)]),
    (117, 333, [(3, 1), (13, 1), (19, 1)]),
    (5, 185, [(2, 1), (7, 1), (61, 1)]),
    (83, 299, [(3, 1), (7, 1), (37, 1)]),
    (129, 249, [(2, 2), (3, 1), (61, 1)]),
    (28, 166, [(2, 1), (3, 1), (139, 1)]),
    (17, 155, [(2, 1), (3, 2), (47, 1)]),
    (81, 333, [(3, 3), (29, 1)]),
    (81, 249, [(2, 4), (7, 2)]),
    (17, 299, [(3, 1), (283, 1)]),
    (15, 155, [(2, 2), (3, 1), (71, 1)]),
    (58, 166, [(2, 1), (3, 4), (5, 1)]),
    (89, 185, [(2, 2), (3, 1), (5, 1), (13, 1)]),
    (16, 196, [(2, 1), (7, 1), (61, 1)]),
    (49, 185, [(2, 1), (3, 1), (137, 1)]),
    (107, 299, [(3, 2), (5, 1), (17, 1)]),
    (5, 185, [(2, 2), (7, 1), (31, 1)]),
    (28, 166, [(2, 1), (3, 2), (47, 1)]),
    (11, 155, [(2, 5), (3, 3)]),
    (63, 333, [(3, 1), (271, 1)]),
    (19, 139, [(2, 1), (3, 1), (11, 1), (13, 1)]),
    (26, 166, [(2, 2), (3, 1), (71, 1)]),
    (107, 299, [(2, 2), (193, 1)]),
    (100, 196, [(2, 2), (3, 1), (5, 1), (13, 1)]),
    (47, 185, [(2, 1), (3, 1), (139, 1)]),
    (60, 196, [(2, 1), (3, 1), (137, 1)]),
    (43, 139, [(2, 3), (3, 1), (5, 1), (7, 1)]),
    (16, 196, [(2, 2), (7, 1), (31, 1)]),
    (123, 249, [(2, 1), (3, 1), (127, 1)]),
    (6, 166, [(2, 4), (5, 1), (11, 1)]),
    (11, 155, [(2, 2), (3, 1), (73, 1)]),
    (4, 196, [(2, 2), (13, 1), (17, 1)]),
    (41, 249, [(2, 4), (53, 1)]),
    (229, 559, [(661, 1)]),
    (103, 299, [(2, 2), (197, 1)]),
    (58, 196, [(2, 1), (3, 1), (139, 1)]),
    (35, 155, [(2, 1), (3, 1), (11, 1), (13, 1)]),
    (27, 299, [(3, 1), (17, 2)]),
    (13, 139, [(2, 1), (3, 2), (7, 2)]),
    (34, 249, [(2, 1), (431, 1)]),
    (27, 139, [(2, 1), (3, 1), (5, 1), (29, 1)]),
    (22, 166, [(2, 2), (3, 1), (73, 1)]),
    (11, 155, [(2, 3), (3, 1), (37, 1)]),
    (4, 196, [(2, 7), (7, 1)]),
    (7, 155, [(2, 1), (3, 1), (149, 1)]),
    (17, 249, [(3, 1), (5, 1), (59, 1)]),
    (193, 333, [(2, 1), (5, 1), (71, 1)])
  ]

private theorem rowSlice17_ok : checkRows 854 rowSlice17 = true := rfl

private theorem rowSlice17_len : rowSlice17.length = 50 := rfl

private def rowSlice18 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (46, 166, [(2, 1), (3, 1), (11, 1), (13, 1)]),
    (25, 185, [(2, 4), (5, 1), (11, 1)]),
    (141, 333, [(3, 2), (5, 1), (17, 1)]),
    (99, 299, [(2, 3), (101, 1)]),
    (56, 196, [(2, 2), (3, 1), (71, 1)]),
    (89, 249, [(2, 2), (5, 1), (41, 1)]),
    (22, 166, [(2, 3), (3, 1), (37, 1)]),
    (5, 155, [(2, 1), (3, 1), (151, 1)]),
    (18, 166, [(2, 1), (3, 1), (149, 1)]),
    (43, 155, [(2, 1), (3, 1), (5, 1), (29, 1)]),
    (28, 249, [(2, 1), (443, 1)]),
    (85, 249, [(2, 1), (5, 1), (83, 1)]),
    (36, 196, [(2, 4), (5, 1), (11, 1)]),
    (41, 185, [(2, 2), (3, 1), (73, 1)]),
    (45, 333, [(3, 2), (97, 1)]),
    (19, 139, [(2, 2), (3, 2), (5, 2)]),
    (29, 299, [(3, 4), (11, 1)]),
    (11, 155, [(2, 1), (5, 1), (7, 1), (13, 1)]),
    (16, 166, [(2, 1), (3, 1), (151, 1)]),
    (11, 155, [(2, 4), (3, 1), (19, 1)]),
    (54, 166, [(2, 1), (3, 1), (5, 1), (29, 1)]),
    (51, 249, [(2, 1), (19, 1), (23, 1)]),
    (202, 382, [(2, 2), (181, 1)]),
    (225, 333, [(2, 1), (3, 3), (13, 1)]),
    (52, 196, [(2, 2), (3, 1), (73, 1)]),
    (11, 155, [(2, 1), (3, 3), (17, 1)]),
    (259, 559, [(11, 1), (61, 1)]),
    (37, 185, [(2, 1), (3, 1), (149, 1)]),
    (22, 166, [(2, 1), (5, 1), (7, 1), (13, 1)]),
    (153, 249, [(2, 2), (3, 1), (5, 1), (13, 1)]),
    (22, 166, [(2, 4), (3, 1), (19, 1)]),
    (35, 155, [(2, 2), (3, 2), (5, 2)]),
    (117, 333, [(3, 2), (7, 1), (13, 1)]),
    (21, 249, [(2, 2), (229, 1)]),
    (83, 299, [(3, 2), (5, 1), (19, 1)]),
    (89, 249, [(2, 1), (5, 2), (17, 1)]),
    (22, 166, [(2, 1), (3, 3), (17, 1)]),
    (1, 185, [(2, 2), (5, 1), (47, 1)]),
    (48, 196, [(2, 1), (3, 1), (149, 1)]),
    (19, 139, [(2, 2), (3, 1), (7, 1), (11, 1)]),
    (18, 249, [(2, 1), (463, 1)]),
    (111, 249, [(2, 1), (3, 1), (139, 1)]),
    (46, 166, [(2, 2), (3, 2), (5, 2)]),
    (11, 155, [(2, 3), (3, 2), (13, 1)]),
    (13, 333, [(5, 1), (11, 1), (17, 1)]),
    (19, 139, [(2, 1), (3, 1), (5, 1), (31, 1)]),
    (16, 249, [(2, 1), (467, 1)]),
    (41, 185, [(2, 1), (5, 1), (7, 1), (13, 1)]),
    (10, 166, [(2, 1), (3, 1), (157, 1)]),
    (41, 185, [(2, 4), (3, 1), (19, 1)])
  ]

private theorem rowSlice18_ok : checkRows 904 rowSlice18 = true := rfl

private theorem rowSlice18_len : rowSlice18.length = 50 := rfl

private def rowSlice19 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (84, 196, [(2, 1), (3, 1), (5, 1), (29, 1)]),
    (5, 185, [(2, 1), (5, 2), (19, 1)]),
    (4, 196, [(2, 3), (7, 1), (17, 1)]),
    (111, 249, [(2, 1), (3, 2), (47, 1)]),
    (10, 166, [(2, 2), (3, 1), (79, 1)]),
    (35, 155, [(2, 2), (3, 1), (7, 1), (11, 1)]),
    (21, 333, [(3, 1), (313, 1)]),
    (17, 249, [(2, 4), (59, 1)]),
    (52, 196, [(2, 1), (5, 1), (7, 1), (13, 1)]),
    (73, 249, [(2, 1), (5, 1), (89, 1)]),
    (10, 166, [(2, 1), (3, 2), (53, 1)]),
    (35, 155, [(2, 1), (3, 1), (5, 1), (31, 1)]),
    (16, 196, [(2, 1), (5, 2), (19, 1)]),
    (11, 249, [(2, 2), (239, 1)]),
    (10, 249, [(2, 1), (479, 1)]),
    (89, 249, [(2, 4), (5, 1), (11, 1)]),
    (46, 166, [(2, 2), (3, 1), (7, 1), (11, 1)]),
    (11, 139, [(2, 6), (3, 1), (5, 1)]),
    (117, 333, [(3, 2), (5, 1), (19, 1)]),
    (7, 139, [(2, 1), (3, 1), (7, 1), (23, 1)]),
    (4, 196, [(2, 1), (5, 1), (97, 1)]),
    (101, 299, [(2, 1), (19, 1), (23, 1)]),
    (4, 166, [(2, 2), (3, 5)]),
    (29, 185, [(2, 2), (3, 1), (79, 1)]),
    (33, 249, [(3, 3), (5, 1), (7, 1)]),
    (75, 299, [(2, 3), (113, 1)]),
    (6, 249, [(2, 1), (487, 1)]),
    (105, 249, [(2, 2), (3, 1), (73, 1)]),
    (4, 166, [(2, 1), (3, 1), (163, 1)]),
    (29, 185, [(2, 1), (3, 2), (53, 1)]),
    (9, 249, [(3, 1), (5, 2), (13, 1)]),
    (9, 249, [(2, 4), (61, 1)]),
    (4, 249, [(2, 1), (491, 1)]),
    (27, 155, [(2, 6), (3, 1), (5, 1)]),
    (40, 196, [(2, 2), (3, 1), (79, 1)]),
    (23, 155, [(2, 1), (3, 1), (7, 1), (23, 1)]),
    (6, 166, [(2, 3), (3, 1), (41, 1)]),
    (69, 299, [(2, 1), (461, 1)]),
    (114, 333, [(2, 1), (439, 1)]),
    (73, 249, [(2, 3), (5, 1), (23, 1)]),
    (40, 196, [(2, 1), (3, 2), (53, 1)]),
    (23, 185, [(2, 2), (3, 5)]),
    (3, 333, [(3, 1), (331, 1)]),
    (17, 185, [(2, 2), (5, 1), (7, 2)]),
    (2, 166, [(2, 2), (3, 1), (83, 1)]),
    (67, 299, [(2, 2), (233, 1)]),
    (34, 166, [(2, 1), (3, 1), (7, 1), (23, 1)])
  ]

private theorem rowSlice19_ok : checkRows 954 rowSlice19 = true := rfl

private theorem rowSlice19_len : rowSlice19.length = 47 := rfl

end OMA.Proof_oeis_a236439_R1_H1

open OMA.Proof_oeis_a236439_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a236439_R1.H1 := by
  intro n hn3 hn1000
  by_cases h_0_19 : n < 504
  ·
    by_cases h_0_9 : n < 254
    ·
      by_cases h_0_4 : n < 154
      ·
        by_cases h_0_2 : n < 104
        ·
          by_cases h_0_1 : n < 54
          ·
            exact checkRows_sound 4 rowSlice0 rowSlice0_ok n (by omega) (by rw [rowSlice0_len]; omega)
          ·
            exact checkRows_sound 54 rowSlice1 rowSlice1_ok n (by omega) (by rw [rowSlice1_len]; omega)
        ·
          exact checkRows_sound 104 rowSlice2 rowSlice2_ok n (by omega) (by rw [rowSlice2_len]; omega)
      ·
        by_cases h_3_4 : n < 204
        ·
          exact checkRows_sound 154 rowSlice3 rowSlice3_ok n (by omega) (by rw [rowSlice3_len]; omega)
        ·
          exact checkRows_sound 204 rowSlice4 rowSlice4_ok n (by omega) (by rw [rowSlice4_len]; omega)
    ·
      by_cases h_5_9 : n < 404
      ·
        by_cases h_5_7 : n < 354
        ·
          by_cases h_5_6 : n < 304
          ·
            exact checkRows_sound 254 rowSlice5 rowSlice5_ok n (by omega) (by rw [rowSlice5_len]; omega)
          ·
            exact checkRows_sound 304 rowSlice6 rowSlice6_ok n (by omega) (by rw [rowSlice6_len]; omega)
        ·
          exact checkRows_sound 354 rowSlice7 rowSlice7_ok n (by omega) (by rw [rowSlice7_len]; omega)
      ·
        by_cases h_8_9 : n < 454
        ·
          exact checkRows_sound 404 rowSlice8 rowSlice8_ok n (by omega) (by rw [rowSlice8_len]; omega)
        ·
          exact checkRows_sound 454 rowSlice9 rowSlice9_ok n (by omega) (by rw [rowSlice9_len]; omega)
  ·
    by_cases h_10_19 : n < 754
    ·
      by_cases h_10_14 : n < 654
      ·
        by_cases h_10_12 : n < 604
        ·
          by_cases h_10_11 : n < 554
          ·
            exact checkRows_sound 504 rowSlice10 rowSlice10_ok n (by omega) (by rw [rowSlice10_len]; omega)
          ·
            exact checkRows_sound 554 rowSlice11 rowSlice11_ok n (by omega) (by rw [rowSlice11_len]; omega)
        ·
          exact checkRows_sound 604 rowSlice12 rowSlice12_ok n (by omega) (by rw [rowSlice12_len]; omega)
      ·
        by_cases h_13_14 : n < 704
        ·
          exact checkRows_sound 654 rowSlice13 rowSlice13_ok n (by omega) (by rw [rowSlice13_len]; omega)
        ·
          exact checkRows_sound 704 rowSlice14 rowSlice14_ok n (by omega) (by rw [rowSlice14_len]; omega)
    ·
      by_cases h_15_19 : n < 904
      ·
        by_cases h_15_17 : n < 854
        ·
          by_cases h_15_16 : n < 804
          ·
            exact checkRows_sound 754 rowSlice15 rowSlice15_ok n (by omega) (by rw [rowSlice15_len]; omega)
          ·
            exact checkRows_sound 804 rowSlice16 rowSlice16_ok n (by omega) (by rw [rowSlice16_len]; omega)
        ·
          exact checkRows_sound 854 rowSlice17 rowSlice17_ok n (by omega) (by rw [rowSlice17_len]; omega)
      ·
        by_cases h_18_19 : n < 954
        ·
          exact checkRows_sound 904 rowSlice18 rowSlice18_ok n (by omega) (by rw [rowSlice18_len]; omega)
        ·
          exact checkRows_sound 954 rowSlice19 rowSlice19_ok n (by omega) (by rw [rowSlice19_len]; omega)
