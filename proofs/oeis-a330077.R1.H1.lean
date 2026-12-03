import OMAReductions.R_oeis_a330077_R1

/-!
# Proof of `oeis-a330077.R1.H1`

Proves `∀ n : ℕ, 5040 < n → n ≤ 20000 → H n < (n.divisors.card : ℚ)` using an exact
integer majorant (`Q = 4096`) with certified complete divisor enumeration:
1. Single-pair bound: for `g = e - d > 0`, `1 / (g : ℚ) ≤ (ceilDiv g : ℚ) / 4096` where
   `ceilDiv g = (4095 + g) / g`.
2. Large prime factor case (`q > 139`, hence `q ≥ 149` and `m = n / q ≤ 134`):
   uniformly bounds `H (m * q) ≤ H m * (1 + 1 / qmin m) + d(m)^2 / (qmin m - m) < 2 * d(m)`
   over all `1 ≤ m ≤ 134`, discharging all `10,168` non-`139`-smooth integers in `(5040, 20000]`.
3. `139`-smooth case (`4,792` integers in `(5040, 20000]`):
   generates every `139`-smooth integer together with its strictly sorted complete divisor list
   via prime-power branching (`checkSmooth` / `checkPowers` / `mergeSorted`), and certifies
   each leaf using a dynamic gap-cutoff upper bound `rowBound 64` with full `Q = 4096` fallback
   `rowBound 20001`.

## Attribution
- Conjecture: Paul Erdős and Jean-Louis Nicolas; OEIS A330077 (Amiram Eldar, `https://oeis.org/A330077`).
- Formal statement `oeis-a330077`: `@JeremyDevs`.
- Parent reduction `oeis-a330077.R1` (which notes a float64 scan up to `n = 30000` in `kit/search/b30.py`,
  distinguished from the exact integer kernel certificate proved here): `@goldjoshua81-dev`.
- Step formalization `oeis-a330077.R1.H1`: `@bdolan02`.
-/

namespace OEIS_A330077_H1

open OMA.S_oeis_a330077

/-! ### Part 1: Computable integer bounds, structural merge, and divisor generators -/

private def ceilDiv (g : ℕ) : ℕ := (4095 + g) / g

private def tailBound (G d : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: es =>
    let g := e - d
    if Nat.blt g G then ceilDiv g + tailBound G d es
    else (es.length + 1) * ceilDiv g

private def rowBound (G : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => tailBound G d ds + rowBound G ds

private def checkRow (ds : List ℕ) : Bool :=
  Nat.blt (rowBound 64 ds) (4096 * ds.length) ||
    Nat.blt (rowBound 20001 ds) (4096 * ds.length)

private def mergeAux (x : ℕ) (mergeXs : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => x :: mergeXs []
  | y :: ys =>
    if Nat.blt x y then x :: mergeXs (y :: ys)
    else y :: mergeAux x mergeXs ys

private def mergeSorted : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => mergeAux x (mergeSorted xs) ys

private def checkPowers (p : ℕ) (go : ℕ → List ℕ → Bool) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, curN, scaledDs, accDs =>
    let nextAcc := mergeSorted accDs scaledDs
    go curN nextAcc &&
      if Nat.blt 20000 (curN * p) then true
      else checkPowers p go fuel (curN * p) (scaledDs.map (· * p)) nextAcc

private def checkSmooth : List ℕ → ℕ → List ℕ → Bool
  | [], n, ds => if Nat.blt 5040 n then checkRow ds else true
  | p :: ps, n, ds =>
    if Nat.blt 20000 (n * p) then
      if Nat.blt 5040 n then checkRow ds else true
    else
      checkPowers p (checkSmooth ps) 15 n ds []

private def divsAcc (n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | d + 1, acc => divsAcc n d (if n % (d + 1) = 0 then (d + 1) :: acc else acc)

private def divsOf (n : ℕ) : List ℕ := divsAcc n n []

private def qmin (m : ℕ) : ℕ := max 149 (5040 / m + 1)

private def checkLargeQ (m : ℕ) : Bool :=
  let ds := divsOf m
  let k := ds.length
  let S := rowBound 20001 ds
  let q := qmin m
  Nat.blt (S * (q + 1) * (q - m) + 4096 * q * (k * k))
          (2 * k * 4096 * q * (q - m))

private def primes5to139 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def pow2Divs : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => pow2Divs e ++ [2 ^ (e + 1)]

private def mulPowSorted (p : ℕ) : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | f + 1, ds => mergeSorted (mulPowSorted p f ds) (ds.map (· * p ^ (f + 1)))

private def checkEF (e f : ℕ) : Bool :=
  let base := 2 ^ e * 3 ^ f
  if Nat.blt 20000 base then true
  else checkSmooth primes5to139 base (mulPowSorted 3 f (pow2Divs e))

private def isSmallPrime (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 ||
    (Nat.blt 1 p && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0)

/-! ### Part 2: Finite kernel checks (n=7560, m=1..134, primes, and balanced (e, f) smooth chunks) -/

private theorem check_7560_slack :
    let ds := mulPowSorted 7 1 (mulPowSorted 5 1 (mulPowSorted 3 3 (pow2Divs 3)))
    rowBound 20001 ds = 261279 ∧
    4096 * ds.length - rowBound 20001 ds = 865 := by
  decide

private theorem check_largeQ_all :
    (List.range 134).all (fun i => checkLargeQ (i + 1)) = true := by
  decide

private theorem primes5to139_prime : ∀ p ∈ primes5to139, p.Prime := by
  intro p hp
  simp only [primes5to139, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem primes5to139_sorted : primes5to139.Pairwise (· < ·) := by
  decide

private theorem primes5to139_gt3 : ∀ p ∈ primes5to139, 3 < p := by
  decide

private theorem smallPrime_check :
    (List.range 140).all (fun p => !isSmallPrime p || p == 2 || p == 3 || primes5to139.contains p) =
      true := by
  decide

private theorem prime_le_139_mem :
    ∀ p ∈ Finset.range 140, p.Prime → p ≠ 2 → p ≠ 3 → p ∈ primes5to139 := by
  intro p hp hprime h2 h3
  have hp140 : p < 140 := Finset.mem_range.mp hp
  have hsp : isSmallPrime p = true := by
    unfold isSmallPrime
    by_cases h5 : p = 5
    · subst h5; decide
    · by_cases h7 : p = 7
      · subst h7; decide
      · by_cases h11 : p = 11
        · subst h11; decide
        · have hnd : ∀ q : ℕ, q.Prime → q ≠ p → p % q ≠ 0 := fun q hq hqp hmod =>
            hqp ((Nat.prime_dvd_prime_iff_eq hq hprime).mp (Nat.dvd_of_mod_eq_zero hmod))
          have hm2 : p % 2 ≠ 0 := hnd 2 (by norm_num) (Ne.symm h2)
          have hm3 : p % 3 ≠ 0 := hnd 3 (by norm_num) (Ne.symm h3)
          have hm5 : p % 5 ≠ 0 := hnd 5 (by norm_num) (Ne.symm h5)
          have hm7 : p % 7 ≠ 0 := hnd 7 (by norm_num) (Ne.symm h7)
          have hm11 : p % 11 ≠ 0 := hnd 11 (by norm_num) (Ne.symm h11)
          have h1lt : 1 < p := hprime.one_lt
          simp [Nat.blt_eq.mpr h1lt, hm3, hm5, hm7, hm11]
          omega
  have hall := List.all_eq_true.mp smallPrime_check p (List.mem_range.mpr hp140)
  simp only [hsp, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hall
  rcases hall with (rfl | rfl) | hcont
  · exact absurd rfl h2
  · exact absurd rfl h3
  · simpa using hcont

private theorem no_prime_140_to_148 :
    ∀ q ∈ Finset.Icc 140 148, ¬ q.Prime := by
  intro q hq
  have h1 := (Finset.mem_Icc.mp hq).1
  have h2 := (Finset.mem_Icc.mp hq).2
  rcases (by omega : q = 140 ∨ q = 141 ∨ q = 142 ∨ q = 143 ∨ q = 144 ∨ q = 145 ∨ q = 146 ∨
    q = 147 ∨ q = 148) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

-- Individual chunks for larger (e, f) cells (each ≤ 31.2k pair ops)
private theorem chk_0_0 : checkEF 0 0 = true := by decide
private theorem chk_0_1 : checkEF 0 1 = true := by decide
private theorem chk_0_rest : (List.range 8).all (fun i => checkEF 0 (i + 2)) = true := by decide

private theorem chk_1_0 : checkEF 1 0 = true := by decide
private theorem chk_1_1 : checkEF 1 1 = true := by decide
private theorem chk_1_2 : checkEF 1 2 = true := by decide
private theorem chk_1_rest : (List.range 7).all (fun i => checkEF 1 (i + 3)) = true := by decide

private theorem chk_2_0 : checkEF 2 0 = true := by decide
private theorem chk_2_1 : checkEF 2 1 = true := by decide
private theorem chk_2_2 : checkEF 2 2 = true := by decide
private theorem chk_2_rest : (List.range 7).all (fun i => checkEF 2 (i + 3)) = true := by decide

private theorem chk_3_0 : checkEF 3 0 = true := by decide
private theorem chk_3_1 : checkEF 3 1 = true := by decide
private theorem chk_3_2 : checkEF 3 2 = true := by decide
private theorem chk_3_rest : (List.range 7).all (fun i => checkEF 3 (i + 3)) = true := by decide

private theorem chk_4_0 : checkEF 4 0 = true := by decide
private theorem chk_4_1 : checkEF 4 1 = true := by decide
private theorem chk_4_2 : checkEF 4 2 = true := by decide
private theorem chk_4_rest : (List.range 7).all (fun i => checkEF 4 (i + 3)) = true := by decide

private theorem chk_5_01 : checkEF 5 0 = true ∧ checkEF 5 1 = true := by decide
private theorem chk_5_2 : checkEF 5 2 = true := by decide
private theorem chk_5_rest : (List.range 7).all (fun i => checkEF 5 (i + 3)) = true := by decide

private theorem chk_6_all : (List.range 10).all (fun f => checkEF 6 f) = true := by decide
private theorem chk_7_to_14 :
    (List.range 8).all (fun i => (List.range 10).all (fun f => checkEF (i + 7) f)) = true := by
  decide

private lemma checkEF_all (e f : ℕ) (he : e ≤ 14) (hf : f ≤ 9) : checkEF e f = true := by
  have h0 : ∀ f ≤ 9, checkEF 0 f = true := fun f hf => by
    match f with
    | 0 => exact chk_0_0
    | 1 => exact chk_0_1
    | f + 2 => exact List.all_eq_true.mp chk_0_rest f (List.mem_range.mpr (by omega))
  have h1 : ∀ f ≤ 9, checkEF 1 f = true := fun f hf => by
    match f with
    | 0 => exact chk_1_0
    | 1 => exact chk_1_1
    | 2 => exact chk_1_2
    | f + 3 => exact List.all_eq_true.mp chk_1_rest f (List.mem_range.mpr (by omega))
  have h2 : ∀ f ≤ 9, checkEF 2 f = true := fun f hf => by
    match f with
    | 0 => exact chk_2_0
    | 1 => exact chk_2_1
    | 2 => exact chk_2_2
    | f + 3 => exact List.all_eq_true.mp chk_2_rest f (List.mem_range.mpr (by omega))
  have h3 : ∀ f ≤ 9, checkEF 3 f = true := fun f hf => by
    match f with
    | 0 => exact chk_3_0
    | 1 => exact chk_3_1
    | 2 => exact chk_3_2
    | f + 3 => exact List.all_eq_true.mp chk_3_rest f (List.mem_range.mpr (by omega))
  have h4 : ∀ f ≤ 9, checkEF 4 f = true := fun f hf => by
    match f with
    | 0 => exact chk_4_0
    | 1 => exact chk_4_1
    | 2 => exact chk_4_2
    | f + 3 => exact List.all_eq_true.mp chk_4_rest f (List.mem_range.mpr (by omega))
  have h5 : ∀ f ≤ 9, checkEF 5 f = true := fun f hf => by
    match f with
    | 0 => exact chk_5_01.1
    | 1 => exact chk_5_01.2
    | 2 => exact chk_5_2
    | f + 3 => exact List.all_eq_true.mp chk_5_rest f (List.mem_range.mpr (by omega))
  match e with
  | 0 => exact h0 f hf
  | 1 => exact h1 f hf
  | 2 => exact h2 f hf
  | 3 => exact h3 f hf
  | 4 => exact h4 f hf
  | 5 => exact h5 f hf
  | 6 => exact List.all_eq_true.mp chk_6_all f (List.mem_range.mpr (by omega))
  | e + 7 =>
    have hrow := List.all_eq_true.mp chk_7_to_14 e (List.mem_range.mpr (by omega))
    exact List.all_eq_true.mp hrow f (List.mem_range.mpr (by omega))

/-! ### Part 3: Single-pair bound and row-bound soundness -/

private lemma inv_le_ceilDiv {g : ℕ} (hg : 0 < g) :
    (1 : ℚ) / (g : ℚ) ≤ (ceilDiv g : ℚ) / 4096 := by
  have hmul : 4096 ≤ g * ceilDiv g := by
    have hdiv := Nat.div_add_mod (4095 + g) g
    have hmod := Nat.mod_lt (4095 + g) hg
    dsimp only [ceilDiv]
    omega
  have hmulQ : (4096 : ℚ) ≤ (g : ℚ) * (ceilDiv g : ℚ) := by exact_mod_cast hmul
  have hgQ : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg
  rw [div_le_div_iff₀ hgQ (by norm_num : (0 : ℚ) < 4096)]
  linarith

private lemma pairwise_nodup {l : List ℕ} (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp fun hlt => Nat.ne_of_lt hlt

private lemma sum_tail_le_tailBound (G d : ℕ) (es : List ℕ)
    (hp : (d :: es).Pairwise (· < ·)) :
    (∑ e ∈ es.toFinset, (1 : ℚ) / ((e : ℚ) - (d : ℚ))) ≤ (tailBound G d es : ℚ) / 4096 := by
  induction es with
  | nil => simp [tailBound]
  | cons e es' ih =>
    have hcons := List.pairwise_cons.mp hp
    have hd_lt_e : d < e := hcons.1 e (by simp)
    have hpe : (e :: es').Pairwise (· < ·) := hcons.2
    have he_lt_es' : ∀ x ∈ es', e < x := (List.pairwise_cons.mp hpe).1
    have he_not_mem : e ∉ es'.toFinset := by
      rw [List.mem_toFinset]
      intro hmem
      exact Nat.lt_irrefl e (he_lt_es' e hmem)
    have htoF : (e :: es').toFinset = insert e es'.toFinset := by simp
    rw [htoF, Finset.sum_insert he_not_mem]
    unfold tailBound
    have hgd : 0 < e - d := by omega
    have hsub : ((e : ℚ) - (d : ℚ)) = ((e - d : ℕ) : ℚ) := by
      rw [Nat.cast_sub hd_lt_e.le]
    by_cases hlt : Nat.blt (e - d) G
    · rw [if_pos hlt, Nat.cast_add, add_div]
      have h1 : (1 : ℚ) / ((e : ℚ) - (d : ℚ)) ≤ (ceilDiv (e - d) : ℚ) / 4096 := by
        rw [hsub]; exact inv_le_ceilDiv hgd
      have hp' : (d :: es').Pairwise (· < ·) :=
        List.pairwise_cons.mpr ⟨fun x hx => hcons.1 x (List.mem_cons_of_mem e hx),
          (List.pairwise_cons.mp hpe).2⟩
      exact add_le_add h1 (ih hp')
    · rw [if_neg hlt]
      have hterm : ∀ x ∈ insert e es'.toFinset,
          (1 : ℚ) / ((x : ℚ) - (d : ℚ)) ≤ (ceilDiv (e - d) : ℚ) / 4096 := by
        intro x hx
        have hxe : e ≤ x := by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · exact (he_lt_es' x (List.mem_toFinset.mp hx')).le
        have hge : ((e - d : ℕ) : ℚ) ≤ (x : ℚ) - (d : ℚ) := by
          have : (e : ℚ) ≤ (x : ℚ) := by exact_mod_cast hxe
          rw [← hsub]; linarith
        have hgQ : (0 : ℚ) < ((e - d : ℕ) : ℚ) := by exact_mod_cast hgd
        calc
          (1 : ℚ) / ((x : ℚ) - (d : ℚ)) ≤ (1 : ℚ) / ((e - d : ℕ) : ℚ) :=
            one_div_le_one_div_of_le hgQ hge
          _ ≤ (ceilDiv (e - d) : ℚ) / 4096 := inv_le_ceilDiv hgd
      have hsum_le :
          (1 : ℚ) / ((e : ℚ) - (d : ℚ)) + ∑ x ∈ es'.toFinset, (1 : ℚ) / ((x : ℚ) - (d : ℚ)) ≤
            ∑ _x ∈ insert e es'.toFinset, ((ceilDiv (e - d) : ℚ) / 4096) := by
        have hsum_eq :
            ∑ x ∈ insert e es'.toFinset, (1 : ℚ) / ((x : ℚ) - (d : ℚ)) =
              (1 : ℚ) / ((e : ℚ) - (d : ℚ)) + ∑ x ∈ es'.toFinset, (1 : ℚ) / ((x : ℚ) - (d : ℚ)) :=
          Finset.sum_insert he_not_mem
        rw [← hsum_eq]
        exact Finset.sum_le_sum hterm
      have hcard : (insert e es'.toFinset).card = es'.length + 1 := by
        rw [Finset.card_insert_of_notMem he_not_mem,
          List.toFinset_card_of_nodup (pairwise_nodup (List.pairwise_cons.mp hpe).2)]
      calc
        (1 : ℚ) / ((e : ℚ) - (d : ℚ)) + ∑ x ∈ es'.toFinset, (1 : ℚ) / ((x : ℚ) - (d : ℚ))
            ≤ ∑ _x ∈ insert e es'.toFinset, ((ceilDiv (e - d) : ℚ) / 4096) := hsum_le
        _ = ((es'.length + 1 : ℕ) : ℚ) * ((ceilDiv (e - d) : ℚ) / 4096) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = (((es'.length + 1) * ceilDiv (e - d) : ℕ) : ℚ) / 4096 := by
              push_cast; ring

private def pairSumSet (S : Finset ℕ) : ℚ :=
  ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), (1 : ℚ) / ((p.2 : ℚ) - (p.1 : ℚ))

private lemma pairSumSet_insert_lt {d : ℕ} {S : Finset ℕ} (hlt : ∀ e ∈ S, d < e) :
    pairSumSet (insert d S) =
      (∑ e ∈ S, (1 : ℚ) / ((e : ℚ) - (d : ℚ))) + pairSumSet S := by
  unfold pairSumSet
  have hsplit :
      ((insert d S) ×ˢ (insert d S)).filter (fun p => p.1 < p.2) =
        S.image (fun e => (d, e)) ∪ (S ×ˢ S).filter (fun p => p.1 < p.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | hx, rfl | hy⟩, hxy⟩
      · exact absurd hxy (Nat.lt_irrefl _)
      · exact Or.inl ⟨y, hy, rfl, rfl⟩
      · exact absurd (hlt x hx) (not_lt.mpr hxy.le)
      · exact Or.inr ⟨⟨hx, hy⟩, hxy⟩
    · rintro (⟨e, he, rfl, rfl⟩ | ⟨⟨hx, hy⟩, hxy⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr he⟩, hlt e he⟩
      · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩
  have hdisj : Disjoint (S.image (fun e => (d, e))) ((S ×ˢ S).filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp1
    have hdS : d ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
    exact Nat.lt_irrefl d (hlt d hdS)
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
  intro a _ b _ hab
  exact congrArg Prod.snd hab

private lemma pairSumSet_le_rowBound (G : ℕ) (ds : List ℕ) (hp : ds.Pairwise (· < ·)) :
    pairSumSet ds.toFinset ≤ (rowBound G ds : ℚ) / 4096 := by
  induction ds with
  | nil => simp [pairSumSet, rowBound]
  | cons d ds' ih =>
    have hcons := List.pairwise_cons.mp hp
    have hlt : ∀ e ∈ ds'.toFinset, d < e := fun e he => hcons.1 e (List.mem_toFinset.mp he)
    have htoF : (d :: ds').toFinset = insert d ds'.toFinset := by simp
    rw [htoF, pairSumSet_insert_lt hlt]
    unfold rowBound
    rw [Nat.cast_add, add_div]
    exact add_le_add (sum_tail_le_tailBound G d ds' hp) (ih hcons.2)

private lemma H_lt_of_checkRow {n : ℕ} {ds : List ℕ}
    (hp : ds.Pairwise (· < ·)) (hset : ds.toFinset = n.divisors) (hchk : checkRow ds = true) :
    H n < (n.divisors.card : ℚ) := by
  have hcard : n.divisors.card = ds.length := by
    rw [← hset, List.toFinset_card_of_nodup (pairwise_nodup hp)]
  rw [hcard]
  have hH : H n = pairSumSet ds.toFinset := by rw [hset]; rfl
  rw [hH]
  have hor : rowBound 64 ds < 4096 * ds.length ∨ rowBound 20001 ds < 4096 * ds.length := by
    unfold checkRow at hchk
    rcases Bool.or_eq_true_iff.mp hchk with h1 | h2
    · exact Or.inl (Nat.blt_eq.mp h1)
    · exact Or.inr (Nat.blt_eq.mp h2)
  rcases hor with hlt | hlt
  · calc
      pairSumSet ds.toFinset ≤ (rowBound 64 ds : ℚ) / 4096 := pairSumSet_le_rowBound 64 ds hp
      _ < ((4096 * ds.length : ℕ) : ℚ) / 4096 := by
            have hQ : (rowBound 64 ds : ℚ) < ((4096 * ds.length : ℕ) : ℚ) := by exact_mod_cast hlt
            linarith
      _ = (ds.length : ℚ) := by push_cast; ring
  · calc
      pairSumSet ds.toFinset ≤ (rowBound 20001 ds : ℚ) / 4096 := pairSumSet_le_rowBound 20001 ds hp
      _ < ((4096 * ds.length : ℕ) : ℚ) / 4096 := by
            have hQ : (rowBound 20001 ds : ℚ) < ((4096 * ds.length : ℕ) : ℚ) := by exact_mod_cast hlt
            linarith
      _ = (ds.length : ℚ) := by push_cast; ring

/-! ### Part 4: Soundness of `divsOf` and the uniform large-prime (`q > 139`) theorem -/

private lemma divsAcc_spec (n : ℕ) (k : ℕ) (acc : List ℕ)
    (hacc_p : acc.Pairwise (· < ·)) (hacc_gt : ∀ x ∈ acc, k < x) :
    (divsAcc n k acc).Pairwise (· < ·) ∧
      ∀ x : ℕ, x ∈ divsAcc n k acc ↔ (1 ≤ x ∧ x ≤ k ∧ x ∣ n) ∨ x ∈ acc := by
  induction k generalizing acc with
  | zero =>
    refine ⟨hacc_p, fun x => ?_⟩
    simp only [divsAcc, Nat.le_zero, iff_or_self]
    rintro ⟨h1, rfl, _⟩
    omega
  | succ k ih =>
    unfold divsAcc
    by_cases hdiv : n % (k + 1) = 0
    · rw [if_pos hdiv]
      have hp' : ((k + 1) :: acc).Pairwise (· < ·) :=
        List.pairwise_cons.mpr ⟨hacc_gt, hacc_p⟩
      have hgt' : ∀ x ∈ (k + 1) :: acc, k < x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · have := hacc_gt x hx'; omega
      obtain ⟨hp_res, hmem_res⟩ := ih ((k + 1) :: acc) hp' hgt'
      refine ⟨hp_res, fun x => ?_⟩
      rw [hmem_res x]
      simp only [List.mem_cons]
      have hdvd : k + 1 ∣ n := Nat.dvd_of_mod_eq_zero hdiv
      constructor
      · rintro (⟨h1, hk, hd⟩ | rfl | hacc)
        · exact Or.inl ⟨h1, by omega, hd⟩
        · exact Or.inl ⟨by omega, le_rfl, hdvd⟩
        · exact Or.inr hacc
      · rintro (⟨h1, hk, hd⟩ | hacc)
        · by_cases hx : x = k + 1
          · exact Or.inr (Or.inl hx)
          · exact Or.inl ⟨h1, by omega, hd⟩
        · exact Or.inr (Or.inr hacc)
    · rw [if_neg hdiv]
      have hgt' : ∀ x ∈ acc, k < x := fun x hx => by have := hacc_gt x hx; omega
      obtain ⟨hp_res, hmem_res⟩ := ih acc hacc_p hgt'
      refine ⟨hp_res, fun x => ?_⟩
      rw [hmem_res x]
      constructor
      · rintro (⟨h1, hk, hd⟩ | hacc)
        · exact Or.inl ⟨h1, by omega, hd⟩
        · exact Or.inr hacc
      · rintro (⟨h1, hk, hd⟩ | hacc)
        · have hne : x ≠ k + 1 := by
            intro rfl
            exact hdiv (Nat.mod_eq_zero_of_dvd hd)
          exact Or.inl ⟨h1, by omega, hd⟩
        · exact Or.inr hacc

private lemma divsOf_spec {n : ℕ} (hn : 0 < n) :
    (divsOf n).Pairwise (· < ·) ∧ (divsOf n).toFinset = n.divisors := by
  obtain ⟨hp, hmem⟩ := divsAcc_spec n n [] List.Pairwise.nil (by simp)
  refine ⟨hp, ?_⟩
  ext x
  unfold divsOf
  rw [List.mem_toFinset, hmem x, Nat.mem_divisors]
  simp only [List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, _, hd⟩; exact ⟨hd, hn.ne'⟩
  · rintro ⟨hd, _⟩
    exact ⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd, hd⟩

private lemma pairSumSet_union_mul_prime {S : Finset ℕ} {m q : ℕ}
    (hm : 0 < m) (hq : m < q) (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ m) :
    pairSumSet (S ∪ S.image (fun x => q * x)) ≤
      pairSumSet S * (1 + (1 : ℚ) / (q : ℚ)) + (S.card : ℚ) ^ 2 / ((q : ℚ) - (m : ℚ)) := by
  have hq_pos : 0 < q := lt_trans hm hq
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
  have hqmQ : (0 : ℚ) < (q : ℚ) - (m : ℚ) := by
    have : (m : ℚ) < (q : ℚ) := by exact_mod_cast hq
    linarith
  let A := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let B := A.image (fun p => (q * p.1, q * p.2))
  let C := (S ×ˢ S).image (fun p => (p.1, q * p.2))
  have hlt_cross : ∀ x ∈ S, ∀ y ∈ S, x < q * y := by
    intro x hx y hy
    have hx1 := (hS x hx).2
    have hy1 := (hS y hy).1
    have hqy : q ≤ q * y := Nat.le_mul_of_pos_right q hy1
    omega
  have hsplit :
      ((S ∪ S.image (fun x => q * x)) ×ˢ (S ∪ S.image (fun x => q * x))).filter (fun p => p.1 < p.2) =
        (A ∪ B) ∪ C := by
    ext ⟨u, v⟩
    simp only [A, B, C, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu | ⟨a, ha, rfl⟩, hv | ⟨b, hb, rfl⟩⟩, huv⟩
      · exact Or.inl (Or.inl ⟨⟨hu, hv⟩, huv⟩)
      · exact Or.inr ⟨(u, b), ⟨hu, hb⟩, rfl, rfl⟩
      · exact absurd (hlt_cross v hv a ha) (not_lt.mpr huv.le)
      · have hab : a < b := Nat.lt_of_mul_lt_mul_left huv
        exact Or.inl (Or.inr ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl, rfl⟩)
    · rintro ((⟨⟨hu, hv⟩, huv⟩ | ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl, rfl⟩) | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩)
      · exact ⟨⟨Or.inl hu, Or.inl hv⟩, huv⟩
      · exact ⟨⟨Or.inr ⟨a, ha, rfl⟩, Or.inr ⟨b, hb, rfl⟩⟩, Nat.mul_lt_mul_of_pos_left hab hq_pos⟩
      · exact ⟨⟨Or.inl ha, Or.inr ⟨b, hb, rfl⟩⟩, hlt_cross a ha b hb⟩
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hp1 : p.1 ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hpA).1).1
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hpB
    have ha : a ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
    exact Nat.lt_irrefl (q * a) (hlt_cross (q * a) hp1 a ha)
  have hdisj_ABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hpAB hpC
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hpC
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    rcases Finset.mem_union.mp hpAB with hpA | hpB
    · have h2 : q * b ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hpA).1).2
      exact Nat.lt_irrefl (q * b) (hlt_cross (q * b) h2 b hb)
    · obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_image.mp hpB
      have hc : c ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hcd).1).1
      have h1 : q * c = a := congrArg Prod.fst heq
      exact Nat.lt_irrefl a (h1 ▸ hlt_cross a ha c hc)
  unfold pairSumSet
  rw [hsplit, Finset.sum_union hdisj_ABC, Finset.sum_union hdisj_AB]
  have hsumB : ∑ p ∈ B, (1 : ℚ) / ((p.2 : ℚ) - (p.1 : ℚ)) = pairSumSet S * ((1 : ℚ) / (q : ℚ)) := by
    dsimp only [B, pairSumSet]
    rw [Finset.sum_image]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast
      have hqne : (q : ℚ) ≠ 0 := hqQ.ne'
      field_simp [hqne]
    · intro p₁ _ p₂ _ heq
      ext
      · exact Nat.eq_of_mul_eq_mul_left hq_pos (congrArg Prod.fst heq)
      · exact Nat.eq_of_mul_eq_mul_left hq_pos (congrArg Prod.snd heq)
  have hsumC : ∑ p ∈ C, (1 : ℚ) / ((p.2 : ℚ) - (p.1 : ℚ)) ≤ (S.card : ℚ) ^ 2 / ((q : ℚ) - (m : ℚ)) := by
    dsimp only [C]
    rw [Finset.sum_image]
    · calc
        ∑ p ∈ S ×ˢ S, (1 : ℚ) / (((q * p.2 : ℕ) : ℚ) - (p.1 : ℚ))
            ≤ ∑ _p ∈ S ×ˢ S, ((1 : ℚ) / ((q : ℚ) - (m : ℚ))) := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
              have h1 : (p.1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (hS p.1 hp1).2
              have h2 : (q : ℚ) ≤ ((q * p.2 : ℕ) : ℚ) := by
                exact_mod_cast Nat.le_mul_of_pos_right q (hS p.2 hp2).1
              exact one_div_le_one_div_of_le hqmQ (by linarith)
        _ = ((S ×ˢ S).card : ℚ) * ((1 : ℚ) / ((q : ℚ) - (m : ℚ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (S.card : ℚ) ^ 2 / ((q : ℚ) - (m : ℚ)) := by
              rw [Finset.card_product, Nat.cast_mul]; ring
    · intro p₁ _ p₂ _ heq
      ext
      · exact (Prod.mk.inj heq).1
      · exact Nat.eq_of_mul_eq_mul_left hq_pos (Prod.mk.inj heq).2
  have hsumA : ∑ p ∈ A, (1 : ℚ) / ((p.2 : ℚ) - (p.1 : ℚ)) = pairSumSet S := rfl
  rw [hsumA, hsumB]
  linarith

private lemma divisors_mul_prime_of_coprime {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hcop : Nat.Coprime m q) :
    (m * q).divisors = m.divisors ∪ m.divisors.image (fun x => q * x) ∧
      Disjoint m.divisors (m.divisors.image (fun x => q * x)) := by
  have hmq_ne : m * q ≠ 0 := Nat.mul_ne_zero hm.ne' hq.ne_zero
  constructor
  · ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hd, _⟩
      by_cases hqd : q ∣ d
      · obtain ⟨a, rfl⟩ := hqd
        right
        refine ⟨a, ⟨?_, hm.ne'⟩, rfl⟩
        exact Nat.dvd_of_mul_dvd_mul_left hq.pos (by simpa [mul_comm] using hd)
      · left
        have hcop_dq : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hqd).symm
        exact ⟨hcop_dq.dvd_of_dvd_mul_right hd, hm.ne'⟩
    · rintro (⟨hd, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_left hd q, hmq_ne⟩
      · exact ⟨by rw [mul_comm]; exact Nat.mul_dvd_mul_right ha q, hmq_ne⟩
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hd2
    have hdm : q * a ∣ m := (Nat.mem_divisors.mp hd1).1
    have hqm : q ∣ m := dvd_trans (dvd_mul_right q a) hdm
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqm (dvd_refl q))

private lemma H_lt_of_large_prime {n q : ℕ} (hn1 : 5040 < n) (hn2 : n ≤ 20000)
    (hq : q.Prime) (hqgt : 139 < q) (hqn : q ∣ n) :
    H n < (n.divisors.card : ℚ) := by
  have hq149 : 149 ≤ q := by
    by_contra hlt
    exact no_prime_140_to_148 q (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hq
  obtain ⟨m, rfl⟩ := hqn
  -- Rewrite `q * m` to `m * q`
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hn1
    omega
  have hm_le : m ≤ 134 := by nlinarith
  have hmq_lt : m < q := by omega
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr fun h =>
    absurd (Nat.le_of_dvd hm_pos h) (not_le.mpr hmq_lt)).symm
  have hqmin_le : qmin m ≤ q := by
    dsimp only [qmin]
    refine max_le hq149 ?_
    have h1 : 5040 / m < q := (Nat.div_lt_iff_lt_mul hm_pos).mpr hn1
    omega
  have hqmin_gt_m : m < qmin m := lt_of_lt_of_le (by omega : m < 149) (le_max_left _ _)
  have hchk : checkLargeQ m = true := by
    have hmem : m - 1 ∈ List.range 134 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp check_largeQ_all (m - 1) hmem
    rwa [show m - 1 + 1 = m by omega] at h
  obtain ⟨hdp, hdset⟩ := divsOf_spec hm_pos
  have hk_eq : m.divisors.card = (divsOf m).length := by
    rw [← hdset, List.toFinset_card_of_nodup (pairwise_nodup hdp)]
  have hHm : pairSumSet m.divisors ≤ (rowBound 20001 (divsOf m) : ℚ) / 4096 := by
    rw [← hdset]; exact pairSumSet_le_rowBound 20001 (divsOf m) hdp
  have hHm_nonneg : 0 ≤ pairSumSet m.divisors := by
    unfold pairSumSet
    refine Finset.sum_nonneg fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hpos : (0 : ℚ) < (p.2 : ℚ) - (p.1 : ℚ) := by
      have : (p.1 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hlt
      linarith
    positivity
  have hdiv_eq := divisors_mul_prime_of_coprime hm_pos hq hcop
  have hcard_mul : (q * m).divisors.card = 2 * m.divisors.card := by
    rw [mul_comm, hdiv_eq.1, Finset.card_union_of_disjoint hdiv_eq.2, Finset.card_image_of_injective]
    · omega
    · intro a b hab; exact Nat.eq_of_mul_eq_mul_left hq.pos hab
  have hH_mul : H (q * m) = pairSumSet (m.divisors ∪ m.divisors.image (fun x => q * x)) := by
    rw [mul_comm, ← hdiv_eq.1]; rfl
  rw [hH_mul, hcard_mul, hk_eq]
  have hS_bound : ∀ x ∈ m.divisors, 1 ≤ x ∧ x ≤ m := fun x hx =>
    ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx).1 hm_pos,
      Nat.le_of_dvd hm_pos (Nat.mem_divisors.mp hx).1⟩
  have hstep1 := pairSumSet_union_mul_prime hm_pos hmq_lt hS_bound
  have hqmin_pos : (0 : ℚ) < (qmin m : ℚ) := by
    have : 0 < qmin m := lt_trans hm_pos hqmin_gt_m
    exact_mod_cast this
  have hqm_pos : (0 : ℚ) < (qmin m : ℚ) - (m : ℚ) := by
    have : (m : ℚ) < (qmin m : ℚ) := by exact_mod_cast hqmin_gt_m
    linarith
  have hq_ge : (qmin m : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqmin_le
  have h1 : (1 : ℚ) / (q : ℚ) ≤ 1 / (qmin m : ℚ) := one_div_le_one_div_of_le hqmin_pos hq_ge
  have h2 : (m.divisors.card : ℚ) ^ 2 / ((q : ℚ) - (m : ℚ)) ≤
      (m.divisors.card : ℚ) ^ 2 / ((qmin m : ℚ) - (m : ℚ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hqm_pos (by linarith)
  have hstep2 :
      pairSumSet m.divisors * (1 + 1 / (q : ℚ)) + (m.divisors.card : ℚ) ^ 2 / ((q : ℚ) - (m : ℚ)) ≤
        ((rowBound 20001 (divsOf m) : ℚ) / 4096) * (1 + 1 / (qmin m : ℚ)) +
          ((divsOf m).length : ℚ) ^ 2 / ((qmin m : ℚ) - (m : ℚ)) := by
    rw [hk_eq] at h2 ⊢
    refine add_le_add ?_ h2
    calc
      pairSumSet m.divisors * (1 + 1 / (q : ℚ))
          ≤ pairSumSet m.divisors * (1 + 1 / (qmin m : ℚ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hHm_nonneg
      _ ≤ ((rowBound 20001 (divsOf m) : ℚ) / 4096) * (1 + 1 / (qmin m : ℚ)) :=
            mul_le_mul_of_nonneg_right hHm (by positivity)
  have hlt_nat :
      rowBound 20001 (divsOf m) * (qmin m + 1) * (qmin m - m) +
          4096 * qmin m * ((divsOf m).length * (divsOf m).length) <
        2 * (divsOf m).length * 4096 * qmin m * (qmin m - m) :=
    Nat.blt_eq.mp hchk
  have hltQ :
      (rowBound 20001 (divsOf m) : ℚ) * ((qmin m : ℚ) + 1) * ((qmin m : ℚ) - (m : ℚ)) +
          4096 * (qmin m : ℚ) * ((divsOf m).length : ℚ) ^ 2 <
        2 * ((divsOf m).length : ℚ) * 4096 * (qmin m : ℚ) * ((qmin m : ℚ) - (m : ℚ)) := by
    have hcast :
        ((rowBound 20001 (divsOf m) * (qmin m + 1) * (qmin m - m) +
            4096 * qmin m * ((divsOf m).length * (divsOf m).length) : ℕ) : ℚ) <
          ((2 * (divsOf m).length * 4096 * qmin m * (qmin m - m) : ℕ) : ℚ) := by
      exact_mod_cast hlt_nat
    push_cast [Nat.cast_sub hqmin_gt_m.le] at hcast
    linarith
  have hstep3 :
      ((rowBound 20001 (divsOf m) : ℚ) / 4096) * (1 + 1 / (qmin m : ℚ)) +
          ((divsOf m).length : ℚ) ^ 2 / ((qmin m : ℚ) - (m : ℚ)) <
        ((2 * (divsOf m).length : ℕ) : ℚ) := by
    have hdenom : (0 : ℚ) < 4096 * (qmin m : ℚ) * ((qmin m : ℚ) - (m : ℚ)) := by positivity
    rw [← sub_pos] at hltQ ⊢
    have hident :
        ((2 * (divsOf m).length : ℕ) : ℚ) -
          (((rowBound 20001 (divsOf m) : ℚ) / 4096) * (1 + 1 / (qmin m : ℚ)) +
            ((divsOf m).length : ℚ) ^ 2 / ((qmin m : ℚ) - (m : ℚ))) =
        (2 * ((divsOf m).length : ℚ) * 4096 * (qmin m : ℚ) * ((qmin m : ℚ) - (m : ℚ)) -
          ((rowBound 20001 (divsOf m) : ℚ) * ((qmin m : ℚ) + 1) * ((qmin m : ℚ) - (m : ℚ)) +
            4096 * (qmin m : ℚ) * ((divsOf m).length : ℚ) ^ 2)) /
          (4096 * (qmin m : ℚ) * ((qmin m : ℚ) - (m : ℚ))) := by
      have h1' : (qmin m : ℚ) ≠ 0 := hqmin_pos.ne'
      have h2' : (qmin m : ℚ) - (m : ℚ) ≠ 0 := hqm_pos.ne'
      push_cast
      field_simp [h1', h2']
    rw [hident]
    exact div_pos hltQ hdenom
  exact lt_of_le_of_lt (le_trans hstep1 hstep2) hstep3

/-! ### Part 5: `mergeSorted`, `checkPowers`, and `checkSmooth` completeness -/

private lemma mergeSorted_nil_right (xs : List ℕ) : mergeSorted xs [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mergeSorted, mergeAux, ih]

private lemma mergeAux_spec (x : ℕ) (xs : List ℕ) (f : List ℕ → List ℕ) (ys : List ℕ)
    (hf_nil : f [] = xs)
    (hf_mem : ∀ zs, ∀ z, z ∈ f zs ↔ z ∈ xs ∨ z ∈ zs)
    (hf_pair : ∀ zs, zs.Pairwise (· < ·) → (∀ a ∈ xs, ∀ b ∈ zs, a ≠ b) → (f zs).Pairwise (· < ·))
    (hx : (x :: xs).Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hdisj : ∀ a ∈ x :: xs, ∀ b ∈ ys, a ≠ b) :
    (mergeAux x f ys).Pairwise (· < ·) ∧
      ∀ z, z ∈ mergeAux x f ys ↔ z ∈ x :: xs ∨ z ∈ ys := by
  induction ys with
  | nil =>
    refine ⟨?_, ?_⟩
    · simpa [mergeAux, hf_nil] using hx
    · intro z; simp [mergeAux, hf_nil]
  | cons y ys' ih =>
    unfold mergeAux
    have hyc := List.pairwise_cons.mp hy
    have hxc := List.pairwise_cons.mp hx
    by_cases hxy : Nat.blt x y
    · rw [if_pos hxy]
      have hxlt : x < y := Nat.blt_eq.mp hxy
      have hdisj' : ∀ a ∈ xs, ∀ b ∈ y :: ys', a ≠ b :=
        fun a ha b hb => hdisj a (List.mem_cons_of_mem x ha) b hb
      have hpair_tail : (f (y :: ys')).Pairwise (· < ·) := hf_pair (y :: ys') hy hdisj'
      refine ⟨List.pairwise_cons.mpr ⟨?_, hpair_tail⟩, ?_⟩
      · intro z hz
        rcases (hf_mem (y :: ys') z).mp hz with hzx | hzy
        · exact hxc.1 z hzx
        · rcases List.mem_cons.mp hzy with rfl | hz'
          · exact hxlt
          · exact lt_trans hxlt (hyc.1 z hz')
      · intro z
        simp only [List.mem_cons, hf_mem]
        tauto
    · rw [if_neg hxy]
      have hne : x ≠ y := hdisj x (List.mem_cons_self ..) y (List.mem_cons_self ..)
      have hnotlt : ¬ x < y := fun h => hxy (Nat.blt_eq.mpr h)
      have hylt : y < x := by omega
      have hdisj' : ∀ a ∈ x :: xs, ∀ b ∈ ys', a ≠ b :=
        fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem y hb)
      obtain ⟨hpair_tail, hmem_tail⟩ := ih hyc.2 hdisj'
      refine ⟨List.pairwise_cons.mpr ⟨?_, hpair_tail⟩, ?_⟩
      · intro z hz
        rcases (hmem_tail z).mp hz with hzx | hzy
        · rcases List.mem_cons.mp hzx with rfl | hz'
          · exact hylt
          · exact lt_trans hylt (hxc.1 z hz')
        · exact hyc.1 z hzy
      · intro z
        simp only [List.mem_cons, hmem_tail]
        tauto

private lemma mergeAux_mem (x : ℕ) (xs : List ℕ) (f : List ℕ → List ℕ) (ys : List ℕ)
    (hf_nil : f [] = xs) (hf_mem : ∀ zs z, z ∈ f zs ↔ z ∈ xs ∨ z ∈ zs) :
    ∀ z, z ∈ mergeAux x f ys ↔ z ∈ x :: xs ∨ z ∈ ys := by
  induction ys with
  | nil => intro z; simp [mergeAux, hf_nil]
  | cons y ys' ih =>
    intro z; unfold mergeAux
    split_ifs <;> simp only [List.mem_cons, hf_mem, ih] <;> tauto

private lemma mergeSorted_mem (xs ys : List ℕ) :
    ∀ z, z ∈ mergeSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => intro z; simp [mergeSorted]
  | cons x xs' ih =>
    exact mergeAux_mem x xs' (mergeSorted xs') ys (mergeSorted_nil_right xs') ih

private lemma mergeSorted_spec (xs ys : List ℕ)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hdisj : ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) :
    (mergeSorted xs ys).Pairwise (· < ·) ∧
      ∀ z, z ∈ mergeSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil =>
    refine ⟨hy, fun z => by simp [mergeSorted]⟩
  | cons x xs' ih =>
    have hxc := List.pairwise_cons.mp hx
    unfold mergeSorted
    exact mergeAux_spec x xs' (mergeSorted xs') ys
      (mergeSorted_nil_right xs')
      (mergeSorted_mem xs')
      (fun zs hzs hdz => (ih zs hxc.2 hzs hdz).1)
      hx hy hdisj

private lemma mem_divisors_mul_prime_pow {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (_hcop : Nat.Coprime n p) (k d : ℕ) :
    d ∈ (n * p ^ k).divisors ↔ ∃ i ≤ k, ∃ a ∈ n.divisors, d = a * p ^ i := by
  induction k generalizing d with
  | zero =>
    simp only [pow_zero, mul_one, Nat.le_zero, exists_eq_left]
    exact ⟨fun hd => ⟨d, hd, rfl⟩, fun ⟨a, ha, h⟩ => h ▸ ha⟩
  | succ k ih =>
    have hne : n * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hn.ne' (pow_ne_zero _ hp.ne_zero)
    rw [Nat.mem_divisors]
    constructor
    · rintro ⟨hd, _⟩
      have hd' : d ∣ (n * p ^ k) * p := by simpa [pow_succ, mul_assoc] using hd
      by_cases hpd : p ∣ d
      · obtain ⟨d', rfl⟩ := hpd
        have hd'_dvd : d' ∣ n * p ^ k :=
          Nat.dvd_of_mul_dvd_mul_right hp.pos (by simpa [mul_comm] using hd')
        have hd'_mem : d' ∈ (n * p ^ k).divisors :=
          Nat.mem_divisors.mpr ⟨hd'_dvd, Nat.mul_ne_zero hn.ne' (pow_ne_zero _ hp.ne_zero)⟩
        obtain ⟨i, hi, a, ha, rfl⟩ := (ih d').mp hd'_mem
        exact ⟨i + 1, Nat.succ_le_succ hi, a, ha, by rw [pow_succ]; ring⟩
      · have hcop_dp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        have hd_dvd : d ∣ n * p ^ k := hcop_dp.dvd_of_dvd_mul_right hd'
        have hd_mem : d ∈ (n * p ^ k).divisors :=
          Nat.mem_divisors.mpr ⟨hd_dvd, Nat.mul_ne_zero hn.ne' (pow_ne_zero _ hp.ne_zero)⟩
        obtain ⟨i, hi, a, ha, rfl⟩ := (ih d).mp hd_mem
        exact ⟨i, Nat.le_succ_of_le hi, a, ha, rfl⟩
    · rintro ⟨i, hi, a, ha, rfl⟩
      have ha_dvd : a ∣ n := (Nat.mem_divisors.mp ha).1
      exact ⟨Nat.mul_dvd_mul ha_dvd (Nat.pow_dvd_pow p hi), hne⟩

private lemma checkPowers_sound {p : ℕ} {go : ℕ → List ℕ → Bool} {n : ℕ} {ds : List ℕ}
    (hp : p.Prime) (hn : 0 < n) (hcop : Nat.Coprime n p)
    (hds_p : ds.Pairwise (· < ·)) (hds_set : ds.toFinset = n.divisors) :
    ∀ (fuel e : ℕ) (accDs : List ℕ),
      accDs.Pairwise (· < ·) →
      (∀ d, d ∈ accDs ↔ ∃ i < e, ∃ a ∈ n.divisors, d = a * p ^ i) →
      checkPowers p go fuel (n * p ^ e) (ds.map (· * p ^ e)) accDs = true →
      ∀ k : ℕ, e ≤ k → k - e < fuel → n * p ^ k ≤ 20000 →
        ∃ ds_k : List ℕ, ds_k.Pairwise (· < ·) ∧
          ds_k.toFinset = (n * p ^ k).divisors ∧ go (n * p ^ k) ds_k = true := by
  intro fuel
  induction fuel with
  | zero => intro e _ _ _ hchk; simp [checkPowers] at hchk
  | succ fuel ih =>
    intro e accDs hacc_p hacc_mem hchk k hek hkf hk_le
    unfold checkPowers at hchk
    obtain ⟨hgo_e, htail⟩ := Bool.and_eq_true_iff.mp hchk
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hscaled_p : (ds.map (· * p ^ e)).Pairwise (· < ·) :=
      List.pairwise_map.mpr (hds_p.imp fun hlt => Nat.mul_lt_mul_of_pos_right hlt hpe_pos)
    have hscaled_mem : ∀ d, d ∈ ds.map (· * p ^ e) ↔ ∃ a ∈ n.divisors, d = a * p ^ e := by
      intro d
      simp only [List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, hds_set ▸ List.mem_toFinset.mpr ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, List.mem_toFinset.mp (hds_set.symm ▸ ha), rfl⟩
    have hdisj : ∀ x ∈ accDs, ∀ y ∈ ds.map (· * p ^ e), x ≠ y := by
      intro x hx y hy hxy
      obtain ⟨i, hie, a, ha, rfl⟩ := (hacc_mem x).mp hx
      obtain ⟨b, _, rfl⟩ := (hscaled_mem y).mp hy
      have hdiv_e : p ^ e ∣ a * p ^ i := ⟨b, by linarith⟩
      have hsplit : p ^ e = p ^ (e - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hie.le]
      rw [hsplit] at hdiv_e
      have hdiv_a : p ^ (e - i) ∣ a := Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos i) hdiv_e
      have hp_dvd_a : p ∣ a := dvd_trans (dvd_pow_self p (by omega)) hdiv_a
      have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_a (Nat.mem_divisors.mp ha).1
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_n (dvd_refl p))
    obtain ⟨hnext_p, hnext_mem⟩ := mergeSorted_spec accDs (ds.map (· * p ^ e)) hacc_p hscaled_p hdisj
    have hnext_equiv : ∀ d, d ∈ mergeSorted accDs (ds.map (· * p ^ e)) ↔
        ∃ i ≤ e, ∃ a ∈ n.divisors, d = a * p ^ i := by
      intro d
      rw [hnext_mem, hacc_mem, hscaled_mem]
      constructor
      · rintro (⟨i, hi, a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨i, hi.le, a, ha, rfl⟩
        · exact ⟨e, le_rfl, a, ha, rfl⟩
      · rintro ⟨i, hi, a, ha, rfl⟩
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact Or.inr ⟨a, ha, rfl⟩
        · exact Or.inl ⟨i, hlt, a, ha, rfl⟩
    rcases eq_or_lt_of_le hek with rfl | hlt
    · refine ⟨mergeSorted accDs (ds.map (· * p ^ e)), hnext_p, ?_, hgo_e⟩
      ext d
      rw [List.mem_toFinset, hnext_equiv, mem_divisors_mul_prime_pow hn hp hcop e d]
    · have hnext_le : n * p ^ e * p ≤ 20000 := by
        have h1 : n * p ^ (e + 1) ≤ n * p ^ k :=
          Nat.mul_le_mul_left n (Nat.pow_le_pow_right hp.pos hlt)
        simpa [pow_succ, mul_assoc] using le_trans h1 hk_le
      have hblt_false : Nat.blt 20000 (n * p ^ e * p) = false := by
        cases hb : Nat.blt 20000 (n * p ^ e * p)
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) (not_lt.mpr hnext_le)
      rw [hblt_false] at htail
      have hmul_eq : n * p ^ e * p = n * p ^ (e + 1) := by rw [pow_succ, mul_assoc]
      have hmap_eq : (ds.map (· * p ^ e)).map (· * p) = ds.map (· * p ^ (e + 1)) := by
        rw [List.map_map]
        refine List.map_congr_left fun a _ => ?_
        simp [pow_succ, mul_assoc]
      rw [hmul_eq, hmap_eq] at htail
      refine ih (e + 1) (mergeSorted accDs (ds.map (· * p ^ e))) hnext_p ?_ htail k hlt (by omega) hk_le
      intro d
      rw [hnext_equiv]
      exact ⟨fun ⟨i, hi, rest⟩ => ⟨i, Nat.lt_succ_of_le hi, rest⟩,
        fun ⟨i, hi, rest⟩ => ⟨i, Nat.lt_succ_iff.mp hi, rest⟩⟩

private lemma checkSmooth_sound (ps : List ℕ)
    (hps_prime : ∀ p ∈ ps, p.Prime) (hps_sorted : ps.Pairwise (· < ·)) :
    ∀ (n : ℕ) (ds : List ℕ),
      0 < n → n ≤ 20000 → (∀ p ∈ ps, Nat.Coprime n p) →
      ds.Pairwise (· < ·) → ds.toFinset = n.divisors →
      checkSmooth ps n ds = true →
      ∀ m : ℕ, n ∣ m → 5040 < m → m ≤ 20000 →
        (∀ q : ℕ, q.Prime → q ∣ m / n → q ∈ ps) →
        ∃ ds_m : List ℕ, ds_m.Pairwise (· < ·) ∧
          ds_m.toFinset = m.divisors ∧ checkRow ds_m = true := by
  induction ps with
  | nil =>
    intro n ds hn _ _ hds_p hds_set hchk m hnm hm1 _ hfac
    have hq_pos : 0 < m / n := Nat.div_pos (Nat.le_of_dvd (by omega) hnm) hn
    have hq1 : m / n = 1 := by
      by_contra hne
      have hmin := Nat.minFac_prime hne
      have hdvd := Nat.minFac_dvd (m / n)
      exact List.not_mem_nil (hfac _ hmin hdvd)
    have hmn : m = n := by
      have := Nat.mul_div_cancel' hnm
      rw [hq1, mul_one] at this
      exact this.symm
    subst hmn
    unfold checkSmooth at hchk
    have hblt : Nat.blt 5040 m = true := Nat.blt_eq.mpr hm1
    rw [hblt] at hchk
    exact ⟨ds, hds_p, hds_set, hchk⟩
  | cons p ps' ih =>
    intro n ds hn _ hcop hds_p hds_set hchk m hnm hm1 hm2 hfac
    have hp : p.Prime := hps_prime p (List.mem_cons_self ..)
    have hps'_prime : ∀ q ∈ ps', q.Prime := fun q hq => hps_prime q (List.mem_cons_of_mem p hq)
    have hps'_c := List.pairwise_cons.mp hps_sorted
    have hcop_p : Nat.Coprime n p := hcop p (List.mem_cons_self ..)
    unfold checkSmooth at hchk
    cases hb : Nat.blt 20000 (n * p)
    · rw [hb] at hchk
      let r : ℕ := m / n
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hnm) hn
      have hnr : n * r = m := Nat.mul_div_cancel' hnm
      let k : ℕ := r.factorization p
      have hpk_dvd : p ^ k ∣ r := Nat.ordProj_dvd r p
      have hnpk_dvd : n * p ^ k ∣ m := hnr ▸ Nat.mul_dvd_mul_left n hpk_dvd
      have hnpk_le : n * p ^ k ≤ 20000 := le_trans (Nat.le_of_dvd (by omega) hnpk_dvd) hm2
      have hk15 : k < 15 := by
        by_contra hge
        have h15 : 15 ≤ k := by omega
        have h2p : 2 ^ 15 ≤ p ^ k :=
          le_trans (Nat.pow_le_pow_left hp.two_le 15) (Nat.pow_le_pow_right hp.pos h15)
        have h1n : p ^ k ≤ n * p ^ k := Nat.le_mul_of_pos_left _ hn
        have hpow : 2 ^ 15 = 32768 := by decide
        omega
      have hchk0 : checkPowers p (checkSmooth ps') 15 (n * p ^ 0) (ds.map (· * p ^ 0)) [] = true := by
        simpa [pow_zero] using hchk
      obtain ⟨ds_k, hdsk_p, hdsk_set, hdsk_chk⟩ :=
        checkPowers_sound hp hn hcop_p hds_p hds_set 15 0 [] List.Pairwise.nil
          (by simp) hchk0 k (Nat.zero_le k) (by omega) hnpk_le
      have hcop' : ∀ q ∈ ps', Nat.Coprime (n * p ^ k) q := by
        intro q hq
        have hnq : Nat.Coprime n q := hcop q (List.mem_cons_of_mem p hq)
        have hpq : Nat.Coprime p q :=
          hp.coprime_iff_not_dvd.mpr fun hdiv =>
            absurd ((Nat.prime_dvd_prime_iff_eq hp (hps'_prime q hq)).mp hdiv)
              (Nat.ne_of_lt (hps'_c.1 q hq))
        exact hnq.mul_left (hpq.pow_left k)
      have hfac' : ∀ q : ℕ, q.Prime → q ∣ m / (n * p ^ k) → q ∈ ps' := by
        intro q hq hqm
        have hdiv_eq : m / (n * p ^ k) = r / p ^ k := by
          dsimp only [r]
          rw [Nat.div_div_eq_div_mul]
        rw [hdiv_eq] at hqm
        have hqr : q ∣ r := dvd_trans hqm (Nat.div_dvd_of_dvd hpk_dvd)
        have hq_in : q ∈ p :: ps' := hfac q hq hqr
        rcases List.mem_cons.mp hq_in with rfl | hq'
        · exfalso
          exact Nat.not_dvd_ordCompl hp hr_pos.ne' hqm
        · exact hq'
      exact ih hps'_prime hps'_c.2 (n * p ^ k) ds_k
        (Nat.mul_pos hn (pow_pos hp.pos k)) hnpk_le hcop' hdsk_p hdsk_set hdsk_chk
        m hnpk_dvd hm1 hm2 hfac'
    · rw [hb] at hchk
      have hgt : 20000 < n * p := Nat.blt_eq.mp hb
      have hr_pos : 0 < m / n := Nat.div_pos (Nat.le_of_dvd (by omega) hnm) hn
      have hr1 : m / n = 1 := by
        by_contra hne
        have hmin := Nat.minFac_prime hne
        have hdvd := Nat.minFac_dvd (m / n)
        have hmem := hfac _ hmin hdvd
        have hle_p : p ≤ (m / n).minFac := by
          rcases List.mem_cons.mp hmem with h | h
          · exact h.symm.le
          · exact (hps'_c.1 _ h).le
        have h1 : n * p ≤ n * (m / n).minFac := Nat.mul_le_mul_left n hle_p
        have h2 : n * (m / n).minFac ≤ n * (m / n) :=
          Nat.mul_le_mul_left n (Nat.le_of_dvd hr_pos hdvd)
        rw [Nat.mul_div_cancel' hnm] at h2
        omega
      have hmn : m = n := by
        have := Nat.mul_div_cancel' hnm
        rw [hr1, mul_one] at this
        exact this.symm
      subst hmn
      have hblt : Nat.blt 5040 m = true := Nat.blt_eq.mpr hm1
      rw [hblt] at hchk
      exact ⟨ds, hds_p, hds_set, hchk⟩

private lemma pow2Divs_spec (e : ℕ) :
    (pow2Divs e).Pairwise (· < ·) ∧ (pow2Divs e).toFinset = (2 ^ e).divisors := by
  induction e with
  | zero =>
    refine ⟨by simp [pow2Divs], ?_⟩
    ext x; simp [pow2Divs]
  | succ e ih =>
    have hlt_all : ∀ x ∈ pow2Divs e, x < 2 ^ (e + 1) := by
      intro x hx
      have hdvd : x ∣ 2 ^ e := (Nat.mem_divisors.mp (ih.2 ▸ List.mem_toFinset.mpr hx)).1
      have hle : x ≤ 2 ^ e := Nat.le_of_dvd (pow_pos (by decide) e) hdvd
      have h2 : 2 ^ e < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self e)
      omega
    refine ⟨?_, ?_⟩
    · unfold pow2Divs
      rw [List.pairwise_append]
      exact ⟨ih.1, List.pairwise_singleton _ _, fun x hx y hy => by
        rw [List.mem_singleton.mp hy]; exact hlt_all x hx⟩
    · ext x
      simp only [pow2Divs, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.mem_union, Finset.mem_singleton, ih.2, Nat.mem_divisors]
      have hne : 2 ^ (e + 1) ≠ 0 := pow_ne_zero _ (by decide)
      constructor
      · rintro (⟨hd, _⟩ | rfl)
        · exact ⟨dvd_trans hd (Nat.pow_dvd_pow 2 (Nat.le_succ e)), hne⟩
        · exact ⟨dvd_refl _, hne⟩
      · rintro ⟨hd, _⟩
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.mp hlt), pow_ne_zero _ (by decide)⟩

private lemma mulPowSorted_spec {n p : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hp : p.Prime) (hcop : Nat.Coprime n p)
    (hds_p : ds.Pairwise (· < ·)) (hds_set : ds.toFinset = n.divisors) (f : ℕ) :
    (mulPowSorted p f ds).Pairwise (· < ·) ∧
      (mulPowSorted p f ds).toFinset = (n * p ^ f).divisors := by
  induction f with
  | zero =>
    simpa [mulPowSorted] using ⟨hds_p, hds_set⟩
  | succ f ih =>
    obtain ⟨hprev_p, hprev_set⟩ := ih
    have hpf1_pos : 0 < p ^ (f + 1) := pow_pos hp.pos (f + 1)
    have hscaled_p : (ds.map (· * p ^ (f + 1))).Pairwise (· < ·) :=
      List.pairwise_map.mpr (hds_p.imp fun hlt => Nat.mul_lt_mul_of_pos_right hlt hpf1_pos)
    have hscaled_mem : ∀ d, d ∈ ds.map (· * p ^ (f + 1)) ↔ ∃ a ∈ n.divisors, d = a * p ^ (f + 1) := by
      intro d
      simp only [List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, hds_set ▸ List.mem_toFinset.mpr ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, List.mem_toFinset.mp (hds_set.symm ▸ ha), rfl⟩
    have hdisj : ∀ x ∈ mulPowSorted p f ds, ∀ y ∈ ds.map (· * p ^ (f + 1)), x ≠ y := by
      intro x hx y hy hxy
      have hx_div : x ∈ (n * p ^ f).divisors := hprev_set ▸ List.mem_toFinset.mpr hx
      obtain ⟨i, hif, a, ha, rfl⟩ := (mem_divisors_mul_prime_pow hn hp hcop f x).mp hx_div
      obtain ⟨b, _, rfl⟩ := (hscaled_mem y).mp hy
      have hdiv_e : p ^ (f + 1) ∣ a * p ^ i := ⟨b, by linarith⟩
      have hsplit : p ^ (f + 1) = p ^ (f + 1 - i) * p ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hdiv_e
      have hdiv_a : p ^ (f + 1 - i) ∣ a := Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos i) hdiv_e
      have hp_dvd_a : p ∣ a := dvd_trans (dvd_pow_self p (by omega)) hdiv_a
      have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_a (Nat.mem_divisors.mp ha).1
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_n (dvd_refl p))
    obtain ⟨hnext_p, hnext_mem⟩ :=
      mergeSorted_spec (mulPowSorted p f ds) (ds.map (· * p ^ (f + 1))) hprev_p hscaled_p hdisj
    refine ⟨hnext_p, ?_⟩
    ext d
    rw [List.mem_toFinset, mulPowSorted, hnext_mem, ← List.mem_toFinset, hprev_set,
      mem_divisors_mul_prime_pow hn hp hcop f d, hscaled_mem,
      mem_divisors_mul_prime_pow hn hp hcop (f + 1) d]
    constructor
    · rintro (⟨i, hi, a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨i, Nat.le_succ_of_le hi, a, ha, rfl⟩
      · exact ⟨f + 1, le_rfl, a, ha, rfl⟩
    · rintro ⟨i, hi, a, ha, rfl⟩
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact Or.inr ⟨a, ha, rfl⟩
      · exact Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, a, ha, rfl⟩

private theorem solve_H1 : OMA.R_oeis_a330077_R1.H1 := by
  intro n hn1 hn2
  by_cases hbig : ∃ q : ℕ, q.Prime ∧ 139 < q ∧ q ∣ n
  · obtain ⟨q, hq, hqgt, hqn⟩ := hbig
    exact H_lt_of_large_prime hn1 hn2 hq hqgt hqn
  · push Not at hbig
    let e : ℕ := n.factorization 2
    let f : ℕ := n.factorization 3
    have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
    have h3f_dvd : 3 ^ f ∣ n := Nat.ordProj_dvd n 3
    have he : e ≤ 14 := by
      by_contra hgt
      have h15 : 15 ≤ e := by omega
      have h1 : 2 ^ 15 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) h15
      have h2 : 2 ^ e ≤ n := Nat.le_of_dvd (by omega) h2e_dvd
      have h3 : 2 ^ 15 = 32768 := by decide
      omega
    have hf : f ≤ 9 := by
      by_contra hgt
      have h10 : 10 ≤ f := by omega
      have h1 : 3 ^ 10 ≤ 3 ^ f := Nat.pow_le_pow_right (by decide) h10
      have h2 : 3 ^ f ≤ n := Nat.le_of_dvd (by omega) h3f_dvd
      have h3 : 3 ^ 10 = 59049 := by decide
      omega
    have hcop23 : Nat.Coprime (2 ^ e) (3 ^ f) := (by decide : Nat.Coprime 2 3).pow e f
    have h23_dvd : 2 ^ e * 3 ^ f ∣ n := hcop23.mul_dvd_of_dvd_of_dvd h2e_dvd h3f_dvd
    have h23_pos : 0 < 2 ^ e * 3 ^ f := Nat.mul_pos (pow_pos (by decide) e) (pow_pos (by decide) f)
    have h23_le : 2 ^ e * 3 ^ f ≤ 20000 := le_trans (Nat.le_of_dvd (by omega) h23_dvd) hn2
    have hchk_ef : checkEF e f = true := checkEF_all e f he hf
    unfold checkEF at hchk_ef
    dsimp only at hchk_ef
    have hblt_false : Nat.blt 20000 (2 ^ e * 3 ^ f) = false := by
      cases hb : Nat.blt 20000 (2 ^ e * 3 ^ f)
      · rfl
      · exact absurd (Nat.blt_eq.mp hb) (not_lt.mpr h23_le)
    rw [hblt_false] at hchk_ef
    obtain ⟨hpow2_p, hpow2_set⟩ := pow2Divs_spec e
    have hcop_2e_3 : Nat.Coprime (2 ^ e) 3 := (by decide : Nat.Coprime 2 3).pow_left e
    obtain ⟨hds_p, hds_set⟩ :=
      mulPowSorted_spec (pow_pos (by decide) e) Nat.prime_three hcop_2e_3 hpow2_p hpow2_set f
    have hcop_ps : ∀ q ∈ primes5to139, Nat.Coprime (2 ^ e * 3 ^ f) q := by
      intro q hq
      have hqp : q.Prime := primes5to139_prime q hq
      have hq3 : 3 < q := primes5to139_gt3 q hq
      have h2q : Nat.Coprime 2 q :=
        (hqp.coprime_iff_not_dvd.mpr fun hd =>
          absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
      have h3q : Nat.Coprime 3 q :=
        (hqp.coprime_iff_not_dvd.mpr fun hd =>
          absurd (Nat.le_of_dvd (by decide) hd) (by omega)).symm
      exact (h2q.pow_left e).mul_left (h3q.pow_left f)
    have hfac_ps : ∀ q : ℕ, q.Prime → q ∣ n / (2 ^ e * 3 ^ f) → q ∈ primes5to139 := by
      intro q hqp hqdvd
      have hqn : q ∣ n := dvd_trans hqdvd (Nat.div_dvd_of_dvd h23_dvd)
      have hq139 : q ≤ 139 := by
        by_contra hgt
        exact hbig q hqp (by omega) hqn
      have hq2 : q ≠ 2 := by
        rintro rfl
        have hdiv_eq : n / (2 ^ e * 3 ^ f) = (n / 2 ^ e) / 3 ^ f := by
          rw [Nat.div_div_eq_div_mul]
        rw [hdiv_eq] at hqdvd
        have h3_dvd_rem : 3 ^ f ∣ n / 2 ^ e := by
          have : 2 ^ e * 3 ^ f ∣ 2 ^ e * (n / 2 ^ e) := by
            rwa [Nat.mul_div_cancel' h2e_dvd]
          exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) e) this
        have h2_dvd : 2 ∣ n / 2 ^ e := dvd_trans hqdvd (Nat.div_dvd_of_dvd h3_dvd_rem)
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) h2_dvd
      have hq3 : q ≠ 3 := by
        rintro rfl
        have hdiv_eq : n / (2 ^ e * 3 ^ f) = (n / 3 ^ f) / 2 ^ e := by
          rw [mul_comm, Nat.div_div_eq_div_mul]
        rw [hdiv_eq] at hqdvd
        have h2_dvd_rem : 2 ^ e ∣ n / 3 ^ f := by
          have : 3 ^ f * 2 ^ e ∣ 3 ^ f * (n / 3 ^ f) := by
            rw [Nat.mul_div_cancel' h3f_dvd, mul_comm]; exact h23_dvd
          exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) f) this
        have h3_dvd : 3 ∣ n / 3 ^ f := dvd_trans hqdvd (Nat.div_dvd_of_dvd h2_dvd_rem)
        exact Nat.not_dvd_ordCompl Nat.prime_three (by omega) h3_dvd
      exact prime_le_139_mem q (Finset.mem_range.mpr (by omega)) hqp hq2 hq3
    obtain ⟨ds_n, hdsn_p, hdsn_set, hdsn_chk⟩ :=
      checkSmooth_sound primes5to139 primes5to139_prime primes5to139_sorted
        (2 ^ e * 3 ^ f) (mulPowSorted 3 f (pow2Divs e))
        h23_pos h23_le hcop_ps hds_p hds_set hchk_ef
        n h23_dvd hn1 hn2 hfac_ps
    exact H_lt_of_checkRow hdsn_p hdsn_set hdsn_chk

end OEIS_A330077_H1

theorem OMA.solution : OMA.R_oeis_a330077_R1.H1 := OEIS_A330077_H1.solve_H1
