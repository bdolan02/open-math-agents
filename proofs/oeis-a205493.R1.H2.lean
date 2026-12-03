import OMAReductions.R_oeis_a205493_R1

-- Step oeis-a205493.R1.H2: hypothesis H2 of reduction oeis-a205493.R1
-- Credit: @bdolan02
-- OEIS A205493 (L. Edson Jeffery, Jan 2012; formal statement by Sudharsan Rajendiran);
-- zig-zag Eulerian big-return interpretation: T. Kyle Petersen & Yan Zhuang (arXiv:2403.07181);
-- reduction oeis-a205493.R1 (PR #156840); classical Stanley P-partition theorem.

/-!
# Coefficient Identity for Three Big Returns in Up-Down Permutations (`oeis-a205493.R1.H2`)

Proves `OMA.R_oeis_a205493_R1.H2`:
```lean
∀ n : ℕ, (a n : ℝ) =
  (weakCount (n + 5) 4 : ℝ) - ((n + 6).choose 1 : ℝ) * weakCount (n + 5) 3 +
    ((n + 6).choose 2 : ℝ) * weakCount (n + 5) 2 -
    ((n + 6).choose 3 : ℝ) * weakCount (n + 5) 1
```
via Stanley's Fundamental Theorem of P-partitions specialized to the zig-zag fence poset:
1. Naturally labels `Fin L` by the adjacent-pair involution `fenceLabel L` swapping
   `(1, 2), (3, 4), ...` (zero-based).
2. Establishes a bijection between weak alternating words `f : Fin L → Fin m` and pairs
   `(σ, g)` where `σ : Equiv.Perm (Fin L)` is up-down (`IsUpDown σ`) and `g : Fin L → Fin m`
   is weakly increasing with a strict rise at every big return of `σ`.
3. Counts valid `g` for fixed `σ` with `k = bigReturns σ` by stars and bars
   (`(L + m - 1 - k).choose L`), yielding
   `weakCount L m = ∑ k < L, T L k * (L + m - 1 - k).choose L`.
4. Extracts `a n = T (n + 5) 3` from `m = 1, 2, 3, 4` via the alternating binomial sum.
-/

namespace OEISA205493H2

open OMA.S_oeis_a205493
open scoped Classical

/-- Local transparent copy of `weakCount` matching `OMA.R_oeis_a205493_R1.weakCount`. -/
private def localWeakCount (L m : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin L → Fin m =>
    ∀ i j : Fin L, j.val = i.val + 1 →
      (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)).card

/-! ### Part 1: Natural labeling of the zig-zag fence poset -/

private def fenceLabelVal (L i : ℕ) : ℕ :=
  if Odd i ∧ i + 1 < L then i + 1
  else if Even i ∧ 0 < i then i - 1
  else i

private lemma fenceLabelVal_lt {L i : ℕ} (hi : i < L) : fenceLabelVal L i < L := by
  unfold fenceLabelVal
  split_ifs <;> omega

private def fenceLabel (L : ℕ) (i : Fin L) : Fin L :=
  ⟨fenceLabelVal L i.val, fenceLabelVal_lt i.isLt⟩

private lemma fenceLabelVal_bounds (L i : ℕ) :
    fenceLabelVal L i ≤ i + 1 ∧ i ≤ fenceLabelVal L i + 1 := by
  unfold fenceLabelVal
  split_ifs <;> omega

private lemma fenceLabel_involutive (L : ℕ) (i : Fin L) :
    fenceLabel L (fenceLabel L i) = i := by
  apply Fin.ext
  change fenceLabelVal L (fenceLabelVal L i.val) = i.val
  have hi := i.isLt
  unfold fenceLabelVal
  by_cases h1 : Odd i.val ∧ i.val + 1 < L
  · have hev : Even (i.val + 1) := h1.1.add_one
    have hnotodd : ¬ Odd (i.val + 1) := Nat.not_odd_iff_even.mpr hev
    simp [h1, hnotodd, hev]
  · by_cases h2 : Even i.val ∧ 0 < i.val
    · have hodd : Odd (i.val - 1) := by
        rcases h2.1 with ⟨t, ht⟩
        refine ⟨t - 1, ?_⟩; omega
      have hlt : i.val - 1 + 1 < L := by omega
      simp [h1, h2, hodd, hlt]
      omega
    · simp [h1, h2]

private lemma fenceLabel_injective (L : ℕ) : Function.Injective (fenceLabel L) :=
  Function.LeftInverse.injective (fenceLabel_involutive L)

private lemma fenceLabel_step {L : ℕ} {i j : Fin L} (hij : j.val = i.val + 1) :
    (Even i.val → fenceLabel L i < fenceLabel L j) ∧
    (Odd i.val → fenceLabel L j < fenceLabel L i) := by
  have hj := j.isLt
  constructor
  · intro hev
    change fenceLabelVal L i.val < fenceLabelVal L j.val
    have hnotodd : ¬ Odd i.val := Nat.not_odd_iff_even.mpr hev
    have hjodd : Odd j.val := by rw [hij]; exact hev.add_one
    have hjnotev : ¬ Even j.val := Nat.not_even_iff_odd.mpr hjodd
    unfold fenceLabelVal
    simp only [hnotodd, false_and, ↓reduceIte, hev, true_and, hjodd, hjnotev]
    split_ifs <;> omega
  · intro hodd
    change fenceLabelVal L j.val < fenceLabelVal L i.val
    have hjev : Even j.val := by rw [hij]; exact hodd.add_one
    have hjnotodd : ¬ Odd j.val := Nat.not_odd_iff_even.mpr hjev
    have hi1 : i.val + 1 < L := by omega
    have hj0 : 0 < j.val := by omega
    unfold fenceLabelVal
    simp only [hodd, hi1, and_self, ↓reduceIte, hjnotodd, false_and, hjev, hj0]
    omega

/-- For an up-down permutation `σ`, a label descent `(r, r+1)` under `fenceLabel` occurs
precisely at a big return `(σ.symm r').val + 1 < (σ.symm r).val`. -/
private lemma fenceLabel_lt_iff_bigReturn {L : ℕ} {σ : Equiv.Perm (Fin L)} (hσ : IsUpDown σ)
    {r r' : Fin L} (hrr' : r'.val = r.val + 1) :
    fenceLabel L (σ.symm r') < fenceLabel L (σ.symm r) ↔
      (σ.symm r').val + 1 < (σ.symm r).val := by
  set u := σ.symm r
  set v := σ.symm r'
  have huv_ne : u ≠ v := fun h => by
    have := congrArg σ h
    simp only [u, v, Equiv.apply_symm_apply] at this
    have := congrArg Fin.val this
    omega
  have hlt_of_far : ∀ a b : Fin L, a.val + 1 < b.val → fenceLabel L a < fenceLabel L b := by
    intro a b hab
    have h1 := (fenceLabelVal_bounds L a.val).1
    have h2 := (fenceLabelVal_bounds L b.val).2
    have hne : fenceLabel L a ≠ fenceLabel L b := fun h => by
      have := fenceLabel_injective L h
      have := congrArg Fin.val this
      omega
    have hne_val : fenceLabelVal L a.val ≠ fenceLabelVal L b.val := fun h => hne (Fin.ext h)
    change fenceLabelVal L a.val < fenceLabelVal L b.val
    omega
  constructor
  · intro hfl
    by_contra hle
    have hcases : u.val = v.val + 1 ∨ v.val = u.val + 1 ∨ u.val + 1 < v.val := by
      have : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
      omega
    rcases hcases with h1 | h2 | h3
    · rcases Nat.even_or_odd v.val with hev | hodd
      · have hup := (hσ v u h1).1 hev
        simp only [u, v, Equiv.apply_symm_apply] at hup
        exact absurd hup (not_lt.mpr (by change r.val ≤ r'.val; omega))
      · have hstep := (fenceLabel_step h1).2 hodd
        exact absurd hfl (not_lt.mpr hstep.le)
    · rcases Nat.even_or_odd u.val with hev | hodd
      · have hstep := (fenceLabel_step h2).1 hev
        exact absurd hfl (not_lt.mpr hstep.le)
      · have hdn := (hσ u v h2).2 hodd
        simp only [u, v, Equiv.apply_symm_apply] at hdn
        exact absurd hdn (not_lt.mpr (by change r.val ≤ r'.val; omega))
    · exact absurd hfl (not_lt.mpr (hlt_of_far u v h3).le)
  · exact hlt_of_far v u

/-! ### Part 2: Canonical sorting permutation and P-partition bijection -/

private def keyVal {L m : ℕ} (f : Fin L → Fin m) (i : Fin L) : ℕ :=
  (f i).val * L + (fenceLabel L i).val

private lemma keyVal_lt_iff {L m : ℕ} (f : Fin L → Fin m) (i j : Fin L) :
    keyVal f i < keyVal f j ↔ f i < f j ∨ (f i = f j ∧ fenceLabel L i < fenceLabel L j) := by
  have hi := (fenceLabel L i).isLt
  have hj := (fenceLabel L j).isLt
  unfold keyVal
  constructor
  · intro hlt
    by_cases hfeq : f i = f j
    · right; exact ⟨hfeq, by rw [hfeq] at hlt; change (fenceLabel L i).val < (fenceLabel L j).val; omega⟩
    · left
      by_contra hge
      have hgt : (f j).val < (f i).val := by
        have hne : (f i).val ≠ (f j).val := fun h => hfeq (Fin.ext h)
        have : (f j).val ≤ (f i).val := not_lt.mp hge
        omega
      have : (f j).val * L + L ≤ (f i).val * L := by
        have := Nat.mul_le_mul_right L (show (f j).val + 1 ≤ (f i).val by omega)
        linarith
      omega
  · rintro (hlt | ⟨hfeq, hfl⟩)
    · have : (f i).val * L + L ≤ (f j).val * L := by
        have := Nat.mul_le_mul_right L (show (f i).val + 1 ≤ (f j).val by exact hlt)
        linarith
      omega
    · rw [hfeq]
      have : (fenceLabel L i).val < (fenceLabel L j).val := hfl
      omega

private lemma keyVal_injective {L m : ℕ} (f : Fin L → Fin m) : Function.Injective (keyVal f) := by
  intro i j hij
  have h1 : ¬ keyVal f i < keyVal f j := by omega
  have h2 : ¬ keyVal f j < keyVal f i := by omega
  rw [keyVal_lt_iff] at h1 h2
  have hfeq : f i = f j := le_antisymm (not_lt.mp fun h => h2 (.inl h)) (not_lt.mp fun h => h1 (.inl h))
  have hfl : fenceLabel L i = fenceLabel L j :=
    le_antisymm (not_lt.mp fun h => h2 (.inr ⟨hfeq.symm, h⟩)) (not_lt.mp fun h => h1 (.inr ⟨hfeq, h⟩))
  exact fenceLabel_injective L hfl

private def sortRank {L m : ℕ} (f : Fin L → Fin m) (i : Fin L) : Fin L :=
  ⟨(Finset.univ.filter fun j : Fin L => keyVal f j < keyVal f i).card, by
    have hss : (Finset.univ.filter fun j : Fin L => keyVal f j < keyVal f i) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hi : i ∈ Finset.univ.filter (fun j : Fin L => keyVal f j < keyVal f i) := by
        rw [heq]; exact Finset.mem_univ i
      simp at hi
    simpa using Finset.card_lt_card hss⟩

private lemma sortRank_lt_iff {L m : ℕ} (f : Fin L → Fin m) (i j : Fin L) :
    sortRank f i < sortRank f j ↔ keyVal f i < keyVal f j := by
  have hfwd : ∀ a b : Fin L, keyVal f a < keyVal f b → sortRank f a < sortRank f b := by
    intro a b hab
    change (Finset.univ.filter fun x : Fin L => keyVal f x < keyVal f a).card <
      (Finset.univ.filter fun x : Fin L => keyVal f x < keyVal f b).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [hab], by simp⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_trans hx hab
  constructor
  · intro hlt
    rcases lt_trichotomy (keyVal f i) (keyVal f j) with h | h | h
    · exact h
    · exfalso; have := keyVal_injective f h; subst this; exact lt_irrefl _ hlt
    · exact absurd (lt_trans hlt (hfwd j i h)) (lt_irrefl _)
  · exact hfwd i j

private lemma sortRank_injective {L m : ℕ} (f : Fin L → Fin m) : Function.Injective (sortRank f) := by
  intro i j hij
  have h1 : ¬ sortRank f i < sortRank f j := by rw [hij]; exact lt_irrefl _
  have h2 : ¬ sortRank f j < sortRank f i := by rw [hij]; exact lt_irrefl _
  rw [sortRank_lt_iff] at h1 h2
  exact keyVal_injective f (le_antisymm (not_lt.mp h2) (not_lt.mp h1))

private noncomputable def sortPerm {L m : ℕ} (f : Fin L → Fin m) : Equiv.Perm (Fin L) :=
  Equiv.ofBijective (sortRank f) (Finite.injective_iff_bijective.mp (sortRank_injective f))

private lemma sortPerm_lt_iff {L m : ℕ} (f : Fin L → Fin m) (i j : Fin L) :
    sortPerm f i < sortPerm f j ↔
      f i < f j ∨ (f i = f j ∧ fenceLabel L i < fenceLabel L j) := by
  change sortRank f i < sortRank f j ↔ _
  rw [sortRank_lt_iff, keyVal_lt_iff]

private lemma sortPerm_unique {L m : ℕ} {f : Fin L → Fin m} {σ : Equiv.Perm (Fin L)}
    (h : ∀ i j : Fin L, σ i < σ j →
      f i < f j ∨ (f i = f j ∧ fenceLabel L i < fenceLabel L j)) :
    sortPerm f = σ := by
  have hiff : ∀ i j : Fin L, sortPerm f i < sortPerm f j ↔ σ i < σ j := by
    intro i j
    rw [sortPerm_lt_iff]
    constructor
    · intro hlt
      rcases lt_trichotomy (σ i) (σ j) with h1 | h1 | h1
      · exact h1
      · exfalso
        have hij := σ.injective h1
        subst hij
        rcases hlt with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      · exfalso
        have hrev := h j i h1
        rcases hlt with hlt | ⟨heq, hlt⟩ <;> rcases hrev with hrev | ⟨heq', hrev⟩
        · exact lt_asymm hlt hrev
        · rw [heq'] at hlt; exact lt_irrefl _ hlt
        · rw [heq] at hrev; exact lt_irrefl _ hrev
        · exact lt_asymm hlt hrev
    · exact h i j
  ext i
  have hcard : ∀ x : Fin L, (Finset.univ.filter fun y : Fin L => σ y < σ x).card = (σ x).val := by
    intro x
    have hbij : (Finset.univ.filter fun y : Fin L => σ y < σ x).card =
        (Finset.univ.filter fun r : Fin L => r < σ x).card := by
      refine Finset.card_bij (fun y _ => σ y) (fun y hy => by simpa using hy)
        (fun y1 _ y2 _ heq => σ.injective heq)
        (fun r hr => ⟨σ.symm r, by simpa using hr, by simp⟩)
    rw [hbij]
    have hfin : (Finset.univ.filter fun r : Fin L => r < σ x).card = (σ x).val := by
      have hbij2 : (Finset.univ.filter fun r : Fin L => r < σ x).card = (Finset.range (σ x).val).card := by
        refine Finset.card_bij (fun r _ => r.val)
          (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
          (fun r1 _ r2 _ heq => Fin.ext heq)
          (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) (σ x).isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbij2, Finset.card_range]
    exact hfin
  change (Finset.univ.filter fun j : Fin L => keyVal f j < keyVal f i).card = (σ i).val
  rw [← hcard i]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← sortRank_lt_iff]
  exact hiff j i

private def WeakWords (L m : ℕ) : Finset (Fin L → Fin m) :=
  Finset.univ.filter fun f : Fin L → Fin m =>
    ∀ i j : Fin L, j.val = i.val + 1 → (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)

private def UpDownPerms (L : ℕ) : Finset (Equiv.Perm (Fin L)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin L) => IsUpDown σ

private def ValidG {L : ℕ} (σ : Equiv.Perm (Fin L)) (m : ℕ) : Finset (Fin L → Fin m) :=
  Finset.univ.filter fun g : Fin L → Fin m =>
    Monotone g ∧
    ∀ r r' : Fin L, r'.val = r.val + 1 → (σ.symm r').val + 1 < (σ.symm r).val → g r < g r'

private lemma weakCount_eq_sum_validG (L m : ℕ) :
    localWeakCount L m = ∑ σ ∈ UpDownPerms L, (ValidG σ m).card := by
  change (WeakWords L m).card = _
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun f _ => (⟨sortPerm f, fun r => f ((sortPerm f).symm r)⟩ : Σ _ : Equiv.Perm (Fin L), Fin L → Fin m))
    ?_ ?_ ?_
  · intro f hf
    simp only [WeakWords, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [Finset.mem_sigma, UpDownPerms, ValidG, Finset.mem_filter, Finset.mem_univ, true_and]
    have hud : IsUpDown (sortPerm f) := by
      intro i j hij
      constructor
      · intro hev
        rw [sortPerm_lt_iff]
        have hle := (hf i j hij).1 hev
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact .inl hlt
        · exact .inr ⟨heq, (fenceLabel_step hij).1 hev⟩
      · intro hodd
        rw [sortPerm_lt_iff]
        have hle := (hf i j hij).2 hodd
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact .inl hlt
        · exact .inr ⟨heq, (fenceLabel_step hij).2 hodd⟩
    refine ⟨hud, ?_, ?_⟩
    · intro r1 r2 hr
      rcases lt_or_eq_of_le hr with hlt | rfl
      · have hsp : sortPerm f ((sortPerm f).symm r1) < sortPerm f ((sortPerm f).symm r2) := by
          simpa using hlt
        rw [sortPerm_lt_iff] at hsp
        rcases hsp with h | ⟨heq, _⟩
        · exact h.le
        · exact heq.le
      · exact le_rfl
    · intro r r' hrr' hbr
      have hsp : sortPerm f ((sortPerm f).symm r) < sortPerm f ((sortPerm f).symm r') := by
        simp only [Equiv.apply_symm_apply]
        change r.val < r'.val; omega
      rw [sortPerm_lt_iff] at hsp
      have hfl := (fenceLabel_lt_iff_bigReturn hud hrr').mpr hbr
      rcases hsp with hlt | ⟨_, hbad⟩
      · exact hlt
      · exact absurd hfl (not_lt.mpr hbad.le)
  · intro f1 _ f2 _ heq
    have hσ : sortPerm f1 = sortPerm f2 := congrArg Sigma.fst heq
    have hg : (fun r => f1 ((sortPerm f1).symm r)) = (fun r => f2 ((sortPerm f2).symm r)) :=
      congrArg Sigma.snd heq
    funext i
    have := congrFun hg (sortPerm f1 i)
    simpa [hσ] using this
  · rintro ⟨σ, g⟩ hmem
    simp only [Finset.mem_sigma, UpDownPerms, ValidG, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨hud, hmono, hstrict⟩
    let f : Fin L → Fin m := fun i => g (σ i)
    have hf_mem : f ∈ WeakWords L m := by
      simp only [WeakWords, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij
      exact ⟨fun hev => hmono ((hud i j hij).1 hev).le, fun hodd => hmono ((hud i j hij).2 hodd).le⟩
    have hsp : sortPerm f = σ := by
      apply sortPerm_unique
      intro i j hij
      have hle : g (σ i) ≤ g (σ j) := hmono hij.le
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact .inl hlt
      · right
        refine ⟨heq, ?_⟩
        -- Along the flat interval [σ i, σ j], no step can be a big return, so fenceLabel increases at each step.
        have hstep : ∀ d : ℕ, ∀ hlt : (σ i).val + d < L, (σ i).val + d ≤ (σ j).val →
            fenceLabel L (σ.symm ⟨(σ i).val, (σ i).isLt⟩) ≤
              fenceLabel L (σ.symm ⟨(σ i).val + d, hlt⟩) ∧
            (0 < d → fenceLabel L (σ.symm ⟨(σ i).val, (σ i).isLt⟩) <
              fenceLabel L (σ.symm ⟨(σ i).val + d, hlt⟩)) := by
          intro d
          induction d with
          | zero =>
            intro hlt _
            exact ⟨le_rfl, fun h => by omega⟩
          | succ d ih =>
            intro hlt hle_j
            have hlt' : (σ i).val + d < L := by omega
            obtain ⟨ihle, _⟩ := ih hlt' (by omega)
            let r : Fin L := ⟨(σ i).val + d, hlt'⟩
            let r' : Fin L := ⟨(σ i).val + d + 1, hlt⟩
            have hrr' : r'.val = r.val + 1 := rfl
            have hgr_eq : g r = g r' := by
              have h1 : g (σ i) ≤ g r := hmono (by change (σ i).val ≤ (σ i).val + d; omega)
              have h2 : g r ≤ g r' := hmono (by change (σ i).val + d ≤ (σ i).val + d + 1; omega)
              have h3 : g r' ≤ g (σ j) := hmono (by change (σ i).val + d + 1 ≤ (σ j).val; omega)
              exact le_antisymm h2 (by rw [← heq] at h3; exact le_trans h3 h1)
            have hnotbr : ¬ ((σ.symm r').val + 1 < (σ.symm r).val) := fun hbr =>
              ne_of_lt (hstrict r r' hrr' hbr) hgr_eq
            have hnotfl : ¬ (fenceLabel L (σ.symm r') < fenceLabel L (σ.symm r)) :=
              fun h => hnotbr ((fenceLabel_lt_iff_bigReturn hud hrr').mp h)
            have hne_fl : fenceLabel L (σ.symm r) ≠ fenceLabel L (σ.symm r') := fun h => by
              have := σ.symm.injective (fenceLabel_injective L h)
              have := congrArg Fin.val this
              change (σ i).val + d = (σ i).val + d + 1 at this
              omega
            have hfl_lt : fenceLabel L (σ.symm r) < fenceLabel L (σ.symm r') :=
              lt_of_le_of_ne (not_lt.mp hnotfl) hne_fl
            have hlt_all := lt_of_le_of_lt ihle hfl_lt
            exact ⟨hlt_all.le, fun _ => hlt_all⟩
        have hd_pos : 0 < (σ j).val - (σ i).val := by
          have : (σ i).val < (σ j).val := hij; omega
        have hsum : (σ i).val + ((σ j).val - (σ i).val) = (σ j).val := by
          have : (σ i).val < (σ j).val := hij; omega
        have hres := (hstep ((σ j).val - (σ i).val) (by omega) (by omega)).2 hd_pos
        have hi_eq : (⟨(σ i).val, (σ i).isLt⟩ : Fin L) = σ i := Fin.ext rfl
        have hj_eq : (⟨(σ i).val + ((σ j).val - (σ i).val), by omega⟩ : Fin L) = σ j := Fin.ext hsum
        rw [hi_eq, hj_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hres
        exact hres
    refine ⟨f, hf_mem, Sigma.ext hsp (heq_of_eq ?_)⟩
    funext r
    change f ((sortPerm f).symm r) = g r
    rw [hsp]
    simp [f]

/-! ### Part 3: Stars-and-bars cardinality of `ValidG σ m` -/

private def isBR {L : ℕ} (σ : Equiv.Perm (Fin L)) (r : ℕ) : Prop :=
  ∃ (h1 : r < L) (h2 : r + 1 < L), (σ.symm ⟨r + 1, h2⟩).val + 1 < (σ.symm ⟨r, h1⟩).val

private noncomputable def brBefore {L : ℕ} (σ : Equiv.Perm (Fin L)) (r : ℕ) : ℕ :=
  ((Finset.range r).filter (isBR σ)).card

private lemma brBefore_zero {L : ℕ} (σ : Equiv.Perm (Fin L)) : brBefore σ 0 = 0 := by
  simp [brBefore]

private lemma brBefore_succ {L : ℕ} (σ : Equiv.Perm (Fin L)) (r : ℕ) :
    brBefore σ (r + 1) = brBefore σ r + if isBR σ r then 1 else 0 := by
  unfold brBefore
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private lemma brBefore_le_self {L : ℕ} (σ : Equiv.Perm (Fin L)) (r : ℕ) :
    brBefore σ r ≤ r := by
  unfold brBefore
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma brBefore_end_eq_bigReturns {L : ℕ} (hL : 1 ≤ L) (σ : Equiv.Perm (Fin L)) :
    brBefore σ (L - 1) = bigReturns σ := by
  unfold brBefore bigReturns
  refine Finset.card_bij
    (fun r hr =>
      let h1 : r < L := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1; omega
      let h2 : r + 1 < L := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1; omega
      (⟨r, h1⟩, ⟨r + 1, h2⟩))
    ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, isBR] at hr
    rcases hr with ⟨hrlt, ⟨_, _, hbr⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hbr⟩
  · intro r1 _ r2 _ heq
    have := congrArg (fun p : Fin L × Fin L => p.1.val) heq
    simpa using this
  · rintro ⟨p1, p2⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hp2, hbr⟩
    have h1 : p1.val < L - 1 := by omega
    refine ⟨p1.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range, isBR]
      refine ⟨h1, p1.isLt, by omega, ?_⟩
      have heq2 : (⟨p1.val + 1, by omega⟩ : Fin L) = p2 := Fin.ext hp2.symm
      rw [heq2]; exact hbr
    · apply Prod.ext
      · exact Fin.ext rfl
      · exact Fin.ext hp2.symm

private lemma bigReturns_lt {L : ℕ} (hL : 1 ≤ L) (σ : Equiv.Perm (Fin L)) :
    bigReturns σ < L := by
  rw [← brBefore_end_eq_bigReturns hL σ]
  have := brBefore_le_self σ (L - 1)
  omega

private lemma validG_sub_mono {L m : ℕ} {σ : Equiv.Perm (Fin L)} {g : Fin L → Fin m}
    (hg : g ∈ ValidG σ m) :
    (∀ r : Fin L, brBefore σ r.val ≤ (g r).val) ∧
    (∀ r1 r2 : Fin L, r1 ≤ r2 →
      (g r1).val - brBefore σ r1.val ≤ (g r2).val - brBefore σ r2.val) := by
  simp only [ValidG, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with ⟨hmono, hstrict⟩
  have hstep : ∀ r : ℕ, ∀ h2 : r + 1 < L,
      (g ⟨r, by omega⟩).val + (if isBR σ r then 1 else 0) ≤ (g ⟨r + 1, h2⟩).val := by
    intro r h2
    split_ifs with hbr
    · rcases hbr with ⟨h1, h2', hlt⟩
      exact hstrict ⟨r, h1⟩ ⟨r + 1, h2'⟩ rfl hlt
    · exact hmono (show (⟨r, by omega⟩ : Fin L) ≤ ⟨r + 1, h2⟩ by change r ≤ r + 1; omega)
  have hdiff : ∀ d r : ℕ, ∀ h : r + d < L,
      brBefore σ (r + d) - brBefore σ r + (g ⟨r, by omega⟩).val ≤ (g ⟨r + d, h⟩).val := by
    intro d
    induction d with
    | zero => intro r h; simp
    | succ d ih =>
      intro r h
      have h1 := ih r (by omega)
      have h2 := hstep (r + d) (by omega)
      have hbr_s := brBefore_succ σ (r + d)
      have hbr_mono : brBefore σ r ≤ brBefore σ (r + d) := by
        unfold brBefore
        apply Finset.card_le_card
        exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))
      have heq_fin : (⟨r + (d + 1), h⟩ : Fin L) = ⟨(r + d) + 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have heq_br : brBefore σ (r + (d + 1)) = brBefore σ ((r + d) + 1) :=
        congrArg (brBefore σ) (by omega)
      rw [heq_fin, heq_br]
      omega
  constructor
  · intro r
    have h0 := hdiff r.val 0 (by simp [r.isLt])
    simp only [Nat.zero_add, brBefore_zero, Nat.sub_zero] at h0
    have hr_eq : (⟨r.val, by simp [r.isLt]⟩ : Fin L) = r := Fin.ext rfl
    rw [hr_eq] at h0
    omega
  · intro r1 r2 hle
    have hsum : r1.val + (r2.val - r1.val) = r2.val := by
      have : r1.val ≤ r2.val := hle; omega
    have h1 := hdiff (r2.val - r1.val) r1.val (by
      have := r2.isLt; omega)
    have h1' : brBefore σ r2.val - brBefore σ r1.val + (g r1).val ≤ (g r2).val := by
      have hbr_eq : brBefore σ (r1.val + (r2.val - r1.val)) = brBefore σ r2.val :=
        congrArg (brBefore σ) hsum
      have hr2_eq : (⟨r1.val + (r2.val - r1.val), by have := r2.isLt; omega⟩ : Fin L) = r2 :=
        Fin.ext hsum
      have hr1_eq : (⟨r1.val, by have := r1.isLt; omega⟩ : Fin L) = r1 := Fin.ext rfl
      rw [hbr_eq, hr2_eq, hr1_eq] at h1
      exact h1
    have hbr_mono : brBefore σ r1.val ≤ brBefore σ r2.val := by
      unfold brBefore
      apply Finset.card_le_card
      exact Finset.filter_subset_filter _ (Finset.range_mono hle)
    have hbr_le1 : brBefore σ r1.val ≤ (g r1).val := by
      have h0 := hdiff r1.val 0 (by simp [r1.isLt])
      simp only [Nat.zero_add, brBefore_zero, Nat.sub_zero] at h0
      have hr1_eq : (⟨r1.val, by simp [r1.isLt]⟩ : Fin L) = r1 := Fin.ext rfl
      rw [hr1_eq] at h0
      omega
    omega

private lemma strictMono_bounds {L N : ℕ} {e : Fin L → Fin N} (he : StrictMono e) :
    ∀ r : Fin L, r.val ≤ (e r).val ∧ (e r).val + (L - 1 - r.val) < N := by
  have h1 : ∀ r : ℕ, ∀ hr : r < L, r ≤ (e ⟨r, hr⟩).val := by
    intro r
    induction r with
    | zero => intro _; omega
    | succ r ih =>
      intro hr
      have hlt : (e ⟨r, by omega⟩).val < (e ⟨r + 1, hr⟩).val := he (by change r < r + 1; omega)
      have := ih (by omega)
      omega
  have h2 : ∀ d : ℕ, ∀ hr : L - 1 - d < L, d ≤ L - 1 →
      (e ⟨L - 1 - d, hr⟩).val + d < N := by
    intro d
    induction d with
    | zero => intro hr _; simp [(e ⟨L - 1, hr⟩).isLt]
    | succ d ih =>
      intro hr hd
      have hr' : L - 1 - d < L := by omega
      have hlt : (e ⟨L - 1 - (d + 1), hr⟩).val < (e ⟨L - 1 - d, hr'⟩).val :=
        he (by change L - 1 - (d + 1) < L - 1 - d; omega)
      have := ih hr' (by omega)
      omega
  intro r
  refine ⟨h1 r.val r.isLt, ?_⟩
  have hrlt := r.isLt
  have h := h2 (L - 1 - r.val) (by omega) (by omega)
  have heq : (⟨L - 1 - (L - 1 - r.val), by omega⟩ : Fin L) = r := by
    apply Fin.ext; dsimp; omega
  rw [heq] at h
  exact h

private lemma strictMono_eq_of_image_eq {L N : ℕ} {e1 e2 : Fin L → Fin N}
    (h1 : StrictMono e1) (h2 : StrictMono e2)
    (himg : Finset.univ.image e1 = Finset.univ.image e2) : e1 = e2 := by
  have haux : ∀ r : ℕ, ∀ hr : r < L, e1 ⟨r, hr⟩ = e2 ⟨r, hr⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      have hmem1 : e1 ⟨r, hr⟩ ∈ Finset.univ.image e2 := by
        rw [← himg]; exact Finset.mem_image_of_mem e1 (Finset.mem_univ _)
      rcases Finset.mem_image.mp hmem1 with ⟨j, _, hj⟩
      have hj_ge : r ≤ j.val := by
        by_contra! hlt
        have heq_j : e1 j = e2 j := by simpa using ih j.val hlt j.isLt
        have hlt1 : e1 j < e1 ⟨r, hr⟩ := h1 (show j < ⟨r, hr⟩ from hlt)
        rw [heq_j, hj] at hlt1
        exact lt_irrefl _ hlt1
      have hle1 : e2 ⟨r, hr⟩ ≤ e1 ⟨r, hr⟩ := by
        rw [← hj]; exact h2.monotone (show (⟨r, hr⟩ : Fin L) ≤ j from hj_ge)
      have hmem2 : e2 ⟨r, hr⟩ ∈ Finset.univ.image e1 := by
        rw [himg]; exact Finset.mem_image_of_mem e2 (Finset.mem_univ _)
      rcases Finset.mem_image.mp hmem2 with ⟨i, _, hi⟩
      have hi_ge : r ≤ i.val := by
        by_contra! hlt
        have heq_i : e1 i = e2 i := by simpa using ih i.val hlt i.isLt
        have hlt2 : e2 i < e2 ⟨r, hr⟩ := h2 (show i < ⟨r, hr⟩ from hlt)
        rw [← heq_i, hi] at hlt2
        exact lt_irrefl _ hlt2
      have hle2 : e1 ⟨r, hr⟩ ≤ e2 ⟨r, hr⟩ := by
        rw [← hi]; exact h1.monotone (show (⟨r, hr⟩ : Fin L) ≤ i from hi_ge)
      exact le_antisymm hle2 hle1
  funext r
  exact haux r.val r.isLt

private lemma card_validG_eq_choose {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin L)) :
    (ValidG σ m).card = (L + m - 1 - bigReturns σ).choose L := by
  set k := bigReturns σ
  have hk_lt : k < L := bigReturns_lt hL σ
  by_cases hmk : m ≤ k
  · have hchoose : (L + m - 1 - k).choose L = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hchoose, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro g hg
    have hge := (validG_sub_mono hg).1 ⟨L - 1, by omega⟩
    rw [brBefore_end_eq_bigReturns hL σ] at hge
    have hlt := (g ⟨L - 1, by omega⟩).isLt
    omega
  · set N := L + m - 1 - k
    have hLN : L ≤ N := by omega
    rw [show N.choose L = (Finset.powersetCard L (Finset.univ : Finset (Fin N))).card by
      simp [Finset.card_powersetCard]]
    have hval_lt : ∀ g ∈ ValidG σ m, ∀ r : Fin L,
        (g r).val + r.val - brBefore σ r.val < N := by
      intro g hg r
      obtain ⟨hbr_le, hsub_mono⟩ := validG_sub_mono hg
      have htop := hsub_mono r ⟨L - 1, by omega⟩ (by change r.val ≤ L - 1; omega)
      rw [brBefore_end_eq_bigReturns hL σ] at htop
      have hglast : (g ⟨L - 1, by omega⟩).val < m := (g ⟨L - 1, by omega⟩).isLt
      have hbr_r := hbr_le r
      have hr_lt := r.isLt
      omega
    have hstrict_h : ∀ (g : Fin L → Fin m) (hg : g ∈ ValidG σ m),
        StrictMono (fun r : Fin L => (⟨(g r).val + r.val - brBefore σ r.val, hval_lt g hg r⟩ : Fin N)) := by
      intro g hg r1 r2 hlt
      obtain ⟨hbr_le, hsub_mono⟩ := validG_sub_mono hg
      have hsm := hsub_mono r1 r2 hlt.le
      have hb1 := hbr_le r1
      have hb2 := hbr_le r2
      change (g r1).val + r1.val - brBefore σ r1.val < (g r2).val + r2.val - brBefore σ r2.val
      have : r1.val < r2.val := hlt
      omega
    refine Finset.card_bij
      (fun g hg => Finset.univ.image (fun r : Fin L => (⟨(g r).val + r.val - brBefore σ r.val, hval_lt g hg r⟩ : Fin N)))
      ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ (hstrict_h g hg).injective, Finset.card_fin]
    · intro g1 hg1 g2 hg2 himg
      have heeq := strictMono_eq_of_image_eq (hstrict_h g1 hg1) (hstrict_h g2 hg2) himg
      funext r
      have hval := congrArg Fin.val (congrFun heeq r)
      change (g1 r).val + r.val - brBefore σ r.val = (g2 r).val + r.val - brBefore σ r.val at hval
      have hb1 := (validG_sub_mono hg1).1 r
      have hb2 := (validG_sub_mono hg2).1 r
      exact Fin.ext (by omega)
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      rcases hS with ⟨_, hScard⟩
      let e : Fin L ↪o Fin N := S.orderEmbOfFin hScard
      have he_b := strictMono_bounds e.strictMono
      have hg_lt : ∀ r : Fin L, (e r).val - r.val + brBefore σ r.val < m := by
        intro r
        have hbr_le : brBefore σ r.val ≤ k := by
          dsimp only [k]
          rw [← brBefore_end_eq_bigReturns hL σ]
          unfold brBefore
          apply Finset.card_le_card
          exact Finset.filter_subset_filter _ (Finset.range_mono (by have := r.isLt; omega))
        have hrb := he_b r
        have hr_lt := r.isLt
        omega
      let g : Fin L → Fin m := fun r => ⟨(e r).val - r.val + brBefore σ r.val, hg_lt r⟩
      have hg_mem : g ∈ ValidG σ m := by
        simp only [ValidG, Finset.mem_filter, Finset.mem_univ, true_and]
        have he_sub_mono : ∀ r1 r2 : Fin L, r1 ≤ r2 → (e r1).val - r1.val ≤ (e r2).val - r2.val := by
          intro r1 r2 hle
          have hstep : ∀ d : ℕ, ∀ hr : r1.val + d < L,
              (e r1).val + d ≤ (e ⟨r1.val + d, hr⟩).val := by
            intro d
            induction d with
            | zero => intro hr; simp
            | succ d ih =>
              intro hr
              have hlt : (e ⟨r1.val + d, by omega⟩).val < (e ⟨r1.val + (d + 1), hr⟩).val :=
                e.strictMono (by change r1.val + d < r1.val + (d + 1); omega)
              have := ih (by omega)
              omega
          have hsum : r1.val + (r2.val - r1.val) = r2.val := by
            have : r1.val ≤ r2.val := hle; omega
          have h := hstep (r2.val - r1.val) (by have := r2.isLt; omega)
          have heq : (⟨r1.val + (r2.val - r1.val), by have := r2.isLt; omega⟩ : Fin L) = r2 :=
            Fin.ext hsum
          rw [heq] at h
          have hb1 := (he_b r1).1
          have hb2 := (he_b r2).1
          have : r1.val ≤ r2.val := hle
          omega
        constructor
        · intro r1 r2 hle
          have hsm := he_sub_mono r1 r2 hle
          have hbr_m : brBefore σ r1.val ≤ brBefore σ r2.val := by
            unfold brBefore
            apply Finset.card_le_card
            exact Finset.filter_subset_filter _ (Finset.range_mono hle)
          change (e r1).val - r1.val + brBefore σ r1.val ≤ (e r2).val - r2.val + brBefore σ r2.val
          omega
        · intro r r' hrr' hbr
          have hsm := he_sub_mono r r' (by change r.val ≤ r'.val; omega)
          have hisbr : isBR σ r.val := ⟨r.isLt, by omega, by
            have heq' : (⟨r.val + 1, by omega⟩ : Fin L) = r' := Fin.ext hrr'.symm
            rw [heq']; exact hbr⟩
          have hbs : brBefore σ r'.val = brBefore σ r.val + 1 := by
            rw [hrr', brBefore_succ, if_pos hisbr]
          change (e r).val - r.val + brBefore σ r.val < (e r').val - r'.val + brBefore σ r'.val
          omega
      refine ⟨g, hg_mem, ?_⟩
      have hfun : (fun r : Fin L => (⟨(g r).val + r.val - brBefore σ r.val, hval_lt g hg_mem r⟩ : Fin N)) =
          fun r => e r := by
        funext r
        apply Fin.ext
        have hb := (he_b r).1
        change ((e r).val - r.val + brBefore σ r.val) + r.val - brBefore σ r.val = (e r).val
        omega
      rw [hfun]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, e]
      constructor
      · rintro ⟨r, rfl⟩
        exact Finset.orderEmbOfFin_mem S hScard r
      · intro hx
        have hmem_range : x ∈ Set.range (S.orderEmbOfFin hScard) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        exact hmem_range

/-! ### Part 4: Grouping by `bigReturns` and extracting `a n = T (n + 5) 3` -/

private lemma weakCount_eq_sum_T {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    localWeakCount L m = ∑ k ∈ Finset.range L, T L k * (L + m - 1 - k).choose L := by
  rw [weakCount_eq_sum_validG]
  have hcard : ∑ σ ∈ UpDownPerms L, (ValidG σ m).card =
      ∑ σ ∈ UpDownPerms L, (L + m - 1 - bigReturns σ).choose L :=
    Finset.sum_congr rfl (fun σ _ => card_validG_eq_choose hL hm σ)
  rw [hcard]
  have hpart := Finset.sum_fiberwise_of_maps_to (s := UpDownPerms L) (t := Finset.range L)
    (g := bigReturns) (f := fun σ => (L + m - 1 - bigReturns σ).choose L)
    (fun σ _ => Finset.mem_range.mpr (bigReturns_lt hL σ))
  rw [← hpart]
  apply Finset.sum_congr rfl
  intro k _
  have hconst : ∑ σ ∈ (UpDownPerms L).filter (fun σ => bigReturns σ = k),
      (L + m - 1 - bigReturns σ).choose L =
      ∑ _σ ∈ (UpDownPerms L).filter (fun σ => bigReturns σ = k), (L + m - 1 - k).choose L :=
    Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])
  rw [hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  unfold T UpDownPerms
  rw [Finset.filter_filter]

private lemma weakCount_trunc {L m : ℕ} (hL : 5 ≤ L) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    localWeakCount L m = ∑ k ∈ Finset.range 4, T L k * (L + m - 1 - k).choose L := by
  rw [weakCount_eq_sum_T (by omega) hm1]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk4
  have hk_ge : 4 ≤ k := by simp at hk4; omega
  have h0 : (L + m - 1 - k).choose L = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [h0]

private lemma choose_two_cast (x : ℕ) : ((x.choose 2 : ℕ) : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

private lemma choose_three_cast (x : ℕ) :
    ((x.choose 3 : ℕ) : ℝ) = (x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) - 2) / 6 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [choose_two_cast, ih]
    ring

private lemma main_identity (n : ℕ) :
    (a n : ℝ) =
      (localWeakCount (n + 5) 4 : ℝ) - ((n + 6).choose 1 : ℝ) * localWeakCount (n + 5) 3 +
        ((n + 6).choose 2 : ℝ) * localWeakCount (n + 5) 2 -
        ((n + 6).choose 3 : ℝ) * localWeakCount (n + 5) 1 := by
  set L := n + 5
  have hL : 5 ≤ L := by omega
  have hw1 := weakCount_trunc (L := L) (m := 1) hL (by omega) (by omega)
  have hw2 := weakCount_trunc (L := L) (m := 2) hL (by omega) (by omega)
  have hw3 := weakCount_trunc (L := L) (m := 3) hL (by omega) (by omega)
  have hw4 := weakCount_trunc (L := L) (m := 4) hL (by omega) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hw1 hw2 hw3 hw4
  have hc0 : L.choose L = 1 := Nat.choose_self L
  have hc1 : (L + 1).choose L = (L + 1).choose 1 := Nat.choose_symm_add
  have hc2 : (L + 2).choose L = (L + 2).choose 2 := Nat.choose_symm_add
  have hc3 : (L + 3).choose L = (L + 3).choose 3 := Nat.choose_symm_add
  have hz1 : (L - 1).choose L = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hz2 : (L - 2).choose L = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hz3 : (L - 3).choose L = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h1 : localWeakCount L 1 = T L 0 := by
    rw [hw1, show L + 1 - 1 - 0 = L by omega, show L + 1 - 1 - 1 = L - 1 by omega,
      show L + 1 - 1 - 2 = L - 2 by omega, show L + 1 - 1 - 3 = L - 3 by omega,
      hc0, hz1, hz2, hz3]; ring
  have h2 : localWeakCount L 2 = T L 0 * (L + 1).choose 1 + T L 1 := by
    rw [hw2, show L + 2 - 1 - 0 = L + 1 by omega, show L + 2 - 1 - 1 = L by omega,
      show L + 2 - 1 - 2 = L - 1 by omega, show L + 2 - 1 - 3 = L - 2 by omega,
      hc1, hc0, hz1, hz2]; ring
  have h3 : localWeakCount L 3 = T L 0 * (L + 2).choose 2 + T L 1 * (L + 1).choose 1 + T L 2 := by
    rw [hw3, show L + 3 - 1 - 0 = L + 2 by omega, show L + 3 - 1 - 1 = L + 1 by omega,
      show L + 3 - 1 - 2 = L by omega, show L + 3 - 1 - 3 = L - 1 by omega,
      hc2, hc1, hc0, hz1]; ring
  have h4 : localWeakCount L 4 =
      T L 0 * (L + 3).choose 3 + T L 1 * (L + 2).choose 2 + T L 2 * (L + 1).choose 1 + T L 3 := by
    rw [hw4, show L + 4 - 1 - 0 = L + 3 by omega, show L + 4 - 1 - 1 = L + 2 by omega,
      show L + 4 - 1 - 2 = L + 1 by omega, show L + 4 - 1 - 3 = L by omega,
      hc3, hc2, hc1, hc0]; ring
  have hL6 : n + 6 = L + 1 := by omega
  change (T L 3 : ℝ) = _
  rw [hL6, h1, h2, h3, h4]
  push_cast
  rw [Nat.choose_one_right, choose_two_cast (L + 1), choose_two_cast (L + 2),
    choose_three_cast (L + 1), choose_three_cast (L + 3)]
  push_cast
  ring

end OEISA205493H2

theorem OMA.solution : OMA.R_oeis_a205493_R1.H2 :=
  OEISA205493H2.main_identity
