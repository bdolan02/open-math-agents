import OMAReductions.R_oeis_a205493_R1

-- Step oeis-a205493.R1.H1: hypothesis H1 of reduction oeis-a205493.R1
-- Credit: @bdolan02
-- Reduction oeis-a205493.R1 (valley-complement transfer construction) by @Air-crypto (PR #175412).
-- Root statement statements/oeis-a205493.lean by Sudharsan Rajendiran (OEIS A205493, L. Edson Jeffery).
-- Surrounding zig-zag order-polynomial framework by T. Kyle Petersen and Yan Zhuang (arXiv:2403.07181).
-- H1 := ∀ n m : ℕ, 1 ≤ m → m ≤ 4 → (weakCount (n+5) m : ℝ) = mass (transfer m ^ (n+4))

namespace OMA.P_oeis_a205493_R1_H1

open Matrix
open scoped BigOperators

noncomputable section

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private def localTransfer (m : ℕ) : Mat :=
  fun i j => if 4-m ≤ i.val ∧ 4-m ≤ j.val ∧ 7-m ≤ i.val+j.val then 1 else 0

private def localMass (A : Mat) : ℝ := ∑ i, ∑ j, A i j

private def localWeakCount (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Fin m =>
    ∀ i j : Fin n, j.val = i.val + 1 →
      (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)).card

/-! ### 1. Valley-complement bijection between weak alternating words and walks -/

private def enc (m : ℕ) (hm4 : m ≤ 4) (pos : ℕ) (a : Fin m) : Fin 4 :=
  if pos % 2 = 0 then ⟨3 - a.val, by omega⟩
  else ⟨4 - m + a.val, by omega⟩

private def dec (m : ℕ) (hm1 : 1 ≤ m) (pos : ℕ) (i : Fin 4) : Fin m :=
  if h : 4 - m ≤ i.val then
    if pos % 2 = 0 then ⟨3 - i.val, by omega⟩
    else ⟨i.val - (4 - m), by omega⟩
  else ⟨0, by omega⟩

private lemma enc_ge {m : ℕ} (hm4 : m ≤ 4) (pos : ℕ) (a : Fin m) :
    4 - m ≤ (enc m hm4 pos a).val := by
  unfold enc
  split_ifs <;> dsimp <;> omega

private lemma dec_enc {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (pos : ℕ) (a : Fin m) :
    dec m hm1 pos (enc m hm4 pos a) = a := by
  ext
  unfold dec enc
  split_ifs <;> simp only at * <;> omega

private lemma enc_dec {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (pos : ℕ) (i : Fin 4)
    (hi : 4 - m ≤ i.val) :
    enc m hm4 pos (dec m hm1 pos i) = i := by
  ext
  unfold enc dec
  split_ifs <;> dsimp only <;> omega

private lemma enc_adj {m : ℕ} (hm4 : m ≤ 4) (pos : ℕ) (a b : Fin m) :
    7 - m ≤ (enc m hm4 pos a).val + (enc m hm4 (pos + 1) b).val ↔
      (Even pos → a ≤ b) ∧ (Odd pos → b ≤ a) := by
  unfold enc
  simp only [Nat.even_iff, Nat.odd_iff, Fin.le_def]
  split_ifs <;> dsimp only <;> omega

private abbrev isWalk (m : ℕ) {L : ℕ} (w : Fin L → Fin 4) : Prop :=
  (∀ t : Fin L, 4 - m ≤ (w t).val) ∧
  (∀ t u : Fin L, u.val = t.val + 1 → 7 - m ≤ (w t).val + (w u).val)

private def walkAll (m L : ℕ) : Finset (Fin L → Fin 4) :=
  Finset.univ.filter fun w => isWalk m w

private lemma weakCount_eq_walkAll_card {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (L : ℕ) :
    localWeakCount L m = (walkAll m L).card := by
  unfold localWeakCount walkAll
  refine Finset.card_bij (fun f _ => fun pos : Fin L => enc m hm4 pos.val (f pos)) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    refine ⟨fun pos => enc_ge hm4 pos.val (f pos), fun t u htu => ?_⟩
    have hadj := (enc_adj hm4 t.val (f t) (f u)).mpr (hf t u htu)
    rwa [← htu] at hadj
  · intro f₁ _ f₂ _ hEq
    funext pos
    have hpos := congrFun hEq pos
    have h1 := dec_enc hm1 hm4 pos.val (f₁ pos)
    have h2 := dec_enc hm1 hm4 pos.val (f₂ pos)
    rw [← h1, hpos, h2]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hge, hadj⟩
    refine ⟨fun pos => dec m hm1 pos.val (w pos), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro t u htu
      have htu_walk : 7 - m ≤ (w t).val + (w u).val := hadj t u htu
      have h1 := enc_dec hm1 hm4 t.val (w t) (hge t)
      have h2 := enc_dec hm1 hm4 u.val (w u) (hge u)
      rw [← h1, ← h2] at htu_walk
      have hadj' : 7 - m ≤ (enc m hm4 t.val (dec m hm1 t.val (w t))).val +
          (enc m hm4 (t.val + 1) (dec m hm1 u.val (w u))).val := by
        rwa [← htu]
      exact (enc_adj hm4 t.val _ _).mp hadj'
    · funext pos
      exact enc_dec hm1 hm4 pos.val (w pos) (hge pos)

/-! ### 2. Endpoint-indexed walk counts and transfer-matrix powers -/

private def walkSet (m k : ℕ) (i j : Fin 4) : Finset (Fin (k + 2) → Fin 4) :=
  Finset.univ.filter fun w => isWalk m w ∧ w 0 = i ∧ w (Fin.last (k + 1)) = j

private lemma walkSet_card_zero (m : ℕ) (i j : Fin 4) :
    ((walkSet m 0 i j).card : ℝ) = localTransfer m i j := by
  unfold localTransfer
  by_cases h : 4 - m ≤ i.val ∧ 4 - m ≤ j.val ∧ 7 - m ≤ i.val + j.val
  · rw [if_pos h]
    have hsing : walkSet m 0 i j = {![i, j]} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨?_, ?_⟩
      · simp only [walkSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨fun t => ?_, fun t u htu => ?_⟩, rfl, rfl⟩
        · fin_cases t
          · exact h.1
          · exact h.2.1
        · fin_cases t <;> fin_cases u <;> simp at htu
          exact h.2.2
      · intro w hw
        simp only [walkSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        funext x
        fin_cases x
        · exact hw.2.1
        · exact hw.2.2
    rw [hsing, Finset.card_singleton, Nat.cast_one]
  · rw [if_neg h]
    have hemp : walkSet m 0 i j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [walkSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨⟨hge, hadj⟩, h0, h1⟩
      have hi : 4 - m ≤ i.val := by rw [← h0]; exact hge 0
      have hj : 4 - m ≤ j.val := by rw [← h1]; exact hge (Fin.last 1)
      have hij : 7 - m ≤ i.val + j.val := by
        rw [← h0, ← h1]
        exact hadj 0 (Fin.last 1) rfl
      exact h ⟨hi, hj, hij⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma walkSet_card (m : ℕ) :
    ∀ (k : ℕ) (i j : Fin 4), ((walkSet m k i j).card : ℝ) = (localTransfer m ^ (k + 1)) i j
  | 0, i, j => by
    rw [pow_one]
    exact walkSet_card_zero m i j
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    let penult : (Fin (k + 3) → Fin 4) → Fin 4 :=
      fun w => w (Fin.castSucc (Fin.last (k + 1)))
    have hpart : (walkSet m (k + 1) i j).card =
        ∑ u : Fin 4, ({w ∈ walkSet m (k + 1) i j | penult w = u}).card :=
      Finset.card_eq_sum_card_fiberwise (f := penult) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    rw [hpart, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [← walkSet_card m k i u]
    unfold localTransfer
    by_cases hu : 4 - m ≤ u.val ∧ 4 - m ≤ j.val ∧ 7 - m ≤ u.val + j.val
    · rw [if_pos hu, mul_one]
      congr 1
      refine Finset.card_bij (fun w _ => Fin.init w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, walkSet, Finset.mem_univ, true_and] at hw ⊢
        rcases hw with ⟨⟨⟨hge, hadj⟩, h0, _⟩, hpen⟩
        refine ⟨⟨fun t => hge (Fin.castSucc t), fun t x htx => ?_⟩, ?_, ?_⟩
        · exact hadj (Fin.castSucc t) (Fin.castSucc x) htx
        · exact h0
        · exact hpen
      · intro w₁ hw₁ w₂ hw₂ hinit
        simp only [Finset.mem_filter, walkSet, Finset.mem_univ, true_and] at hw₁ hw₂
        have hlast₁ : w₁ (Fin.last (k + 2)) = j := hw₁.1.2.2
        have hlast₂ : w₂ (Fin.last (k + 2)) = j := hw₂.1.2.2
        calc
          w₁ = Fin.snoc (Fin.init w₁) (w₁ (Fin.last (k + 2))) := (Fin.snoc_init_self w₁).symm
          _ = Fin.snoc (Fin.init w₂) (w₂ (Fin.last (k + 2))) := by rw [hinit, hlast₁, hlast₂]
          _ = w₂ := Fin.snoc_init_self w₂
      · intro v hv
        simp only [Finset.mem_filter, walkSet, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨⟨hge, hadj⟩, h0, hlast⟩
        refine ⟨Fin.snoc v j, ?_, by funext t; simp [Fin.init]⟩
        simp only [Finset.mem_filter, walkSet, Finset.mem_univ, true_and, penult]
        refine ⟨⟨⟨fun t => ?_, fun t x htx => ?_⟩, ?_, by simp⟩, ?_⟩
        · refine Fin.lastCases ?_ ?_ t
          · rw [Fin.snoc_last]; exact hu.2.1
          · intro t'; rw [Fin.snoc_castSucc]; exact hge t'
        · revert htx
          refine Fin.lastCases ?_ ?_ x
          · intro htx
            have ht : t = Fin.castSucc (Fin.last (k + 1)) := by
              ext
              simp only [Fin.val_last, Fin.val_castSucc] at htx ⊢
              omega
            rw [ht, Fin.snoc_castSucc, Fin.snoc_last, hlast]
            exact hu.2.2
          · intro x' htx
            have htlt : t.val < k + 2 := by
              simp only [Fin.val_castSucc] at htx
              omega
            let t' : Fin (k + 2) := ⟨t.val, htlt⟩
            have ht_eq : t = Fin.castSucc t' := by ext; rfl
            rw [ht_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hadj t' x' (by simpa [t', Fin.val_castSucc] using htx)
        · have h0eq : (0 : Fin (k + 3)) = Fin.castSucc (0 : Fin (k + 2)) := rfl
          rw [h0eq, Fin.snoc_castSucc]
          exact h0
        · rw [Fin.snoc_castSucc]
          exact hlast
    · rw [if_neg hu, mul_zero]
      have hemp : ({w ∈ walkSet m (k + 1) i j | penult w = u}) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        simp only [Finset.mem_filter, walkSet, Finset.mem_univ, true_and, penult] at hw
        rcases hw with ⟨⟨⟨hge, hadj⟩, _, hlast⟩, hpen⟩
        have h1 : 4 - m ≤ u.val := by rw [← hpen]; exact hge (Fin.castSucc (Fin.last (k + 1)))
        have h2 : 4 - m ≤ j.val := by rw [← hlast]; exact hge (Fin.last (k + 2))
        have h3 : 7 - m ≤ u.val + j.val := by
          rw [← hpen, ← hlast]
          exact hadj (Fin.castSucc (Fin.last (k + 1))) (Fin.last (k + 2)) (by simp)
        exact hu ⟨h1, h2, h3⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma walkAll_card_eq_mass (m k : ℕ) :
    ((walkAll m (k + 2)).card : ℝ) = localMass (localTransfer m ^ (k + 1)) := by
  let ends : (Fin (k + 2) → Fin 4) → Fin 4 × Fin 4 :=
    fun w => (w 0, w (Fin.last (k + 1)))
  have hpart : (walkAll m (k + 2)).card =
      ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4)),
        ({w ∈ walkAll m (k + 2) | ends w = p}).card :=
    Finset.card_eq_sum_card_fiberwise (f := ends)
      (t := (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4)))
      (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  rw [hpart, Finset.sum_product, Nat.cast_sum]
  unfold localMass
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hfib : ({w ∈ walkAll m (k + 2) | ends w = (i, j)}) = walkSet m k i j := by
    ext w
    simp [walkAll, walkSet, ends]
  rw [hfib, walkSet_card]

private lemma weakCount_eq_mass {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (k : ℕ) :
    (localWeakCount (k + 2) m : ℝ) = localMass (localTransfer m ^ (k + 1)) := by
  rw [weakCount_eq_walkAll_card hm1 hm4, walkAll_card_eq_mass]

end

end OMA.P_oeis_a205493_R1_H1

theorem OMA.solution : OMA.R_oeis_a205493_R1.H1 := by
  intro n m hm1 hm4
  change (OMA.P_oeis_a205493_R1_H1.localWeakCount (n + 5) m : ℝ) =
    OMA.P_oeis_a205493_R1_H1.localMass (OMA.P_oeis_a205493_R1_H1.localTransfer m ^ (n + 4))
  exact OMA.P_oeis_a205493_R1_H1.weakCount_eq_mass hm1 hm4 (n + 3)
