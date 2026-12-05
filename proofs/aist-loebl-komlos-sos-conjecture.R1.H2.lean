import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R1

-- Step aist-loebl-komlos-sos-conjecture.R1.H2: hypothesis H2 of reduction aist-loebl-komlos-sos-conjecture.R1
-- Credit: @bdolan02 (prior work: Bazgan–Li–Woźniak 2000, Piguet–Stein 2008, @Rickxscz, @Jakeybakeypants PR #137637)
-- H2 := ∀ (n k : ℕ), 4 ≤ k → k ≤ 7 → 2 * k < n →     ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],       G.Connected →       n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →       ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G)

namespace BLWThm4Cor9

open SimpleGraph Finset


/-! ## Section 1: Deleting low–low edges (`pruneLowLow`) -/

def pruneLowLow {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (k ≤ G.degree u ∨ k ≤ G.degree v)
  symm := ⟨fun _ _ ⟨h, hd⟩ => ⟨h.symm, hd.symm⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

instance instDecidableRelPruneLowLow {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : DecidableRel (pruneLowLow G k).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ (k ≤ G.degree u ∨ k ≤ G.degree v)))

theorem pruneLowLow_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    pruneLowLow G k ≤ G :=
  fun _ _ h => h.1

theorem pruneLowLow_adj_high {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) {u v : V} (h : (pruneLowLow G k).Adj u v) :
    k ≤ G.degree u ∨ k ≤ G.degree v :=
  h.2

theorem pruneLowLow_neighborFinset_eq_of_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {u : V} (hu : k ≤ G.degree u) :
    (pruneLowLow G k).neighborFinset u = G.neighborFinset u := by
  ext v
  rw [mem_neighborFinset, mem_neighborFinset]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hu⟩⟩

theorem pruneLowLow_degree_eq_of_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {u : V} (hu : k ≤ G.degree u) :
    (pruneLowLow G k).degree u = G.degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    pruneLowLow_neighborFinset_eq_of_ge G k hu]

theorem pruneLowLow_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u : V) :
    (pruneLowLow G k).degree u ≤ G.degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun v hv => ?_
  rw [mem_neighborFinset] at hv ⊢
  exact hv.1

theorem pruneLowLow_highDeg_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u : V) :
    k ≤ (pruneLowLow G k).degree u ↔ k ≤ G.degree u :=
  ⟨fun h => h.trans (pruneLowLow_degree_le G k u),
   fun h => by rw [pruneLowLow_degree_eq_of_ge G k h]; exact h⟩

theorem pruneLowLow_highDeg_filter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (Finset.univ.filter fun v : V => k ≤ (pruneLowLow G k).degree v) =
      (Finset.univ.filter fun v : V => k ≤ G.degree v) := by
  ext v
  simp [pruneLowLow_highDeg_iff]

theorem pruneLowLow_lks_preserved {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ (pruneLowLow G k).degree v).card := by
  rw [pruneLowLow_highDeg_filter_eq]
  exact hS

/-! ## Section 2: `HasPathOfLen` and the Bazgan–Li–Woźniak tree family `T(p, q, r)` -/

def HasPathOfLen {V : Type*} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ v : Fin (k + 1) → V, Function.Injective v ∧ ∀ i : Fin k, H.Adj (v i.castSucc) (v i.succ)

theorem hasPathOfLen_mono {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) {k : ℕ}
    (hp : HasPathOfLen H k) : HasPathOfLen G k := by
  rcases hp with ⟨v, hv_inj, hv_adj⟩
  exact ⟨v, hv_inj, fun i => hle (hv_adj i)⟩

theorem hasPathOfLen_of_copy {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (φ : H.Copy G) {k : ℕ} (hp : HasPathOfLen H k) : HasPathOfLen G k := by
  rcases hp with ⟨v, hv_inj, hv_adj⟩
  exact ⟨fun i => φ (v i), φ.injective.comp hv_inj, fun i => φ.toHom.map_rel (hv_adj i)⟩

/-- The Bazgan–Li–Woźniak tree `T(p, q, r)` on `p + q + r + 1` vertices:
a spine `0 — 1 — ... — (p + q)` with `r` pendant leaves `p + q + 1, ..., p + q + r`
attached to spine vertex `p`. -/
def treeT (p q r : ℕ) : SimpleGraph (Fin (p + q + r + 1)) where
  Adj a b :=
    (a.val + 1 = b.val ∧ b.val ≤ p + q) ∨
    (b.val + 1 = a.val ∧ a.val ≤ p + q) ∨
    (a.val = p ∧ p + q < b.val) ∨
    (b.val = p ∧ p + q < a.val)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by omega⟩

instance instDecidableRelTreeT (p q r : ℕ) : DecidableRel (treeT p q r).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem treeT_connected (p q r : ℕ) : (treeT p q r).Connected := by
  have hspine : ∀ m : ℕ, ∀ hm : m ≤ p + q,
      (treeT p q r).Reachable ⟨0, by omega⟩ ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Reachable.refl _
    | succ m ih =>
      intro hm
      have hadj : (treeT p q r).Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := Or.inl ⟨rfl, hm⟩
      exact (ih (by omega)).trans hadj.reachable
  have hreach0 : ∀ x : Fin (p + q + r + 1), (treeT p q r).Reachable ⟨0, by omega⟩ x := by
    intro x
    by_cases hx : x.val ≤ p + q
    · exact hspine x.val hx
    · have hp_reach : (treeT p q r).Reachable ⟨0, by omega⟩ ⟨p, by omega⟩ := hspine p (by omega)
      have hadj : (treeT p q r).Adj ⟨p, by omega⟩ x := Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      exact hp_reach.trans hadj.reachable
  exact Connected.mk fun x y => (hreach0 x).symm.trans (hreach0 y)

theorem treeT_card_edgeFinset (p q r : ℕ) :
    (treeT p q r).edgeFinset.card = p + q + r := by
  let g : Fin (p + q + r) → Sym2 (Fin (p + q + r + 1)) := fun i =>
    if hi : i.val < p + q then
      s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
    else
      s(⟨p, by omega⟩, ⟨i.val + 1, by omega⟩)
  have hbij : (treeT p q r).edgeFinset.card = (Finset.univ : Finset (Fin (p + q + r))).card := by
    symm
    refine Finset.card_bij (fun i _ => g i) ?_ ?_ ?_
    · intro i _
      rw [mem_edgeFinset]
      dsimp only [g]
      split_ifs with hi
      · change (treeT p q r).Adj ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
        exact Or.inl ⟨rfl, by dsimp only; omega⟩
      · change (treeT p q r).Adj ⟨p, by omega⟩ ⟨i.val + 1, by omega⟩
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega⟩))
    · intro i _ j _ hij
      dsimp only [g] at hij
      split_ifs at hij with hi hj hj
      · rw [Sym2.eq_iff] at hij
        rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext hv
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp only at hv1 hv2; omega
      · rw [Sym2.eq_iff] at hij
        rcases hij with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hv2 := congrArg Fin.val h2; dsimp only at hv2; omega
        · have hv1 := congrArg Fin.val h1; dsimp only at hv1; omega
      · rw [Sym2.eq_iff] at hij
        rcases hij with ⟨_, h2⟩ | ⟨_, h2⟩
        · have hv2 := congrArg Fin.val h2; dsimp only at hv2; omega
        · have hv2 := congrArg Fin.val h2; dsimp only at hv2; omega
      · rw [Sym2.eq_iff] at hij
        rcases hij with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hv2 := congrArg Fin.val h2; dsimp only at hv2; exact Fin.ext (by omega)
        · have hv1 := congrArg Fin.val h1; dsimp only at hv1; omega
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        change (treeT p q r).Adj a b at he
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [g]
          rw [dif_pos (by omega)]
          exact congrArg₂ (fun x y => s(x, y)) (Fin.ext rfl) (Fin.ext h1)
        · refine ⟨⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [g]
          rw [dif_pos (by omega), Sym2.eq_swap]
          exact congrArg₂ (fun x y => s(x, y)) (Fin.ext h1) (Fin.ext rfl)
        · refine ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [g]
          rw [dif_neg (by omega)]
          exact congrArg₂ (fun x y => s(x, y)) (Fin.ext h1.symm) (Fin.ext (by dsimp only; omega))
        · refine ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [g]
          rw [dif_neg (by omega), Sym2.eq_swap]
          exact congrArg₂ (fun x y => s(x, y)) (Fin.ext (by dsimp only; omega)) (Fin.ext h1.symm)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

theorem treeT_isTree (p q r : ℕ) : (treeT p q r).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨treeT_connected p q r, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard : Fintype.card (treeT p q r).edgeSet = (treeT p q r).edgeFinset.card :=
    (Set.toFinset_card _).symm
  rw [hcard, treeT_card_edgeFinset]

/-! ## Section 3: Bazgan–Li–Woźniak Corollary 9 (`T(p, q, r)` from a `k`-edge path in `pruneLowLow G k`) -/

/-- Main Corollary 9 reduction: any `k`-edge path in the pruned graph `pruneLowLow G k`
yields a collision-free copy of `T(p, q, r)` in `G` for every `p + q + r = k`. -/
theorem cor9_of_pruned_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k p q r : ℕ} (hsum : p + q + r = k)
    (hpath : HasPathOfLen (pruneLowLow G k) k) :
    Nonempty ((treeT p q r).Copy G) := by
  rcases hpath with ⟨v, hv_inj, hv_adj⟩
  by_cases hr0 : r = 0
  · let f : Fin (p + q + r + 1) → V := fun x => v ⟨x.val, by omega⟩
    have hf_inj : Function.Injective f := fun a b hab => by
      have hv := congrArg Fin.val (hv_inj hab)
      dsimp only at hv
      exact Fin.ext hv
    have hf_adj : ∀ {a b : Fin (p + q + r + 1)}, (treeT p q r).Adj a b → G.Adj (f a) (f b) := by
      intro a b hab
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · have hstep := pruneLowLow_le G k (hv_adj ⟨a.val, by omega⟩)
        have ha' : (⟨a.val, by omega⟩ : Fin k).castSucc = ⟨a.val, by omega⟩ := Fin.ext rfl
        have hb' : (⟨a.val, by omega⟩ : Fin k).succ = ⟨b.val, by omega⟩ := Fin.ext h1
        rw [ha', hb'] at hstep
        exact hstep
      · have hstep := (pruneLowLow_le G k (hv_adj ⟨b.val, by omega⟩)).symm
        have hb' : (⟨b.val, by omega⟩ : Fin k).castSucc = ⟨b.val, by omega⟩ := Fin.ext rfl
        have ha' : (⟨b.val, by omega⟩ : Fin k).succ = ⟨a.val, by omega⟩ := Fin.ext h1
        rw [hb', ha'] at hstep
        exact hstep
      · omega
      · omega
    exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩
  · have hr1 : 1 ≤ r := by omega
    have hstep_p : (pruneLowLow G k).Adj (v ⟨p, by omega⟩) (v ⟨p + 1, by omega⟩) := by
      have h0 := hv_adj ⟨p, by omega⟩
      have h1 : (⟨p, by omega⟩ : Fin k).castSucc = ⟨p, by omega⟩ := Fin.ext rfl
      have h2 : (⟨p, by omega⟩ : Fin k).succ = ⟨p + 1, by omega⟩ := Fin.ext rfl
      rw [h1, h2] at h0
      exact h0
    have hs_ex : ∃ (s : ℕ) (hs : s ≤ 1), k ≤ G.degree (v ⟨p + s, by omega⟩) := by
      rcases pruneLowLow_adj_high G k hstep_p with hp_hi | hp1_hi
      · exact ⟨0, by omega, hp_hi⟩
      · exact ⟨1, by omega, hp1_hi⟩
    rcases hs_ex with ⟨s, hs_le, hc_deg⟩
    let c : V := v ⟨p + s, by omega⟩
    let S_spine : Finset V :=
      Finset.univ.image (fun j : Fin (p + q + 1) => v ⟨j.val + s, by omega⟩)
    have hc_mem_spine : c ∈ S_spine :=
      Finset.mem_image.mpr ⟨⟨p, by omega⟩, Finset.mem_univ _, rfl⟩
    have hc_not_nb : c ∉ G.neighborFinset c := by
      rw [mem_neighborFinset]
      exact G.loopless.irrefl c
    have hS_card : S_spine.card = p + q + 1 := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_univ, Fintype.card_fin]
      · intro a b hab
        have hv := congrArg Fin.val (hv_inj hab)
        dsimp only at hv
        exact Fin.ext (by omega)
    have hinter_le : (G.neighborFinset c ∩ S_spine).card ≤ p + q := by
      have hsub : G.neighborFinset c ∩ S_spine ⊆ S_spine.erase c := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hnb, hsp⟩
        exact Finset.mem_erase.mpr ⟨fun hxc => hc_not_nb (hxc ▸ hnb), hsp⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hc_mem_spine, hS_card] at hle
      omega
    have hrem_card : r ≤ (G.neighborFinset c \ S_spine).card := by
      have hc_deg' : k ≤ G.degree c := hc_deg
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset c) S_spine
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
      omega
    let avail : Finset V := G.neighborFinset c \ S_spine
    let eLeaf : Fin (Fintype.card ↥avail) ≃ ↥avail := (Fintype.equivFin ↥avail).symm
    have hcard_avail : r ≤ Fintype.card ↥avail := by
      rw [Fintype.card_coe]
      exact hrem_card
    let f : Fin (p + q + r + 1) → V := fun x =>
      if hx : x.val ≤ p + q then
        v ⟨x.val + s, by omega⟩
      else
        (eLeaf (Fin.castLE hcard_avail ⟨x.val - (p + q + 1), by omega⟩)).1
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_cases ha : a.val ≤ p + q
      · by_cases hb : b.val ≤ p + q
        · simp only [f, dif_pos ha, dif_pos hb] at hab
          have hv := congrArg Fin.val (hv_inj hab)
          dsimp only at hv
          exact Fin.ext (by omega)
        · exfalso
          simp only [f, dif_pos ha, dif_neg hb] at hab
          have hmem_sp : v ⟨a.val + s, by omega⟩ ∈ S_spine :=
            Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, rfl⟩
          have hnot_sp : (eLeaf (Fin.castLE hcard_avail ⟨b.val - (p + q + 1), by omega⟩)).1 ∉ S_spine :=
            (Finset.mem_sdiff.mp (eLeaf _).2).2
          exact hnot_sp (hab ▸ hmem_sp)
      · by_cases hb : b.val ≤ p + q
        · exfalso
          simp only [f, dif_neg ha, dif_pos hb] at hab
          have hmem_sp : v ⟨b.val + s, by omega⟩ ∈ S_spine :=
            Finset.mem_image.mpr ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩
          have hnot_sp : (eLeaf (Fin.castLE hcard_avail ⟨a.val - (p + q + 1), by omega⟩)).1 ∉ S_spine :=
            (Finset.mem_sdiff.mp (eLeaf _).2).2
          exact hnot_sp (hab.symm ▸ hmem_sp)
        · simp only [f, dif_neg ha, dif_neg hb] at hab
          have hsub_eq : eLeaf (Fin.castLE hcard_avail ⟨a.val - (p + q + 1), by omega⟩) =
              eLeaf (Fin.castLE hcard_avail ⟨b.val - (p + q + 1), by omega⟩) := Subtype.ext hab
          have hfin_eq := congrArg Fin.val (eLeaf.injective hsub_eq)
          dsimp only [Fin.castLE] at hfin_eq
          exact Fin.ext (by omega)
    have hf_adj : ∀ {a b : Fin (p + q + r + 1)}, (treeT p q r).Adj a b → G.Adj (f a) (f b) := by
      intro a b hab
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : a.val ≤ p + q := by omega
        have hb : b.val ≤ p + q := h2
        simp only [f, dif_pos ha, dif_pos hb]
        have hstep := pruneLowLow_le G k (hv_adj ⟨a.val + s, by omega⟩)
        have hcast : (⟨a.val + s, by omega⟩ : Fin k).castSucc = ⟨a.val + s, by omega⟩ := Fin.ext rfl
        have hsucc : (⟨a.val + s, by omega⟩ : Fin k).succ = ⟨b.val + s, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hcast, hsucc] at hstep
        exact hstep
      · have ha : a.val ≤ p + q := h2
        have hb : b.val ≤ p + q := by omega
        simp only [f, dif_pos ha, dif_pos hb]
        have hstep := (pruneLowLow_le G k (hv_adj ⟨b.val + s, by omega⟩)).symm
        have hcast : (⟨b.val + s, by omega⟩ : Fin k).castSucc = ⟨b.val + s, by omega⟩ := Fin.ext rfl
        have hsucc : (⟨b.val + s, by omega⟩ : Fin k).succ = ⟨a.val + s, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hcast, hsucc] at hstep
        exact hstep
      · have ha : a.val ≤ p + q := by omega
        have hb : ¬ b.val ≤ p + q := by omega
        simp only [f, dif_pos ha, dif_neg hb]
        have hfa : v ⟨a.val + s, by omega⟩ = c := congrArg v (Fin.ext (by dsimp only; omega))
        rw [hfa]
        exact (G.mem_neighborFinset c _).mp (Finset.mem_sdiff.mp (eLeaf _).2).1
      · have ha : ¬ a.val ≤ p + q := by omega
        have hb : b.val ≤ p + q := by omega
        simp only [f, dif_neg ha, dif_pos hb]
        have hfb : v ⟨b.val + s, by omega⟩ = c := congrArg v (Fin.ext (by dsimp only; omega))
        rw [hfb]
        exact ((G.mem_neighborFinset c _).mp (Finset.mem_sdiff.mp (eLeaf _).2).1).symm
    exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

/-- Specialization to single-leaf attachment (`r = 1`), covering all diameter-6
caterpillars `T(1,5,1)`, `T(2,4,1)`, `T(3,3,1)` at `k = 7`. -/
theorem single_leaf_attachment_of_pruned_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k p q : ℕ} (hsum : p + q + 1 = k)
    (hpath : HasPathOfLen (pruneLowLow G k) k) :
    Nonempty ((treeT p q 1).Copy G) :=
  cor9_of_pruned_path G hsum hpath

/-- Exact outstanding path theorem (Bazgan–Li–Woźniak Theorem 4, connected form). -/
def BLWTheorem4Connected : Prop :=
  ∀ (n k : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      HasPathOfLen G k

/-- Exact signature of `OMA.R_aist_loebl_komlos_sos_conjecture_R1.lks_reduce_connected`
(already kernel-checked in `reductions/aist-loebl-komlos-sos-conjecture.R1.lean`, blob `c4d0712d`). -/
def LKSReduceConnected : Prop :=
  ∀ {n k : ℕ}, 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∃ (m : ℕ) (_ : 1 ≤ m) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj),
        G'.Connected ∧
        m ≤ 2 * (Finset.univ.filter fun v : Fin m => k ≤ G'.degree v).card ∧
        Nonempty (G'.Copy G)

/-- Full conditional Bazgan–Li–Woźniak Corollary 9: `BLWTheorem4Connected` plus
`lks_reduce_connected` on `pruneLowLow G k` implies `T(p, q, r) ⊆ G` for all `p + q + r = k`,
handling the fact that `pruneLowLow` may disconnect `G`. -/
theorem cor9_of_connected_thm4 (hReduce : LKSReduceConnected) (hThm4 : BLWTheorem4Connected)
    {n k p q r : ℕ} (hn : 1 ≤ n) (hsum : p + q + r = k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    Nonempty ((treeT p q r).Copy G) := by
  have hS_pruned := pruneLowLow_lks_preserved G hS
  obtain ⟨m, hm1, G', _, hconn', hS', ⟨hcopy'⟩⟩ :=
    hReduce hn (pruneLowLow G k) hS_pruned
  have hpath' : HasPathOfLen G' k := hThm4 m k hm1 G' hconn' hS'
  have hpath_pruned : HasPathOfLen (pruneLowLow G k) k := hasPathOfLen_of_copy hcopy' hpath'
  exact cor9_of_pruned_path G hsum hpath_pruned

/-! ## Section 5: Bazgan–Li–Woźniak Theorem 4 Minimum-Counterexample Lemmas 5 & 6 -/

/-- Bazgan–Li–Woźniak Lemma 5 (reduction step): if `X` is a nonempty subset of low-degree
vertices with `2 * |N_G(X)| ≤ |X|`, then deleting `X` yields a strictly smaller graph `G - X`
that still satisfies the LKS degree condition. -/
theorem blw_lemma5_delete_S {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (X : Finset (Fin n)) (hX_ne : X.Nonempty)
    (hX_low : ∀ x ∈ X, G.degree x < k)
    (hX_big : 2 * (Finset.univ.filter fun v : Fin n => ∃ x ∈ X, G.Adj v x).card ≤ X.card) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m < n)
      (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj),
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => k ≤ G'.degree v).card ∧
      Nonempty (G'.Copy G) := by
  classical
  let B : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  let NX : Finset (Fin n) := Finset.univ.filter fun v : Fin n => ∃ x ∈ X, G.Adj v x
  have hS_B : n ≤ 2 * B.card := hS
  have hX_big_NX : 2 * NX.card ≤ X.card := hX_big
  let W := {v : Fin n // v ∉ X}
  let m : ℕ := Fintype.card W
  have hm_eq : m = n - X.card := by
    dsimp only [m, W]
    rw [Fintype.card_subtype]
    have hflt : (Finset.univ.filter fun v : Fin n => v ∉ X) = Finset.univ \ X := by
      ext v; simp
    rw [hflt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hX_le_n : X.card ≤ n := by
    have := Finset.card_le_univ X
    rwa [Fintype.card_fin] at this
  have hX_pos : 0 < X.card := Finset.card_pos.mpr hX_ne
  have hB_disj_X : Disjoint B X := by
    rw [Finset.disjoint_left]
    intro v hvB hvX
    have := (Finset.mem_filter.mp hvB).2
    have := hX_low v hvX
    omega
  have hB_pos : 1 ≤ B.card := by omega
  have hm1 : 1 ≤ m := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hB_pos
    have hbX : b ∉ X := Finset.disjoint_left.mp hB_disj_X hb
    exact Fintype.card_pos_iff.mpr ⟨⟨b, hbX⟩⟩
  have hmlt : m < n := by omega
  let e : W ≃ Fin m := Fintype.equivFin W
  let G' : SimpleGraph (Fin m) := (G.induce {v : Fin n | v ∉ X}).comap e.symm
  let mapW : Fin n → Fin m := fun u => if hu : u ∉ X then e ⟨u, hu⟩ else ⟨0, hm1⟩
  have hdeg_keep : ∀ w : Fin m, (e.symm w).1 ∈ B \ NX → k ≤ G'.degree w := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwB, hwNX⟩
    have hdeg_G : k ≤ G.degree (e.symm w).1 := (Finset.mem_filter.mp hwB).2
    have hcard_eq : G.degree (e.symm w).1 ≤ G'.degree w := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn mapW ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, mem_neighborFinset] at hu ⊢
        have huX : u ∉ X := fun h => hwNX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, h, hu⟩)
        simp only [mapW, dif_pos huX, G', SimpleGraph.comap_adj, Equiv.symm_apply_apply]
        exact hu
      · intro u₁ hu₁ u₂ hu₂ hEq
        have hu₁' : G.Adj (e.symm w).1 u₁ := (G.mem_neighborFinset _ _).mp hu₁
        have hu₂' : G.Adj (e.symm w).1 u₂ := (G.mem_neighborFinset _ _).mp hu₂
        have hu₁X : u₁ ∉ X := fun h => hwNX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, h, hu₁'⟩)
        have hu₂X : u₂ ∉ X := fun h => hwNX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂, h, hu₂'⟩)
        simp only [mapW, dif_pos hu₁X, dif_pos hu₂X] at hEq
        exact congrArg Subtype.val (e.injective hEq)
    exact hdeg_G.trans hcard_eq
  have hB'_card : (B \ NX).card ≤ (Finset.univ.filter fun w : Fin m => k ≤ G'.degree w).card := by
    refine Finset.card_le_card_of_injOn mapW ?_ ?_
    · intro v hv
      have hvX : v ∉ X := Finset.disjoint_left.mp hB_disj_X (Finset.mem_sdiff.mp hv).1
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mapW, dif_pos hvX]
      exact hdeg_keep _ (by simpa using hv)
    · intro v₁ hv₁ v₂ hv₂ hEq
      have hv₁X : v₁ ∉ X := Finset.disjoint_left.mp hB_disj_X (Finset.mem_sdiff.mp hv₁).1
      have hv₂X : v₂ ∉ X := Finset.disjoint_left.mp hB_disj_X (Finset.mem_sdiff.mp hv₂).1
      simp only [mapW, dif_pos hv₁X, dif_pos hv₂X] at hEq
      exact congrArg Subtype.val (e.injective hEq)
  have hB_sdiff : B.card - NX.card ≤ (B \ NX).card := by
    have h1 := Finset.card_sdiff_add_card_inter B NX
    have h2 : (B ∩ NX).card ≤ NX.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hS' : m ≤ 2 * (Finset.univ.filter fun w : Fin m => k ≤ G'.degree w).card := by omega
  let hcopy : G'.Copy G :=
    ⟨⟨fun w => (e.symm w).1, fun {a b} hab => hab⟩,
     Subtype.val_injective.comp e.symm.injective⟩
  exact ⟨m, hm1, hmlt, G', inferInstance, hS', ⟨hcopy⟩⟩

/-- Bazgan–Li–Woźniak Lemma 6 (part 1): if `G` has no `k`-edge path, no `(k - 1)`-edge path
can have an endpoint of degree `≥ k`. -/

def HasCycleOfLen {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ hm : 3 ≤ m, ∃ c : Fin m → V, Function.Injective c ∧
    ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)

/-- Exact statement of Bazgan–Li–Woźniak Lemma 5 (`|X| < 2 * |N_G(X)|` for nonempty `X ⊆ S`),
which follows from minimality of `n` via `BLWCor9.blw_lemma5_delete_S` (attempt 2). -/
def BLWLemma5Prop {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ X : Finset (Fin n), X.Nonempty → (∀ x ∈ X, G.degree x < k) →
    X.card < 2 * (Finset.univ.filter fun v : Fin n => ∃ x ∈ X, G.Adj v x).card

theorem hasPathOfLen_of_ge {V : Type*} {G : SimpleGraph V} {k L : ℕ} (hkL : k ≤ L)
    (hp : HasPathOfLen G L) : HasPathOfLen G k := by
  rcases hp with ⟨v, hv_inj, hv_adj⟩
  refine ⟨fun i => v ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro a b hab
    have hv := congrArg Fin.val (hv_inj hab); dsimp only at hv; exact Fin.ext hv
  · intro i
    have hstep := hv_adj ⟨i.val, by omega⟩
    have h1 : (⟨i.val, by omega⟩ : Fin L).castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
    have h2 : (⟨i.val, by omega⟩ : Fin L).succ = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ])
    rw [h1, h2] at hstep
    exact hstep

theorem reverse_path {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (v : Fin (L + 1) → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin L, G.Adj (v i.castSucc) (v i.succ)) :
    ∃ w : Fin (L + 1) → V,
      Function.Injective w ∧
      (∀ i : Fin L, G.Adj (w i.castSucc) (w i.succ)) ∧
      w ⟨0, by omega⟩ = v ⟨L, by omega⟩ ∧
      w ⟨L, by omega⟩ = v ⟨0, by omega⟩ := by
  let w : Fin (L + 1) → V := fun i => v ⟨L - i.val, by omega⟩
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hv := congrArg Fin.val (hv_inj hab); dsimp only at hv; exact Fin.ext (by omega)
  · intro i
    have hstep := (hv_adj ⟨L - 1 - i.val, by omega⟩).symm
    have h1 : (⟨L - 1 - i.val, by omega⟩ : Fin L).succ = ⟨L - i.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    have h2 : (⟨L - 1 - i.val, by omega⟩ : Fin L).castSucc = ⟨L - (i.val + 1), by omega⟩ :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rw [h1, h2] at hstep
    simpa only [w, Fin.val_castSucc, Fin.val_succ] using hstep
  · exact congrArg v (Fin.ext (by dsimp only; omega))
  · exact congrArg v (Fin.ext (by dsimp only; omega))

theorem blw_lemma6_no_km1_path_endpoint_B {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hno : ¬ HasPathOfLen G k)
    (v : Fin k → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin (k - 1), G.Adj (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩)) :
    G.degree (v ⟨0, by omega⟩) < k := by
  by_contra hge
  push Not at hge
  let v0 := v ⟨0, by omega⟩
  have hv0_deg : k ≤ G.degree v0 := hge
  let S : Finset V := Finset.univ.image v
  have hv0_mem : v0 ∈ S := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have hv0_not_nb : v0 ∉ G.neighborFinset v0 := by
    rw [mem_neighborFinset]; exact G.loopless.irrefl v0
  have hinter_le : (G.neighborFinset v0 ∩ S).card ≤ k - 1 := by
    have hsub : G.neighborFinset v0 ∩ S ⊆ S.erase v0 := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hv0_not_nb (h ▸ (Finset.mem_inter.mp hx).1),
        (Finset.mem_inter.mp hx).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv0_mem, hS_card] at hle
    exact hle
  have hpos : 0 < (G.neighborFinset v0 \ S).card := by
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v0) S
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_sdiff.mp hw with ⟨hw_nb, hw_notS⟩
  have hw_adj : G.Adj w v0 := ((G.mem_neighborFinset v0 w).mp hw_nb).symm
  let v' : Fin (k + 1) → V := fun i =>
    if hi : i.val = 0 then w else v ⟨i.val - 1, by omega⟩
  refine hno ⟨v', ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val = 0
    · by_cases hb : b.val = 0
      · exact Fin.ext (ha.trans hb.symm)
      · exfalso
        simp only [v', dif_pos ha, dif_neg hb] at hab
        exact hw_notS (hab ▸ Finset.mem_image.mpr ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
    · by_cases hb : b.val = 0
      · exfalso
        simp only [v', dif_neg ha, dif_pos hb] at hab
        exact hw_notS (hab.symm ▸ Finset.mem_image.mpr ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
      · simp only [v', dif_neg ha, dif_neg hb] at hab
        have hv := congrArg Fin.val (hv_inj hab); dsimp only at hv; exact Fin.ext (by omega)
  · intro i
    by_cases hi : i.val = 0
    · simp only [v', Fin.val_castSucc, Fin.val_succ, dif_pos hi, dif_neg (by omega : ¬ i.val + 1 = 0)]
      have h0 : (⟨i.val + 1 - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h0]; exact hw_adj
    · simp only [v', Fin.val_castSucc, Fin.val_succ, dif_neg hi, dif_neg (by omega : ¬ i.val + 1 = 0)]
      have hstep := hv_adj ⟨i.val - 1, by omega⟩
      have h1 : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = ⟨i.val + 1 - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1] at hstep; exact hstep

theorem blw_lemma6_no_km1_path_end_B {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hno : ¬ HasPathOfLen G k)
    (v : Fin k → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin (k - 1), G.Adj (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩)) :
    G.degree (v ⟨k - 1, by omega⟩) < k := by
  let v' : Fin ((k - 1) + 1) → V := fun i => v ⟨i.val, by omega⟩
  have hv'_inj : Function.Injective v' := fun a b hab => by
    have hv := congrArg Fin.val (hv_inj hab); dsimp only at hv; exact Fin.ext hv
  have hv'_adj : ∀ i : Fin (k - 1), G.Adj (v' i.castSucc) (v' i.succ) := fun i => by
    simpa [v', Fin.castSucc, Fin.succ] using hv_adj i
  obtain ⟨w, hw_inj, hw_adj, hw0, _⟩ := reverse_path v' hv'_inj hv'_adj
  let w' : Fin k → V := fun i => w ⟨i.val, by omega⟩
  have hw'_inj : Function.Injective w' := fun a b hab => by
    have hv := congrArg Fin.val (hw_inj hab); dsimp only at hv; exact Fin.ext hv
  have hw'_adj : ∀ i : Fin (k - 1), G.Adj (w' ⟨i.val, by omega⟩) (w' ⟨i.val + 1, by omega⟩) := by
    intro i; dsimp only [w']
    have hstep := hw_adj i
    have h1 : (⟨i.val, by omega⟩ : Fin ((k - 1) + 1)) = i.castSucc := Fin.ext rfl
    have h2 : (⟨i.val + 1, by omega⟩ : Fin ((k - 1) + 1)) = i.succ :=
      Fin.ext (by simp only [Fin.val_succ])
    rw [h1, h2]; exact hstep
  have hlt := blw_lemma6_no_km1_path_endpoint_B G hk hno w' hw'_inj hw'_adj
  have heq : w' ⟨0, by omega⟩ = v ⟨k - 1, by omega⟩ := by simpa [w', v'] using hw0
  rwa [heq] at hlt

theorem blw_lemma6_no_km2_path_both_B {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hno : ¬ HasPathOfLen G k)
    (v : Fin (k - 1) → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin (k - 2), G.Adj (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩))
    (h0 : k ≤ G.degree (v ⟨0, by omega⟩)) :
    G.degree (v ⟨k - 2, by omega⟩) < k := by
  by_contra h1
  push Not at h1
  let v0 := v ⟨0, by omega⟩
  let vL := v ⟨k - 2, by omega⟩
  let S : Finset V := Finset.univ.image v
  have hS_card : S.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have h_ext : ∀ (idx : Fin (k - 1)), k ≤ G.degree (v idx) →
      2 ≤ (G.neighborFinset (v idx) \ S).card := by
    intro idx hdeg
    have hmem : v idx ∈ S := Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
    have hnot : v idx ∉ G.neighborFinset (v idx) := by
      rw [mem_neighborFinset]; exact G.loopless.irrefl _
    have hinter : (G.neighborFinset (v idx) ∩ S).card ≤ k - 2 := by
      have hsub : G.neighborFinset (v idx) ∩ S ⊆ S.erase (v idx) := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ (Finset.mem_inter.mp hx).1),
          (Finset.mem_inter.mp hx).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem, hS_card] at hle
      omega
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset (v idx)) S
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
    omega
  have hc0 : 2 ≤ (G.neighborFinset v0 \ S).card := h_ext ⟨0, by omega⟩ h0
  have hcL : 2 ≤ (G.neighborFinset vL \ S).card := h_ext ⟨k - 2, by omega⟩ h1
  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v0 \ S).card)
  have hcL' : 0 < ((G.neighborFinset vL \ S).erase w0).card := by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset vL \ S) (a := w0)
    omega
  obtain ⟨wL, hwL⟩ := Finset.card_pos.mp hcL'
  have hwL_ne : wL ≠ w0 := (Finset.mem_erase.mp hwL).1
  rcases Finset.mem_sdiff.mp hw0 with ⟨hw0_nb, hw0_notS⟩
  rcases Finset.mem_sdiff.mp (Finset.mem_erase.mp hwL).2 with ⟨hwL_nb, hwL_notS⟩
  have hadj0 : G.Adj w0 v0 := ((G.mem_neighborFinset v0 w0).mp hw0_nb).symm
  have hadjL : G.Adj vL wL := (G.mem_neighborFinset vL wL).mp hwL_nb
  let v' : Fin (k + 1) → V := fun i =>
    if hi0 : i.val = 0 then w0
    else if hiL : i.val = k then wL
    else v ⟨i.val - 1, by omega⟩
  refine hno ⟨v', ?_, ?_⟩
  · intro a b hab
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · by_cases hbL : b.val = k
        · exfalso; simp only [v', dif_pos ha0, dif_neg hb0, dif_pos hbL] at hab; exact hwL_ne hab.symm
        · exfalso; simp only [v', dif_pos ha0, dif_neg hb0, dif_neg hbL] at hab
          exact hw0_notS (hab ▸ Finset.mem_image.mpr ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
    · by_cases haL : a.val = k
      · by_cases hb0 : b.val = 0
        · exfalso; simp only [v', dif_neg ha0, dif_pos haL, dif_pos hb0] at hab; exact hwL_ne hab
        · by_cases hbL : b.val = k
          · exact Fin.ext (haL.trans hbL.symm)
          · exfalso; simp only [v', dif_neg ha0, dif_pos haL, dif_neg hb0, dif_neg hbL] at hab
            exact hwL_notS (hab ▸ Finset.mem_image.mpr ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
      · by_cases hb0 : b.val = 0
        · exfalso; simp only [v', dif_neg ha0, dif_neg haL, dif_pos hb0] at hab
          exact hw0_notS (hab.symm ▸ Finset.mem_image.mpr ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
        · by_cases hbL : b.val = k
          · exfalso; simp only [v', dif_neg ha0, dif_neg haL, dif_neg hb0, dif_pos hbL] at hab
            exact hwL_notS (hab.symm ▸ Finset.mem_image.mpr ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
          · simp only [v', dif_neg ha0, dif_neg haL, dif_neg hb0, dif_neg hbL] at hab
            have hv := congrArg Fin.val (hv_inj hab); dsimp only at hv; exact Fin.ext (by omega)
  · intro i
    by_cases hi0 : i.val = 0
    · simp only [v', Fin.val_castSucc, Fin.val_succ, dif_pos hi0,
        dif_neg (by omega : ¬ i.val + 1 = 0), dif_neg (by omega : ¬ i.val + 1 = k)]
      have h0' : (⟨i.val + 1 - 1, by omega⟩ : Fin (k - 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h0']; exact hadj0
    · by_cases hiL : i.val = k - 1
      · simp only [v', Fin.val_castSucc, Fin.val_succ, dif_neg hi0,
          dif_neg (by omega : ¬ i.val = k), dif_neg (by omega : ¬ i.val + 1 = 0),
          dif_pos (by omega : i.val + 1 = k)]
        have hL' : (⟨i.val - 1, by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hL']; exact hadjL
      · simp only [v', Fin.val_castSucc, Fin.val_succ, dif_neg hi0,
          dif_neg (by omega : ¬ i.val = k), dif_neg (by omega : ¬ i.val + 1 = 0),
          dif_neg (by omega : ¬ i.val + 1 = k)]
        have hstep := hv_adj ⟨i.val - 1, by omega⟩
        have h1' : (⟨i.val - 1 + 1, by omega⟩ : Fin (k - 1)) = ⟨i.val + 1 - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1'] at hstep; exact hstep

private lemma mod_add_cancel {m a b idx : ℕ} (_hm : 0 < m) (ha : a < m) (hb : b < m)
    (hidx : idx < m) (heq : (idx + a) % m = (idx + b) % m) : a = b := by
  have h1 : (idx + a) % m = if idx + a < m then idx + a else idx + a - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (idx + b) % m = if idx + b < m then idx + b else idx + b - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at heq
  split_ifs at heq <;> omega

private lemma mod_sub_cancel {m a b idx : ℕ} (_hm : 0 < m) (ha : a < m) (hb : b < m)
    (hidx : idx < m) (heq : (idx + m - a) % m = (idx + m - b) % m) : a = b := by
  have h1 : (idx + m - a) % m = if idx + m - a < m then idx + m - a else idx + m - a - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (idx + m - b) % m = if idx + m - b < m then idx + m - b else idx + m - b - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at heq
  split_ifs at heq <;> omega

def openCycleFwd {V : Type*} {m : ℕ} (hm : 0 < m) (c : Fin m → V) (idx : Fin m) : Fin m → V :=
  fun j => c ⟨(idx.val + j.val) % m, Nat.mod_lt _ hm⟩

def openCycleBwd {V : Type*} {m : ℕ} (hm : 0 < m) (c : Fin m → V) (idx : Fin m) : Fin m → V :=
  fun j => c ⟨(idx.val + m - j.val) % m, Nat.mod_lt _ hm⟩

theorem openCycleFwd_injective {V : Type*} {m : ℕ} (hm : 0 < m) {c : Fin m → V}
    (hc_inj : Function.Injective c) (idx : Fin m) :
    Function.Injective (openCycleFwd hm c idx) := fun a b hab => by
  have hv := congrArg Fin.val (hc_inj hab); dsimp only at hv
  exact Fin.ext (mod_add_cancel hm a.isLt b.isLt idx.isLt hv)

theorem openCycleBwd_injective {V : Type*} {m : ℕ} (hm : 0 < m) {c : Fin m → V}
    (hc_inj : Function.Injective c) (idx : Fin m) :
    Function.Injective (openCycleBwd hm c idx) := fun a b hab => by
  have hv := congrArg Fin.val (hc_inj hab); dsimp only at hv
  exact Fin.ext (mod_sub_cancel hm a.isLt b.isLt idx.isLt hv)

theorem openCycleFwd_zero {V : Type*} {m : ℕ} (hm : 0 < m) (c : Fin m → V) (idx : Fin m) :
    openCycleFwd hm c idx ⟨0, hm⟩ = c idx :=
  congrArg c (Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt idx.isLt]))

theorem openCycleBwd_zero {V : Type*} {m : ℕ} (hm : 0 < m) (c : Fin m → V) (idx : Fin m) :
    openCycleBwd hm c idx ⟨0, hm⟩ = c idx :=
  congrArg c (Fin.ext (by dsimp only; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]))

theorem openCycleBwd_last {V : Type*} {m : ℕ} (hm : 1 ≤ m) (c : Fin m → V) (idx : Fin m) :
    openCycleBwd hm c idx ⟨m - 1, by omega⟩ =
      c ⟨(idx.val + 1) % m, Nat.mod_lt _ hm⟩ :=
  congrArg c (Fin.ext (by dsimp only; have h : idx.val + m - (m - 1) = idx.val + 1 := (by omega); rw [h]))

theorem openCycleFwd_adj {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 0 < m) {c : Fin m → V}
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩))
    (idx : Fin m) (j : Fin (m - 1)) :
    G.Adj (openCycleFwd hm c idx ⟨j.val, by omega⟩)
          (openCycleFwd hm c idx ⟨j.val + 1, by omega⟩) := by
  dsimp only [openCycleFwd]
  have hstep := hc_adj ⟨(idx.val + j.val) % m, Nat.mod_lt _ hm⟩
  have hmod : ((idx.val + j.val) % m + 1) % m = (idx.val + (j.val + 1)) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hfin : (⟨((idx.val + j.val) % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
      ⟨(idx.val + (j.val + 1)) % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
  rwa [hfin] at hstep

theorem openCycleBwd_adj {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 0 < m) {c : Fin m → V}
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩))
    (idx : Fin m) (j : Fin (m - 1)) :
    G.Adj (openCycleBwd hm c idx ⟨j.val, by omega⟩)
          (openCycleBwd hm c idx ⟨j.val + 1, by omega⟩) := by
  dsimp only [openCycleBwd]
  have hstep := (hc_adj ⟨(idx.val + m - (j.val + 1)) % m, Nat.mod_lt _ hm⟩).symm
  have hmod : ((idx.val + m - (j.val + 1)) % m + 1) % m = (idx.val + m - j.val) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : idx.val + m - (j.val + 1) + 1 = idx.val + m - j.val := by omega
    rw [h1]
  have hfin : (⟨((idx.val + m - (j.val + 1)) % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
      ⟨(idx.val + m - j.val) % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
  rwa [hfin] at hstep

theorem exists_first_contact_path {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected)
    {m : ℕ} (hm : 0 < m) (c : Fin m → V) (u : V) (hu : u ∉ Finset.univ.image c) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (idx : Fin m) (ext : Fin (d + 1) → V),
      Function.Injective ext ∧
      (∀ i : Fin d, G.Adj (ext i.castSucc) (ext i.succ)) ∧
      ext ⟨0, by omega⟩ = u ∧
      ext ⟨d, by omega⟩ = c idx ∧
      (∀ i : Fin d, ext i.castSucc ∉ Finset.univ.image c) := by
  classical
  let C : Finset V := Finset.univ.image c
  obtain ⟨p0⟩ := hconn u (c ⟨0, hm⟩)
  let q : G.Path u (c ⟨0, hm⟩) := p0.toPath
  have hex : ∃ t : ℕ, t ≤ q.1.length ∧ q.1.getVert t ∈ C :=
    ⟨q.1.length, le_rfl, by rw [Walk.getVert_length]; exact Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
  let d : ℕ := Nat.find hex
  have hd_spec : d ≤ q.1.length ∧ q.1.getVert d ∈ C := Nat.find_spec hex
  have hd_min : ∀ t < d, ¬ (t ≤ q.1.length ∧ q.1.getVert t ∈ C) := fun t ht => Nat.find_min hex ht
  have hd1 : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    have hmem0 : q.1.getVert 0 ∈ C := by have h := hd_spec.2; rw [hd0] at h; exact h
    rw [Walk.getVert_zero] at hmem0; exact hu hmem0
  obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hd_spec.2
  let ext : Fin (d + 1) → V := fun i => q.1.getVert i.val
  have hsup_inj : ∀ a b : ℕ, a ≤ q.1.length → b ≤ q.1.length →
      q.1.getVert a = q.1.getVert b → a = b := by
    intro a b ha hb heq
    have hnodup : q.1.support.Nodup := q.2.support_nodup
    have hlen : q.1.support.length = q.1.length + 1 := Walk.length_support q.1
    have hga : q.1.support[a]'(by omega) = q.1.getVert a := Walk.getVert_eq_support_getElem q.1 ha |>.symm
    have hgb : q.1.support[b]'(by omega) = q.1.getVert b := Walk.getVert_eq_support_getElem q.1 hb |>.symm
    exact (List.Nodup.getElem_inj_iff hnodup).mp (by rw [hga, hgb, heq])
  refine ⟨d, hd1, idx, ext, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; exact Fin.ext (hsup_inj a.val b.val (by omega) (by omega) hab)
  · intro i; exact Walk.adj_getVert_succ q.1 (by simp only [Fin.val_castSucc]; omega)
  · exact Walk.getVert_zero q.1
  · exact hidx.symm
  · intro i hmem; have hmem' : q.1.getVert i.val ∈ C := hmem; exact hd_min i.val i.isLt ⟨by omega, hmem'⟩

theorem splice_ext_path_to_cycle_fwd {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d)
    (c : Fin m → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (idx : Fin m)
    (ext : Fin (d + 1) → V) (hext_inj : Function.Injective ext)
    (hext_adj : ∀ i : Fin d, G.Adj (ext i.castSucc) (ext i.succ))
    (hext_end : ext ⟨d, by omega⟩ = c idx)
    (hext_out : ∀ i : Fin d, ext i.castSucc ∉ Finset.univ.image c) :
    ∃ p : Fin (d + m) → V,
      Function.Injective p ∧
      (∀ i : Fin (d + m - 1), G.Adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)) ∧
      p ⟨0, by omega⟩ = ext ⟨0, by omega⟩ := by
  have hm0 : 0 < m := by omega
  let op := openCycleFwd hm0 c idx
  let p : Fin (d + m) → V := fun i =>
    if hi : i.val < d then ext ⟨i.val, by omega⟩ else op ⟨i.val - d, by omega⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val < d
    · by_cases hb : b.val < d
      · simp only [p, dif_pos ha, dif_pos hb] at hab
        have hv := congrArg Fin.val (hext_inj hab); dsimp only at hv; exact Fin.ext hv
      · exfalso; simp only [p, dif_pos ha, dif_neg hb] at hab
        have hmem : op ⟨b.val - d, by omega⟩ ∈ Finset.univ.image c :=
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        exact hext_out ⟨a.val, ha⟩ (by simpa [Fin.castSucc, hab] using hmem)
    · by_cases hb : b.val < d
      · exfalso; simp only [p, dif_neg ha, dif_pos hb] at hab
        have hmem : op ⟨a.val - d, by omega⟩ ∈ Finset.univ.image c :=
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        exact hext_out ⟨b.val, hb⟩ (by simpa [Fin.castSucc, ← hab] using hmem)
      · simp only [p, dif_neg ha, dif_neg hb] at hab
        have hv := congrArg Fin.val (openCycleFwd_injective hm0 hc_inj idx hab)
        dsimp only at hv; exact Fin.ext (by omega)
  · intro i
    by_cases hi1 : i.val + 1 < d
    · have hi0 : i.val < d := by omega
      simp only [p, dif_pos hi0, dif_pos hi1]
      have hstep := hext_adj ⟨i.val, hi0⟩
      have h1 : (⟨i.val, hi0⟩ : Fin d).castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
      have h2 : (⟨i.val, hi0⟩ : Fin d).succ = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ])
      rw [h1, h2] at hstep; exact hstep
    · by_cases hi0 : i.val < d
      · simp only [p, dif_pos hi0, dif_neg hi1]
        have hstep := hext_adj ⟨i.val, hi0⟩
        have h1 : (⟨i.val, hi0⟩ : Fin d).castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
        have h2 : (⟨i.val, hi0⟩ : Fin d).succ = ⟨d, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have h3 : op ⟨i.val + 1 - d, by omega⟩ = c idx := by
          have hz : (⟨i.val + 1 - d, by omega⟩ : Fin m) = ⟨0, hm0⟩ := Fin.ext (by dsimp only; omega)
          rw [hz]; exact openCycleFwd_zero hm0 c idx
        rw [h1, h2, hext_end] at hstep; rwa [h3]
      · simp only [p, dif_neg hi0, dif_neg hi1]
        have hstep := openCycleFwd_adj hm0 hc_adj idx ⟨i.val - d, by omega⟩
        have h2 : (⟨i.val - d + 1, by omega⟩ : Fin m) = ⟨i.val + 1 - d, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [h2] at hstep
  · simp only [p, dif_pos (by omega : 0 < d)]

theorem splice_one_edge_to_cycle_bwd {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (idx : Fin m) (u : V) (hu_out : u ∉ Finset.univ.image c) (hu_adj : G.Adj u (c idx)) :
    ∃ p : Fin (m + 1) → V,
      Function.Injective p ∧
      (∀ i : Fin m, G.Adj (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)) ∧
      p ⟨0, by omega⟩ = u ∧
      p ⟨m, by omega⟩ = c ⟨(idx.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  have hm0 : 0 < m := by omega
  let op := openCycleBwd hm0 c idx
  let p : Fin (m + 1) → V := fun i => if hi : i.val = 0 then u else op ⟨i.val - 1, by omega⟩
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val = 0
    · by_cases hb : b.val = 0
      · exact Fin.ext (ha.trans hb.symm)
      · exfalso; simp only [p, dif_pos ha, dif_neg hb] at hab
        exact hu_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · by_cases hb : b.val = 0
      · exfalso; simp only [p, dif_neg ha, dif_pos hb] at hab
        exact hu_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · simp only [p, dif_neg ha, dif_neg hb] at hab
        have hv := congrArg Fin.val (openCycleBwd_injective hm0 hc_inj idx hab)
        dsimp only at hv; exact Fin.ext (by omega)
  · intro i
    by_cases hi : i.val = 0
    · simp only [p, dif_pos hi, dif_neg (by omega : ¬ i.val + 1 = 0)]
      have h0 : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = ⟨0, hm0⟩ := Fin.ext (by dsimp only; omega)
      dsimp only [op]; rw [h0, openCycleBwd_zero hm0 c idx]; exact hu_adj
    · simp only [p, dif_neg hi, dif_neg (by omega : ¬ i.val + 1 = 0)]
      have hstep := openCycleBwd_adj hm0 hc_adj idx ⟨i.val - 1, by omega⟩
      have h1 : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = ⟨i.val + 1 - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [h1] at hstep
  · simp only [p, dif_pos rfl]
  · simp only [p, dif_neg (by omega : ¬ m = 0)]
    exact openCycleBwd_last (by omega) c idx

theorem lks_k_add_one_le_n {n k : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    k + 1 ≤ n := by
  have hpos : 0 < (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card := by omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  have hkb : k ≤ G.degree b := (Finset.mem_filter.mp hb).2
  have hlt : G.degree b < n := by
    have hsub : G.neighborFinset b ⊆ Finset.univ.erase b := fun w hw =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset b w).mp hw)).symm, Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
      SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  omega

theorem no_adj_B_on_cycle_card_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → V) (hc_inj : Function.Injective c)
    (hB_sub : ∀ v : V, k ≤ G.degree v → v ∈ Finset.univ.image c)
    (hno_adj : ∀ i : Fin m, k ≤ G.degree (c i) →
      G.degree (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) < k) :
    2 * (Finset.univ.filter fun v : V => k ≤ G.degree v).card ≤ m := by
  let B : Finset V := Finset.univ.filter fun v : V => k ≤ G.degree v
  let IB : Finset (Fin m) := Finset.univ.filter fun i : Fin m => k ≤ G.degree (c i)
  let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnxt_inj : Function.Injective nxt := fun a b hab => by
    have hv := congrArg Fin.val hab; dsimp only [nxt] at hv
    exact Fin.ext (mod_add_cancel (by omega) a.isLt b.isLt (by omega : 1 < m) (by
      rw [Nat.add_comm 1 a.val, Nat.add_comm 1 b.val]; exact hv))
  have hB_eq : B.card = IB.card := by
    symm; refine Finset.card_bij (fun i _ => c i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ hij; exact hc_inj hij
    · intro v hv
      have hv_deg : k ≤ G.degree v := (Finset.mem_filter.mp hv).2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hB_sub v hv_deg)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_deg⟩, rfl⟩
  let IBN : Finset (Fin m) := IB.image nxt
  have hIBN_card : IBN.card = IB.card := Finset.card_image_of_injective IB hnxt_inj
  have hdisj : Disjoint IB IBN := by
    rw [Finset.disjoint_left]; intro j hjB hjN
    obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hjN
    have hlt := hno_adj i (Finset.mem_filter.mp hiB).2
    have hge := (Finset.mem_filter.mp hjB).2
    dsimp only [nxt] at hge; omega
  have hunion_le : (IB ∪ IBN).card ≤ m := by
    have := Finset.card_le_univ (IB ∪ IBN); rwa [Fintype.card_fin] at this
  rw [Finset.card_union_of_disjoint hdisj, hIBN_card] at hunion_le
  change 2 * B.card ≤ m; omega

theorem blw_lemma7_no_km1_cycle {n k : ℕ} (hn : 1 ≤ n) (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (hno : ¬ HasPathOfLen G k) :
    ¬ HasCycleOfLen G (k - 1) := by
  rintro ⟨hm3, c, hc_inj, hc_adj⟩
  have hkn : k + 1 ≤ n := lks_k_add_one_le_n hn G hS
  by_cases hex_B : ∃ b : Fin n, k ≤ G.degree b ∧ b ∉ Finset.univ.image c
  · rcases hex_B with ⟨b, hb_deg, hb_out⟩
    obtain ⟨d, hd1, idx, ext, hext_inj, hext_adj, hext0, hext_end, hext_out⟩ :=
      exists_first_contact_path G hconn (by omega) c b hb_out
    obtain ⟨p, hp_inj, hp_adj, hp0⟩ :=
      splice_ext_path_to_cycle_fwd G hm3 hd1 c hc_inj hc_adj idx ext hext_inj hext_adj hext_end hext_out
    by_cases hd2 : 2 ≤ d
    · have hp_long : HasPathOfLen G (d + (k - 1) - 1) := by
        refine ⟨fun i => p ⟨i.val, by omega⟩, ?_, ?_⟩
        · intro a b hab; have hv := congrArg Fin.val (hp_inj hab); dsimp only at hv; exact Fin.ext hv
        · intro i; simpa only [Fin.val_castSucc, Fin.val_succ] using hp_adj i
      exact hno (hasPathOfLen_of_ge (by omega : k ≤ d + (k - 1) - 1) hp_long)
    · have hd_eq : d = 1 := by omega
      let p' : Fin k → Fin n := fun i => p ⟨i.val, by omega⟩
      have hp'_inj : Function.Injective p' := fun a b hab => by
        have hv := congrArg Fin.val (hp_inj hab); dsimp only at hv; exact Fin.ext hv
      have hp'_adj : ∀ i : Fin (k - 1), G.Adj (p' ⟨i.val, by omega⟩) (p' ⟨i.val + 1, by omega⟩) :=
        fun i => hp_adj ⟨i.val, by omega⟩
      have hlt := blw_lemma6_no_km1_path_endpoint_B G (by omega) hno p' hp'_inj hp'_adj
      have hp'0 : p' ⟨0, by omega⟩ = b := by change p ⟨0, by omega⟩ = b; rw [hp0, hext0]
      rw [hp'0] at hlt; omega
  · push Not at hex_B
    have hC_card : (Finset.univ.image c).card = k - 1 := by
      rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
    have hno_adj : ∀ i : Fin (k - 1), k ≤ G.degree (c i) →
        G.degree (c ⟨(i.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩) < k := by
      intro i hi_deg
      have hci_mem : c i ∈ Finset.univ.image c := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hci_not_nb : c i ∉ G.neighborFinset (c i) := by
        rw [mem_neighborFinset]; exact G.loopless.irrefl _
      have hinter_le : (G.neighborFinset (c i) ∩ Finset.univ.image c).card ≤ k - 2 := by
        have hsub : G.neighborFinset (c i) ∩ Finset.univ.image c ⊆ (Finset.univ.image c).erase (c i) :=
          fun x hx => Finset.mem_erase.mpr ⟨fun h => hci_not_nb (h ▸ (Finset.mem_inter.mp hx).1),
            (Finset.mem_inter.mp hx).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hci_mem, hC_card] at hle; omega
      have hout_pos : 0 < (G.neighborFinset (c i) \ Finset.univ.image c).card := by
        have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset (c i)) (Finset.univ.image c)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hout_pos
      rcases Finset.mem_sdiff.mp hu with ⟨hu_nb, hu_out⟩
      have hu_adj : G.Adj u (c i) := ((G.mem_neighborFinset (c i) u).mp hu_nb).symm
      obtain ⟨p, hp_inj, hp_adj, _, hpL⟩ :=
        splice_one_edge_to_cycle_bwd G hm3 c hc_inj hc_adj i u hu_out hu_adj
      let p' : Fin k → Fin n := fun j => p ⟨j.val, by omega⟩
      have hp'_inj : Function.Injective p' := fun a b hab => by
        have hv := congrArg Fin.val (hp_inj hab); dsimp only at hv; exact Fin.ext hv
      have hp'_adj : ∀ j : Fin (k - 1), G.Adj (p' ⟨j.val, by omega⟩) (p' ⟨j.val + 1, by omega⟩) :=
        fun j => hp_adj j
      have hlt := blw_lemma6_no_km1_path_end_B G (by omega) hno p' hp'_inj hp'_adj
      have hp'L : p' ⟨k - 1, by omega⟩ = c ⟨(i.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ := by
        simpa [p'] using hpL
      rwa [hp'L] at hlt
    have h2B := no_adj_B_on_cycle_card_bound G hm3 c hc_inj hex_B hno_adj
    omega

/-! ## Section 2: Lemma 8 Distance Obstructions & Cycle-Insertion / Bridge-Path Helpers -/

/-- Distance-at-least-three obstruction around a `(k - 2)`-cycle:
any external path of length `d ≥ 3` meeting `C_{k-2}` only at its last vertex produces `HasPathOfLen G k`. -/
theorem blw_lemma8_dist_ge3 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {k d : ℕ} (hk : 5 ≤ k) (hd : 3 ≤ d)
    (c : Fin (k - 2) → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin (k - 2), G.Adj (c i) (c ⟨(i.val + 1) % (k - 2), Nat.mod_lt _ (by omega)⟩))
    (idx : Fin (k - 2))
    (ext : Fin (d + 1) → V) (hext_inj : Function.Injective ext)
    (hext_adj : ∀ i : Fin d, G.Adj (ext i.castSucc) (ext i.succ))
    (hext_end : ext ⟨d, by omega⟩ = c idx)
    (hext_out : ∀ i : Fin d, ext i.castSucc ∉ Finset.univ.image c) :
    HasPathOfLen G k := by
  obtain ⟨p, hp_inj, hp_adj, _⟩ :=
    splice_ext_path_to_cycle_fwd G (by omega) (by omega) c hc_inj hc_adj idx ext
      hext_inj hext_adj hext_end hext_out
  have hp_long : HasPathOfLen G (d + (k - 2) - 1) := by
    refine ⟨fun i => p ⟨i.val, by omega⟩, ?_, ?_⟩
    · intro a b hab; have hv := congrArg Fin.val (hp_inj hab); dsimp only at hv; exact Fin.ext hv
    · intro i; simpa only [Fin.val_castSucc, Fin.val_succ] using hp_adj i
  exact hasPathOfLen_of_ge (by omega : k ≤ d + (k - 2) - 1) hp_long

/-- Distance-two exterior-`B` obstruction around a `(k - 2)`-cycle:
any external path of length `d ≥ 2` starting at `b ∈ B` and meeting `C_{k-2}` only at its last vertex
produces `HasPathOfLen G k` (via `blw_lemma8_dist_ge3` for `d ≥ 3` and Lemma 6 for `d = 2`). -/
theorem blw_lemma8_ext_B_dist_ge2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k d : ℕ} (hk : 5 ≤ k) (hd : 2 ≤ d)
    (c : Fin (k - 2) → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin (k - 2), G.Adj (c i) (c ⟨(i.val + 1) % (k - 2), Nat.mod_lt _ (by omega)⟩))
    (idx : Fin (k - 2))
    (ext : Fin (d + 1) → V) (hext_inj : Function.Injective ext)
    (hext_adj : ∀ i : Fin d, G.Adj (ext i.castSucc) (ext i.succ))
    (hext_end : ext ⟨d, by omega⟩ = c idx)
    (hext_out : ∀ i : Fin d, ext i.castSucc ∉ Finset.univ.image c)
    (hb_deg : k ≤ G.degree (ext ⟨0, by omega⟩)) :
    HasPathOfLen G k := by
  by_cases hd3 : 3 ≤ d
  · exact blw_lemma8_dist_ge3 G hk hd3 c hc_inj hc_adj idx ext hext_inj hext_adj hext_end hext_out
  · have hd2 : d = 2 := by omega
    by_contra hno
    obtain ⟨p, hp_inj, hp_adj, hp0⟩ :=
      splice_ext_path_to_cycle_fwd G (by omega) (by omega) c hc_inj hc_adj idx ext
        hext_inj hext_adj hext_end hext_out
    let p' : Fin k → V := fun i => p ⟨i.val, by omega⟩
    have hp'_inj : Function.Injective p' := fun a b hab => by
      have hv := congrArg Fin.val (hp_inj hab); dsimp only at hv; exact Fin.ext hv
    have hp'_adj : ∀ i : Fin (k - 1), G.Adj (p' ⟨i.val, by omega⟩) (p' ⟨i.val + 1, by omega⟩) :=
      fun i => hp_adj ⟨i.val, by omega⟩
    have hlt := blw_lemma6_no_km1_path_endpoint_B G (by omega) hno p' hp'_inj hp'_adj
    have hp'0 : p' ⟨0, by omega⟩ = ext ⟨0, by omega⟩ := by
      change p ⟨0, by omega⟩ = ext ⟨0, by omega⟩; exact hp0
    rw [hp'0] at hlt
    omega

/-- Insert an external vertex `u ∉ V(C)` adjacent to consecutive cycle vertices `c i` and `c (i⁺)`
to produce an `(m + 1)`-cycle (`HasCycleOfLen G (m + 1)`). -/
theorem insert_vert_into_cycle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (idx : Fin m) (u : V) (hu_out : u ∉ Finset.univ.image c)
    (hu_i : G.Adj u (c idx))
    (hu_next : G.Adj u (c ⟨(idx.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    HasCycleOfLen G (m + 1) := by
  have hm0 : 0 < m := by omega
  let op := openCycleFwd hm0 c ⟨(idx.val + 1) % m, Nat.mod_lt _ hm0⟩
  let c' : Fin (m + 1) → V := fun j => if hj : j.val = 0 then u else op ⟨j.val - 1, by omega⟩
  refine ⟨by omega, c', ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val = 0
    · by_cases hb : b.val = 0
      · exact Fin.ext (ha.trans hb.symm)
      · exfalso; simp only [c', dif_pos ha, dif_neg hb] at hab
        exact hu_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · by_cases hb : b.val = 0
      · exfalso; simp only [c', dif_neg ha, dif_pos hb] at hab
        exact hu_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · simp only [c', dif_neg ha, dif_neg hb] at hab
        have hv := congrArg Fin.val (openCycleFwd_injective hm0 hc_inj _ hab)
        dsimp only at hv; exact Fin.ext (by omega)
  · intro j
    by_cases hj0 : j.val = 0
    · simp only [c', dif_pos hj0]
      have h1 : (j.val + 1) % (m + 1) = 1 := by rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [dif_neg (by omega)]
      have hz : (⟨(j.val + 1) % (m + 1) - 1, by omega⟩ : Fin m) = ⟨0, hm0⟩ :=
        Fin.ext (by dsimp only; omega)
      dsimp only [op]; rw [hz, openCycleFwd_zero hm0 c _]
      exact hu_next
    · by_cases hjL : j.val = m
      · simp only [c', dif_neg hj0]
        have h1 : (j.val + 1) % (m + 1) = 0 := by rw [hjL, Nat.mod_self]
        rw [dif_pos h1]
        have hlast : op ⟨j.val - 1, by omega⟩ = c idx := by
          dsimp only [op, openCycleFwd]
          refine congrArg c (Fin.ext ?_)
          dsimp only
          have hadd : ((idx.val + 1) % m + (j.val - 1)) % m = (idx.val + m) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : idx.val + 1 + (j.val - 1) = idx.val + m := by omega
            rw [this]
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
        rw [hlast]
        exact hu_i.symm
      · simp only [c', dif_neg hj0]
        have hmod : (j.val + 1) % (m + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dif_neg (by omega)]
        have hstep := openCycleFwd_adj hm0 hc_adj ⟨(idx.val + 1) % m, Nat.mod_lt _ hm0⟩ ⟨j.val - 1, by omega⟩
        have h2 : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = ⟨(j.val + 1) % (m + 1) - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [h2] at hstep

/-- Chord-bridge path on an `m`-cycle: given an external vertex `x ∉ V(C)` adjacent to
two non-consecutive distinct cycle vertices `c i` and `c j`, produces an injective `m`-edge path
(`m + 1` vertices) starting at `c (i⁺)` and ending at `c (j⁺)`. -/
theorem chord_bridge_path_on_cycle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → V) (hc_inj : Function.Injective c)
    (hc_adj : ∀ r : Fin m, G.Adj (c r) (c ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (i j : Fin m) (hij : i ≠ j)
    (hni : j.val ≠ (i.val + 1) % m) (hnj : i.val ≠ (j.val + 1) % m)
    (x : V) (hx_out : x ∉ Finset.univ.image c)
    (hxi : G.Adj x (c i)) (hxj : G.Adj x (c j)) :
    ∃ p : Fin (m + 1) → V,
      Function.Injective p ∧
      (∀ r : Fin m, G.Adj (p ⟨r.val, by omega⟩) (p ⟨r.val + 1, by omega⟩)) ∧
      p ⟨0, by omega⟩ = c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∧
      p ⟨m, by omega⟩ = c ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  have hm0 : 0 < m := by omega
  let t : ℕ := (j.val + m - i.val) % m
  have ht_lt : t < m := Nat.mod_lt _ hm0
  have ht_eq : (i.val + t) % m = j.val := by
    dsimp only [t]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : i.val + (j.val + m - i.val) = j.val + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with h0 | h1
    · rw [h0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at ht_eq
      exact hij (Fin.ext ht_eq)
    · rw [h1] at ht_eq
      exact hni ht_eq.symm
  have ht_le : t ≤ m - 2 := by
    by_contra hgt
    have htL : t = m - 1 := by omega
    have h1 : (j.val + 1) % m = i.val := by
      rw [← ht_eq, htL, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : i.val + (m - 1) + 1 = i.val + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    exact hnj h1.symm
  -- Arc 1 (r < t): c ((i + 1 + r) % m), from c (i⁺) to c j
  -- Middle (r = t): x
  -- Arc 2 (r > t): c ((i + m - (r - (t + 1))) % m), from c i backward to c (j⁺)
  let p : Fin (m + 1) → V := fun r =>
    if h1 : r.val < t then c ⟨(i.val + 1 + r.val) % m, Nat.mod_lt _ hm0⟩
    else if h2 : r.val = t then x
    else c ⟨(i.val + m - (r.val - (t + 1))) % m, Nat.mod_lt _ hm0⟩
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha1 : a.val < t
    · by_cases hb1 : b.val < t
      · simp only [p, dif_pos ha1, dif_pos hb1] at hab
        have hv := congrArg Fin.val (hc_inj hab); dsimp only at hv
        have hEq := mod_add_cancel hm0 (by omega : 1 + a.val < m) (by omega : 1 + b.val < m) i.isLt
          (by simpa [Nat.add_assoc] using hv)
        exact Fin.ext (by omega)
      · by_cases hb2 : b.val = t
        · exfalso; simp only [p, dif_pos ha1, dif_neg hb1, dif_pos hb2] at hab
          exact hx_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · exfalso; simp only [p, dif_pos ha1, dif_neg hb1, dif_neg hb2] at hab
          have hv := congrArg Fin.val (hc_inj hab); dsimp only at hv
          -- Offset of a is 1 + a.val ∈ [1, t]; offset of b is (m - (b.val - t - 1)) % m ∈ {0} ∪ [t+1, m-1]
          have hb_off : (i.val + m - (b.val - (t + 1))) % m =
              (i.val + ((m - (b.val - (t + 1))) % m)) % m := by
            by_cases hbz : b.val = t + 1
            · rw [hbz, Nat.sub_self, Nat.sub_zero, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.add_mod_right]
            · have hpos : 0 < b.val - (t + 1) := by omega
              have hlt : m - (b.val - (t + 1)) < m := by omega
              rw [Nat.mod_eq_of_lt hlt]
              have hadd : i.val + m - (b.val - (t + 1)) = i.val + (m - (b.val - (t + 1))) := by omega
              rw [hadd]
          rw [hb_off] at hv
          have hEq := mod_add_cancel hm0 (by omega : 1 + a.val < m) (Nat.mod_lt _ hm0) i.isLt
            (by simpa [Nat.add_assoc] using hv)
          by_cases hbz : b.val = t + 1
          · rw [hbz, Nat.sub_self, Nat.sub_zero, Nat.mod_self] at hEq; omega
          · rw [Nat.mod_eq_of_lt (by omega : m - (b.val - (t + 1)) < m)] at hEq; omega
    · by_cases ha2 : a.val = t
      · by_cases hb1 : b.val < t
        · exfalso; simp only [p, dif_neg ha1, dif_pos ha2, dif_pos hb1] at hab
          exact hx_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · by_cases hb2 : b.val = t
          · exact Fin.ext (ha2.trans hb2.symm)
          · exfalso; simp only [p, dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at hab
            exact hx_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · by_cases hb1 : b.val < t
        · exfalso; simp only [p, dif_neg ha1, dif_neg ha2, dif_pos hb1] at hab
          have hv := congrArg Fin.val (hc_inj hab); dsimp only at hv
          have ha_off : (i.val + m - (a.val - (t + 1))) % m =
              (i.val + ((m - (a.val - (t + 1))) % m)) % m := by
            by_cases haz : a.val = t + 1
            · rw [haz, Nat.sub_self, Nat.sub_zero, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.add_mod_right]
            · rw [Nat.mod_eq_of_lt (by omega : m - (a.val - (t + 1)) < m)]
              have hadd : i.val + m - (a.val - (t + 1)) = i.val + (m - (a.val - (t + 1))) := by omega
              rw [hadd]
          rw [ha_off] at hv
          have hEq := mod_add_cancel hm0 (Nat.mod_lt _ hm0) (by omega : 1 + b.val < m) i.isLt
            (by simpa [Nat.add_assoc] using hv)
          by_cases haz : a.val = t + 1
          · rw [haz, Nat.sub_self, Nat.sub_zero, Nat.mod_self] at hEq; omega
          · rw [Nat.mod_eq_of_lt (by omega : m - (a.val - (t + 1)) < m)] at hEq; omega
        · by_cases hb2 : b.val = t
          · exfalso; simp only [p, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at hab
            exact hx_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          · simp only [p, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at hab
            have hv := congrArg Fin.val (hc_inj hab); dsimp only at hv
            have hEq := mod_sub_cancel hm0 (by omega : a.val - (t + 1) < m)
              (by omega : b.val - (t + 1) < m) i.isLt hv
            exact Fin.ext (by omega)
  · intro r
    by_cases hr1 : r.val + 1 < t
    · simp only [p, dif_pos (by omega : r.val < t), dif_pos hr1]
      have hstep := hc_adj ⟨(i.val + 1 + r.val) % m, Nat.mod_lt _ hm0⟩
      have hmod : ((i.val + 1 + r.val) % m + 1) % m = (i.val + 1 + (r.val + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hfin : (⟨((i.val + 1 + r.val) % m + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
          ⟨(i.val + 1 + (r.val + 1)) % m, Nat.mod_lt _ hm0⟩ := Fin.ext hmod
      rwa [hfin] at hstep
    · by_cases hr2 : r.val + 1 = t
      · simp only [p, dif_pos (by omega : r.val < t), dif_neg hr1, dif_pos hr2]
        have hcj : c ⟨(i.val + 1 + r.val) % m, Nat.mod_lt _ hm0⟩ = c j :=
          congrArg c (Fin.ext (by dsimp only; have : i.val + 1 + r.val = i.val + t := (by omega); rw [this, ht_eq]))
        rw [hcj]; exact hxj.symm
      · by_cases hr3 : r.val = t
        · simp only [p, dif_neg (by omega : ¬ r.val < t), dif_pos hr3,
            dif_neg (by omega : ¬ r.val + 1 < t), dif_neg (by omega : ¬ r.val + 1 = t)]
          have hci : c ⟨(i.val + m - (r.val + 1 - (t + 1))) % m, Nat.mod_lt _ hm0⟩ = c i :=
            congrArg c (Fin.ext (by
              dsimp only
              have : r.val + 1 - (t + 1) = 0 := by omega
              rw [this, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]))
          rw [hci]; exact hxi
        · simp only [p, dif_neg (by omega : ¬ r.val < t), dif_neg hr3,
            dif_neg (by omega : ¬ r.val + 1 < t), dif_neg (by omega : ¬ r.val + 1 = t)]
          have hstep := (hc_adj ⟨(i.val + m - (r.val + 1 - (t + 1))) % m, Nat.mod_lt _ hm0⟩).symm
          have hmod : ((i.val + m - (r.val + 1 - (t + 1))) % m + 1) % m =
              (i.val + m - (r.val - (t + 1))) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : i.val + m - (r.val + 1 - (t + 1)) + 1 = i.val + m - (r.val - (t + 1)) := by omega
            rw [this]
          have hfin : (⟨((i.val + m - (r.val + 1 - (t + 1))) % m + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
              ⟨(i.val + m - (r.val - (t + 1))) % m, Nat.mod_lt _ hm0⟩ := Fin.ext hmod
          rwa [hfin] at hstep
  · simp only [p, dif_pos (by omega : 0 < t)]
  · simp only [p, dif_neg (by omega : ¬ m < t), dif_neg (by omega : ¬ m = t)]
    refine congrArg c (Fin.ext ?_)
    dsimp only
    have h1 : i.val + m - (m - (t + 1)) = i.val + t + 1 := by omega
    rw [h1, Nat.add_mod (i.val + t) 1 m, ht_eq]
    simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]

/-! ## Section 3: Bazgan–Li–Woźniak Lemma 8 (Case 1, Case 2A, Case 2B, Full Theorem) -/

/-- Lemma 8 Case 1: Under `G.Connected`, `¬ HasPathOfLen G k`, and Lemma 5,
NO vertex `b ∈ B` can lie outside a `(k - 2)`-cycle `C` (`5 ≤ k`).
Exact neighborhood count: `W = N(b) \ V(C)` has `|W| ≥ 2`, `N_G(W) ⊆ {b}`, and `W ⊆ S`,
directly contradicting Lemma 5 (`|W| < 2 * |N_G(W)|`). -/
theorem blw_lemma8_case1_no_ext_B {n k : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hno : ¬ HasPathOfLen G k)
    (hL5 : BLWLemma5Prop (k := k) G)
    (c : Fin (k - 2) → Fin n) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin (k - 2), G.Adj (c i) (c ⟨(i.val + 1) % (k - 2), Nat.mod_lt _ (by omega)⟩))
    (b : Fin n) (hb_deg : k ≤ G.degree b) :
    b ∈ Finset.univ.image c := by
  by_contra hb_out
  -- Step 1: First contact from b to C must have d = 1 (by distance ≥ 2 obstruction)
  obtain ⟨d, hd1, idx, ext, hext_inj, hext_adj, hext0, hext_end, hext_out⟩ :=
    exists_first_contact_path G hconn (by omega) c b hb_out
  have hd_eq1 : d = 1 := by
    by_contra hne
    have hd2 : 2 ≤ d := by omega
    exact hno (blw_lemma8_ext_B_dist_ge2 G hk hd2 c hc_inj hc_adj idx ext
      hext_inj hext_adj hext_end hext_out (hext0.symm ▸ hb_deg))
  have hb_adj_c : G.Adj b (c idx) := by
    have hstep := hext_adj ⟨0, by omega⟩
    have h0 : (⟨0, by omega⟩ : Fin d).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
    have h1 : (⟨0, by omega⟩ : Fin d).succ = ⟨d, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [h0, h1, hext0, hext_end] at hstep
    exact hstep
  -- Step 2: W = N(b) \ V(C) has |W| ≥ k - (k - 2) = 2
  let C : Finset (Fin n) := Finset.univ.image c
  let W : Finset (Fin n) := G.neighborFinset b \ C
  have hC_card : C.card = k - 2 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hW_ge2 : 2 ≤ W.card := by
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset b) C
    have hinter : (G.neighborFinset b ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
    change 2 ≤ (G.neighborFinset b \ C).card
    omega
  -- Step 3: Every neighbor of any w1 ∈ W MUST be b (else a length-3 external path gives P_{k+1})
  have hN_W_only_b : ∀ w1 ∈ W, ∀ z : Fin n, G.Adj w1 z → z = b := by
    intro w1 hw1 z hw1z
    by_contra hzb
    rcases Finset.mem_sdiff.mp hw1 with ⟨hw1_nb, hw1_out⟩
    have hbw1 : G.Adj b w1 := (G.mem_neighborFinset b w1).mp hw1_nb
    have hw1_neb : w1 ≠ b := (G.ne_of_adj hbw1).symm
    have hzw1 : z ≠ w1 := (G.ne_of_adj hw1z).symm
    by_cases hzC : z ∈ C
    · -- Subcase 3a: z = c j ∈ C; pick w2 ∈ W \ {w1}, form length-3 path (w2, b, w1, c j)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzC
      have hW_er : 0 < (W.erase w1).card := by rw [Finset.card_erase_of_mem hw1]; omega
      obtain ⟨w2, hw2_er⟩ := Finset.card_pos.mp hW_er
      have hw2_ne1 : w2 ≠ w1 := (Finset.mem_erase.mp hw2_er).1
      rcases Finset.mem_sdiff.mp (Finset.mem_erase.mp hw2_er).2 with ⟨hw2_nb, hw2_out⟩
      have hbw2 : G.Adj b w2 := (G.mem_neighborFinset b w2).mp hw2_nb
      have hw2_neb : w2 ≠ b := (G.ne_of_adj hbw2).symm
      let ext3 : Fin 4 → Fin n := fun t =>
        if t.val = 0 then w2 else if t.val = 1 then b else if t.val = 2 then w1 else c j
      have hext3_inj : Function.Injective ext3 := by
        intro a₁ a₂ hEq
        have hcj_in : c j ∈ C := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        have hw2_nec : w2 ≠ c j := fun h => hw2_out (h ▸ hcj_in)
        have hb_nec : b ≠ c j := fun h => hb_out (h ▸ hcj_in)
        have hw1_nec : w1 ≠ c j := fun h => hw1_out (h ▸ hcj_in)
        fin_cases a₁ <;> fin_cases a₂ <;> simp [ext3] at hEq ⊢
        all_goals first
          | rfl
          | exact absurd hEq hw2_neb
          | exact absurd hEq.symm hw2_neb
          | exact absurd hEq hw2_ne1
          | exact absurd hEq.symm hw2_ne1
          | exact absurd hEq hw1_neb.symm
          | exact absurd hEq.symm hw1_neb.symm
          | exact absurd hEq hw2_nec
          | exact absurd hEq.symm hw2_nec
          | exact absurd hEq hb_nec
          | exact absurd hEq.symm hb_nec
          | exact absurd hEq hw1_nec
          | exact absurd hEq.symm hw1_nec
      have hext3_adj : ∀ t : Fin 3, G.Adj (ext3 t.castSucc) (ext3 t.succ) := by
        intro t; fin_cases t
        · exact hbw2.symm
        · exact hbw1
        · exact hw1z
      have hext3_out : ∀ t : Fin 3, ext3 t.castSucc ∉ C := by
        intro t; fin_cases t
        · exact hw2_out
        · exact hb_out
        · exact hw1_out
      exact hno (blw_lemma8_dist_ge3 G hk (le_refl 3) c hc_inj hc_adj j ext3
        hext3_inj hext3_adj rfl hext3_out)
    · -- Subcase 3b: z ∉ C and z ≠ b; form length-3 path (z, w1, b, c idx)
      let ext3 : Fin 4 → Fin n := fun t =>
        if t.val = 0 then z else if t.val = 1 then w1 else if t.val = 2 then b else c idx
      have hext3_inj : Function.Injective ext3 := by
        intro a₁ a₂ hEq
        have hci_in : c idx ∈ C := Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
        have hz_nec : z ≠ c idx := fun h => hzC (h ▸ hci_in)
        have hw1_nec : w1 ≠ c idx := fun h => hw1_out (h ▸ hci_in)
        have hb_nec : b ≠ c idx := fun h => hb_out (h ▸ hci_in)
        fin_cases a₁ <;> fin_cases a₂ <;> simp [ext3] at hEq ⊢
        all_goals first
          | rfl
          | exact absurd hEq hzw1
          | exact absurd hEq.symm hzw1
          | exact absurd hEq hzb
          | exact absurd hEq.symm hzb
          | exact absurd hEq hw1_neb
          | exact absurd hEq.symm hw1_neb
          | exact absurd hEq hz_nec
          | exact absurd hEq.symm hz_nec
          | exact absurd hEq hw1_nec
          | exact absurd hEq.symm hw1_nec
          | exact absurd hEq hb_nec
          | exact absurd hEq.symm hb_nec
      have hext3_adj : ∀ t : Fin 3, G.Adj (ext3 t.castSucc) (ext3 t.succ) := by
        intro t; fin_cases t
        · exact hw1z.symm
        · exact hbw1.symm
        · exact hb_adj_c
      have hext3_out : ∀ t : Fin 3, ext3 t.castSucc ∉ C := by
        intro t; fin_cases t
        · exact hzC
        · exact hw1_out
        · exact hb_out
      exact hno (blw_lemma8_dist_ge3 G hk (le_refl 3) c hc_inj hc_adj idx ext3
        hext3_inj hext3_adj rfl hext3_out)
  -- Step 4: Exact neighborhood count violates Lemma 5
  have hW_low : ∀ w ∈ W, G.degree w < k := by
    intro w hw
    have hsub : G.neighborFinset w ⊆ {b} := fun z hz =>
      Finset.mem_singleton.mpr (hN_W_only_b w hw z ((G.mem_neighborFinset w z).mp hz))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  have hNW_le1 : (Finset.univ.filter fun v : Fin n => ∃ w ∈ W, G.Adj v w).card ≤ 1 := by
    have hsub : (Finset.univ.filter fun v : Fin n => ∃ w ∈ W, G.Adj v w) ⊆ {b} := by
      intro v hv
      obtain ⟨w, hwW, hvw⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_singleton.mpr (hN_W_only_b w hwW v hvw.symm)
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  have hL5_W := hL5 W (Finset.card_pos.mp (by omega)) hW_low
  omega

/-- Lemma 8 Case 2A (`2 * k < n` regime, e.g. `H2`): all `B`-vertices on `C_{k-2}` is immediately
impossible since `2 * k < n ≤ 2 * |B| ≤ 2 * (k - 2)`. -/
theorem blw_lemma8_case2_all_B_on_cycle_2k_lt_n {n k : ℕ} (h2k : 2 * k < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (c : Fin (k - 2) → Fin n) (hc_inj : Function.Injective c)
    (hB_sub : ∀ b : Fin n, k ≤ G.degree b → b ∈ Finset.univ.image c) :
    False := by
  have hsub : (Finset.univ.filter fun v : Fin n => k ≤ G.degree v) ⊆ Finset.univ.image c :=
    fun v hv => hB_sub v (Finset.mem_filter.mp hv).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Lemma 8 Case 2B (General `n`, no `2 * k < n` hypothesis): all `B`-vertices on `C_{k-2}`
contradicts double-counting `e(I_B1, X)` where `I_B1 = {i ∈ I_B | i⁺ ∈ I_B}` and `X = V \ V(C)`,
since every `i ∈ I_B1` has `≥ 3` neighbors in `X` while every `x ∈ X` has `≤ 1` neighbor in `I_B1`
(by `insert_vert_into_cycle` + Lemma 7 and `chord_bridge_path_on_cycle` + Lemma 6 part 2). -/
theorem blw_lemma8_case2_all_B_on_cycle_general {n k : ℕ} (hn : 1 ≤ n) (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (hno : ¬ HasPathOfLen G k)
    (c : Fin (k - 2) → Fin n) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin (k - 2), G.Adj (c i) (c ⟨(i.val + 1) % (k - 2), Nat.mod_lt _ (by omega)⟩))
    (hB_sub : ∀ b : Fin n, k ≤ G.degree b → b ∈ Finset.univ.image c) :
    False := by
  have hkn : k + 1 ≤ n := lks_k_add_one_le_n hn G hS
  have hm3 : 3 ≤ k - 2 := by omega
  let m : ℕ := k - 2
  let C : Finset (Fin n) := Finset.univ.image c
  let X : Finset (Fin n) := Finset.univ \ C
  have hC_card : C.card = m := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hX_card : X.card = n - m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hC_card]
  have hX_ge3 : 3 ≤ X.card := by omega
  let B : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hS_B : n ≤ 2 * B.card := hS
  let IB : Finset (Fin m) := Finset.univ.filter fun i : Fin m => k ≤ G.degree (c i)
  have hB_eq : B.card = IB.card := by
    symm; refine Finset.card_bij (fun i _ => c i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ hij; exact hc_inj hij
    · intro v hv
      have hdv : k ≤ G.degree v := (Finset.mem_filter.mp hv).2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hB_sub v hdv)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩, rfl⟩
  let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnxt_inj : Function.Injective nxt := fun a b hab => by
    have hv := congrArg Fin.val hab; dsimp only [nxt] at hv
    exact Fin.ext (mod_add_cancel (by omega) a.isLt b.isLt (by omega : 1 < m) (by
      rw [Nat.add_comm 1 a.val, Nat.add_comm 1 b.val]; exact hv))
  let IB1 : Finset (Fin m) := IB.filter fun i => nxt i ∈ IB
  -- Step 1: |IB1| ≥ 2 * |B| - m ≥ n - m = |X|
  have hIB1_ge_X : X.card ≤ IB1.card := by
    have hdiff_le : (IB \ IB1).card ≤ (Finset.univ \ IB).card := by
      have himg : ((IB \ IB1).image nxt).card ≤ (Finset.univ \ IB).card := by
        refine Finset.card_le_card fun j hj => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        rcases Finset.mem_sdiff.mp hi with ⟨hiB, hi1⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hnxtB => ?_⟩
        exact hi1 (Finset.mem_filter.mpr ⟨hiB, hnxtB⟩)
      rwa [Finset.card_image_of_injective _ hnxt_inj] at himg
    have hsub : IB1 ⊆ IB := Finset.filter_subset _ _
    have hcard_diff : (IB \ IB1).card = IB.card - IB1.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hcard_compl : (Finset.univ \ IB).card = m - IB.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hIB_le_m : IB.card ≤ m := by
      have := Finset.card_le_univ IB; rwa [Fintype.card_fin] at this
    have hIB1_le_IB : IB1.card ≤ IB.card := Finset.card_le_card hsub
    omega
  -- Step 2: Every i ∈ IB1 has ≥ 3 neighbors in X
  have hdegX_ge3 : ∀ i ∈ IB1, 3 ≤ (X.filter fun x => G.Adj (c i) x).card := by
    intro i hi1
    have hi_deg : k ≤ G.degree (c i) := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
    have hci_mem : c i ∈ C := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hci_not_nb : c i ∉ G.neighborFinset (c i) := by
      rw [mem_neighborFinset]; exact G.loopless.irrefl _
    have hinter_le : (G.neighborFinset (c i) ∩ C).card ≤ m - 1 := by
      have hsub : G.neighborFinset (c i) ∩ C ⊆ C.erase (c i) := fun z hz =>
        Finset.mem_erase.mpr ⟨fun h => hci_not_nb (h ▸ (Finset.mem_inter.mp hz).1),
          (Finset.mem_inter.mp hz).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hci_mem, hC_card] at hle; exact hle
    have hsdiff_ge3 : 3 ≤ (G.neighborFinset (c i) \ C).card := by
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset (c i)) C
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart; omega
    have hsub_eq : G.neighborFinset (c i) \ C ⊆ X.filter fun x => G.Adj (c i) x := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hnb, hxC⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩,
        (G.mem_neighborFinset (c i) x).mp hnb⟩
    exact hsdiff_ge3.trans (Finset.card_le_card hsub_eq)
  -- Step 3: Every x ∈ X has ≤ 1 neighbor in IB1
  have hdegIB1_le1 : ∀ x ∈ X, (IB1.filter fun i => G.Adj (c i) x).card ≤ 1 := by
    intro x hxX
    have hx_out : x ∉ C := (Finset.mem_sdiff.mp hxX).2
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hij
    rcases Finset.mem_filter.mp hi with ⟨hi1, hix⟩
    rcases Finset.mem_filter.mp hj with ⟨hj1, hjx⟩
    have hi_nxt_deg : k ≤ G.degree (c (nxt i)) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).2).2
    have hj_nxt_deg : k ≤ G.degree (c (nxt j)) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hj1).2).2
    have hno_km1 : ¬ HasCycleOfLen G (k - 1) := blw_lemma7_no_km1_cycle hn (by omega) G hconn hS hno
    by_cases hni : j.val = (i.val + 1) % m
    · have hj_eq : j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hni
      have hC_km1 := insert_vert_into_cycle G hm3 c hc_inj hc_adj i x hx_out hix.symm (hj_eq ▸ hjx.symm)
      have heq_len : m + 1 = k - 1 := by omega
      exact hno_km1 (heq_len ▸ hC_km1)
    · by_cases hnj : i.val = (j.val + 1) % m
      · have hi_eq : i = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hnj
        have hC_km1 := insert_vert_into_cycle G hm3 c hc_inj hc_adj j x hx_out hjx.symm (hi_eq ▸ hix.symm)
        have heq_len : m + 1 = k - 1 := by omega
        exact hno_km1 (heq_len ▸ hC_km1)
      · obtain ⟨p, hp_inj, hp_adj, hp0, hpL⟩ :=
          chord_bridge_path_on_cycle G hm3 c hc_inj hc_adj i j hij hni hnj x hx_out hix.symm hjx.symm
        let p' : Fin (k - 1) → Fin n := fun r => p ⟨r.val, by omega⟩
        have hp'_inj : Function.Injective p' := fun a b hab => by
          have hv := congrArg Fin.val (hp_inj hab); dsimp only at hv; exact Fin.ext hv
        have hp'_adj : ∀ r : Fin (k - 2), G.Adj (p' ⟨r.val, by omega⟩) (p' ⟨r.val + 1, by omega⟩) :=
          fun r => hp_adj r
        have hp'0 : p' ⟨0, by omega⟩ = c (nxt i) := by change p ⟨0, by omega⟩ = c (nxt i); exact hp0
        have hp'L : p' ⟨k - 2, by omega⟩ = c (nxt j) := by change p ⟨m, by omega⟩ = c (nxt j); exact hpL
        have hlt := blw_lemma6_no_km2_path_both_B G (by omega) hno p' hp'_inj hp'_adj
          (hp'0.symm ▸ hi_nxt_deg)
        rw [hp'L] at hlt
        omega
  -- Step 4: Double-count edges between IB1 and X: 3 * |IB1| ≤ e(IB1, X) ≤ |X| ≤ |IB1|
  let E_IX := (IB1 ×ˢ X).filter fun p : Fin m × Fin n => G.Adj (c p.1) p.2
  have hlo : 3 * IB1.card ≤ E_IX.card := by
    have hsum_eq : ∑ i ∈ IB1, (X.filter fun x => G.Adj (c i) x).card = E_IX.card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]
    calc 3 * IB1.card = ∑ _i ∈ IB1, 3 := by simp [mul_comm]
      _ ≤ ∑ i ∈ IB1, (X.filter fun x => G.Adj (c i) x).card := Finset.sum_le_sum hdegX_ge3
      _ = E_IX.card := hsum_eq
  have hhi : E_IX.card ≤ X.card := by
    have hsum_eq : ∑ x ∈ X, (IB1.filter fun i => G.Adj (c i) x).card = E_IX.card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
    calc E_IX.card = ∑ x ∈ X, (IB1.filter fun i => G.Adj (c i) x).card := hsum_eq.symm
      _ ≤ ∑ _x ∈ X, 1 := Finset.sum_le_sum hdegIB1_le1
      _ = X.card := by simp
  omega

/-- Full Bazgan–Li–Woźniak Lemma 8: a connected LKS graph satisfying Lemma 5 with no `k`-edge path
contains no `(k - 2)`-cycle (`5 ≤ k`, arbitrary `n ≥ 1`). -/
theorem blw_lemma8_no_km2_cycle {n k : ℕ} (hn : 1 ≤ n) (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (hno : ¬ HasPathOfLen G k)
    (hL5 : BLWLemma5Prop (k := k) G) :
    ¬ HasCycleOfLen G (k - 2) := by
  rintro ⟨_, c, hc_inj, hc_adj⟩
  have hB_sub : ∀ b : Fin n, k ≤ G.degree b → b ∈ Finset.univ.image c :=
    fun b hb => blw_lemma8_case1_no_ext_B hk G hconn hno hL5 c hc_inj hc_adj b hb
  exact blw_lemma8_case2_all_B_on_cycle_general hn hk G hconn hS hno c hc_inj hc_adj hB_sub


/-- Exact verified statement of BLW Lemma 6 (part 1, both endpoints), proved in attempts 2–3. -/
def BLWLemma6Part1 {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  (∀ v : Fin k → Fin n, Function.Injective v →
    (∀ i : Fin (k - 1), G.Adj (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩)) →
    G.degree (v ⟨0, by omega⟩) < k ∧ G.degree (v ⟨k - 1, by omega⟩) < k)

/-- Exact verified statement of BLW Lemma 6 (part 2), proved in attempt 2. -/
def BLWLemma6Part2 {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ v : Fin (k - 1) → Fin n, Function.Injective v →
    (∀ i : Fin (k - 2), G.Adj (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩)) →
    k ≤ G.degree (v ⟨0, by omega⟩) → G.degree (v ⟨k - 2, by omega⟩) < k

/-- Insert `w ∉ V(P)` between `P j` and `P (j + 1)` on an `L`-vertex path `P`,
yielding an `(L + 1)`-vertex path with the SAME two endpoints `P 0` and `P (L - 1)`. -/
private theorem insert_vert_into_path {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {L : ℕ} (hL : 2 ≤ L)
    (P : Fin L → V) (hP_inj : Function.Injective P)
    (hP_adj : ∀ i : Fin (L - 1), G.Adj (P ⟨i.val, by omega⟩) (P ⟨i.val + 1, by omega⟩))
    (j : Fin L) (hj : j.val + 1 < L)
    (w : V) (hw_out : w ∉ Finset.univ.image P)
    (hw1 : G.Adj (P j) w) (hw2 : G.Adj w (P ⟨j.val + 1, hj⟩)) :
    ∃ Q : Fin (L + 1) → V,
      Function.Injective Q ∧
      (∀ i : Fin L, G.Adj (Q ⟨i.val, by omega⟩) (Q ⟨i.val + 1, by omega⟩)) ∧
      Q ⟨0, by omega⟩ = P ⟨0, by omega⟩ ∧
      Q ⟨L, by omega⟩ = P ⟨L - 1, by omega⟩ := by
  let Q : Fin (L + 1) → V := fun i =>
    if h1 : i.val ≤ j.val then P ⟨i.val, by omega⟩
    else if h2 : i.val = j.val + 1 then w
    else P ⟨i.val - 1, by omega⟩
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha1 : a.val ≤ j.val
    · by_cases hb1 : b.val ≤ j.val
      · simp only [Q, dif_pos ha1, dif_pos hb1] at hab
        have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; exact Fin.ext hv
      · by_cases hb2 : b.val = j.val + 1
        · exfalso; simp only [Q, dif_pos ha1, dif_neg hb1, dif_pos hb2] at hab
          exact hw_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · exfalso; simp only [Q, dif_pos ha1, dif_neg hb1, dif_neg hb2] at hab
          have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; omega
    · by_cases ha2 : a.val = j.val + 1
      · by_cases hb1 : b.val ≤ j.val
        · exfalso; simp only [Q, dif_neg ha1, dif_pos ha2, dif_pos hb1] at hab
          exact hw_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · by_cases hb2 : b.val = j.val + 1
          · exact Fin.ext (ha2.trans hb2.symm)
          · exfalso; simp only [Q, dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at hab
            exact hw_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · by_cases hb1 : b.val ≤ j.val
        · exfalso; simp only [Q, dif_neg ha1, dif_neg ha2, dif_pos hb1] at hab
          have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; omega
        · by_cases hb2 : b.val = j.val + 1
          · exfalso; simp only [Q, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at hab
            exact hw_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          · simp only [Q, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at hab
            have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; exact Fin.ext (by omega)
  · intro i
    by_cases hi1 : i.val + 1 ≤ j.val
    · simp only [Q, dif_pos (by omega : i.val ≤ j.val), dif_pos hi1]
      exact hP_adj ⟨i.val, by omega⟩
    · by_cases hi2 : i.val = j.val
      · simp only [Q, dif_pos (by omega : i.val ≤ j.val), dif_neg hi1, dif_pos (by omega : i.val + 1 = j.val + 1)]
        have hPj : P ⟨i.val, by omega⟩ = P j := congrArg P (Fin.ext hi2)
        rw [hPj]; exact hw1
      · by_cases hi3 : i.val = j.val + 1
        · simp only [Q, dif_neg (by omega : ¬ i.val ≤ j.val), dif_pos hi3,
            dif_neg (by omega : ¬ i.val + 1 ≤ j.val), dif_neg (by omega : ¬ i.val + 1 = j.val + 1)]
          have hP1 : P ⟨i.val + 1 - 1, by omega⟩ = P ⟨j.val + 1, hj⟩ :=
            congrArg P (Fin.ext (by dsimp only; omega))
          rw [hP1]; exact hw2
        · simp only [Q, dif_neg (by omega : ¬ i.val ≤ j.val), dif_neg hi3,
            dif_neg (by omega : ¬ i.val + 1 ≤ j.val), dif_neg (by omega : ¬ i.val + 1 = j.val + 1)]
          have hstep := hP_adj ⟨i.val - 1, by omega⟩
          have h2 : (⟨i.val - 1 + 1, by omega⟩ : Fin L) = ⟨i.val + 1 - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [h2] at hstep
  · simp only [Q, dif_pos (by omega : 0 ≤ j.val)]
  · simp only [Q, dif_neg (by omega : ¬ L ≤ j.val), dif_neg (by omega : ¬ L = j.val + 1)]

/-- Pósa-style rerouting on an `L`-vertex path `P`: given distinct `w, w' ∉ V(P)` with
`w ~ P j`, `w' ~ P 0`, `w' ~ P (j + 1)` and `1 ≤ j`, `j + 1 < L`, produces an `(L + 2)`-vertex
path `(w, P j, P (j - 1), ..., P 0, w', P (j + 1), ..., P (L - 1))` ending at `P (L - 1)`. -/
private theorem reroute_two_W1_path {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {L : ℕ} (hL : 3 ≤ L)
    (P : Fin L → V) (hP_inj : Function.Injective P)
    (hP_adj : ∀ i : Fin (L - 1), G.Adj (P ⟨i.val, by omega⟩) (P ⟨i.val + 1, by omega⟩))
    (j : Fin L) (hj1 : 1 ≤ j.val) (hj2 : j.val + 1 < L)
    (w w' : V) (hww' : w ≠ w')
    (hw_out : w ∉ Finset.univ.image P) (hw'_out : w' ∉ Finset.univ.image P)
    (hwj : G.Adj w (P j)) (hw'0 : G.Adj (P ⟨0, by omega⟩) w')
    (hw'j1 : G.Adj w' (P ⟨j.val + 1, hj2⟩)) :
    ∃ Q : Fin (L + 2) → V,
      Function.Injective Q ∧
      (∀ i : Fin (L + 1), G.Adj (Q ⟨i.val, by omega⟩) (Q ⟨i.val + 1, by omega⟩)) ∧
      Q ⟨L + 1, by omega⟩ = P ⟨L - 1, by omega⟩ := by
  -- Indices: 0 ↦ w; 1..(j+1) ↦ P (j + 1 - i); j+2 ↦ w'; (j+3)..(L+1) ↦ P (i - 2)
  let Q : Fin (L + 2) → V := fun i =>
    if h0 : i.val = 0 then w
    else if h1 : i.val ≤ j.val + 1 then P ⟨j.val + 1 - i.val, by omega⟩
    else if h2 : i.val = j.val + 2 then w'
    else P ⟨i.val - 2, by omega⟩
  have hQ_inj : Function.Injective Q := by
    intro a b hab
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · by_cases hb1 : b.val ≤ j.val + 1
        · exfalso; simp only [Q, dif_pos ha0, dif_neg hb0, dif_pos hb1] at hab
          exact hw_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · by_cases hb2 : b.val = j.val + 2
          · exfalso; simp only [Q, dif_pos ha0, dif_neg hb0, dif_neg hb1, dif_pos hb2] at hab
            exact hww' hab
          · exfalso; simp only [Q, dif_pos ha0, dif_neg hb0, dif_neg hb1, dif_neg hb2] at hab
            exact hw_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · by_cases ha1 : a.val ≤ j.val + 1
      · by_cases hb0 : b.val = 0
        · exfalso; simp only [Q, dif_neg ha0, dif_pos ha1, dif_pos hb0] at hab
          exact hw_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · by_cases hb1 : b.val ≤ j.val + 1
          · simp only [Q, dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_pos hb1] at hab
            have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; exact Fin.ext (by omega)
          · by_cases hb2 : b.val = j.val + 2
            · exfalso; simp only [Q, dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_neg hb1, dif_pos hb2] at hab
              exact hw'_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            · exfalso; simp only [Q, dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_neg hb1, dif_neg hb2] at hab
              have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; omega
      · by_cases ha2 : a.val = j.val + 2
        · by_cases hb0 : b.val = 0
          · exfalso; simp only [Q, dif_neg ha0, dif_neg ha1, dif_pos ha2, dif_pos hb0] at hab
            exact hww' hab.symm
          · by_cases hb1 : b.val ≤ j.val + 1
            · exfalso; simp only [Q, dif_neg ha0, dif_neg ha1, dif_pos ha2, dif_neg hb0, dif_pos hb1] at hab
              exact hw'_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            · by_cases hb2 : b.val = j.val + 2
              · exact Fin.ext (ha2.trans hb2.symm)
              · exfalso; simp only [Q, dif_neg ha0, dif_neg ha1, dif_pos ha2, dif_neg hb0, dif_neg hb1, dif_neg hb2] at hab
                exact hw'_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · by_cases hb0 : b.val = 0
          · exfalso; simp only [Q, dif_neg ha0, dif_neg ha1, dif_neg ha2, dif_pos hb0] at hab
            exact hw_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          · by_cases hb1 : b.val ≤ j.val + 1
            · exfalso; simp only [Q, dif_neg ha0, dif_neg ha1, dif_neg ha2, dif_neg hb0, dif_pos hb1] at hab
              have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; omega
            · by_cases hb2 : b.val = j.val + 2
              · exfalso; simp only [Q, dif_neg ha0, dif_neg ha1, dif_neg ha2, dif_neg hb0, dif_neg hb1, dif_pos hb2] at hab
                exact hw'_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
              · simp only [Q, dif_neg ha0, dif_neg ha1, dif_neg ha2, dif_neg hb0, dif_neg hb1, dif_neg hb2] at hab
                have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; exact Fin.ext (by omega)
  refine ⟨Q, hQ_inj, ?_, ?_⟩
  · intro i
    by_cases hi0 : i.val = 0
    · simp only [Q, dif_pos hi0, dif_neg (by omega : ¬ i.val + 1 = 0),
        dif_pos (by omega : i.val + 1 ≤ j.val + 1)]
      have hPj : P ⟨j.val + 1 - (i.val + 1), by omega⟩ = P j :=
        congrArg P (Fin.ext (by dsimp only; omega))
      rw [hPj]; exact hwj
    · by_cases hi1 : i.val + 1 ≤ j.val + 1
      · simp only [Q, dif_neg hi0, dif_pos (by omega : i.val ≤ j.val + 1),
          dif_neg (by omega : ¬ i.val + 1 = 0), dif_pos hi1]
        have hstep := (hP_adj ⟨j.val + 1 - (i.val + 1), by omega⟩).symm
        have h2 : (⟨j.val + 1 - (i.val + 1) + 1, by omega⟩ : Fin L) = ⟨j.val + 1 - i.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [h2] at hstep
      · by_cases hi2 : i.val = j.val + 1
        · simp only [Q, dif_neg hi0, dif_pos (by omega : i.val ≤ j.val + 1),
            dif_neg (by omega : ¬ i.val + 1 = 0), dif_neg hi1,
            dif_pos (by omega : i.val + 1 = j.val + 2)]
          have hP0 : P ⟨j.val + 1 - i.val, by omega⟩ = P ⟨0, by omega⟩ :=
            congrArg P (Fin.ext (by dsimp only; omega))
          rw [hP0]; exact hw'0
        · by_cases hi3 : i.val = j.val + 2
          · simp only [Q, dif_neg hi0, dif_neg (by omega : ¬ i.val ≤ j.val + 1), dif_pos hi3,
              dif_neg (by omega : ¬ i.val + 1 = 0), dif_neg hi1,
              dif_neg (by omega : ¬ i.val + 1 = j.val + 2)]
            have hP1 : P ⟨i.val + 1 - 2, by omega⟩ = P ⟨j.val + 1, hj2⟩ :=
              congrArg P (Fin.ext (by dsimp only; omega))
            rw [hP1]; exact hw'j1
          · simp only [Q, dif_neg hi0, dif_neg (by omega : ¬ i.val ≤ j.val + 1), dif_neg hi3,
              dif_neg (by omega : ¬ i.val + 1 = 0), dif_neg hi1,
              dif_neg (by omega : ¬ i.val + 1 = j.val + 2)]
            have hstep := hP_adj ⟨i.val - 2, by omega⟩
            have h2 : (⟨i.val - 2 + 1, by omega⟩ : Fin L) = ⟨i.val + 1 - 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [h2] at hstep
  · simp only [Q, dif_neg (by omega : ¬ L + 1 = 0), dif_neg (by omega : ¬ L + 1 ≤ j.val + 1),
      dif_neg (by omega : ¬ L + 1 = j.val + 2)]
    exact congrArg P (Fin.ext (by dsimp only; omega))

/-- **Bazgan–Li–Woźniak Theorem 4 inductive step for ALL `4 ≤ k ≤ 7`**:
Given a `(k - 1)`-edge path in an `S`-independent graph satisfying Lemmas 5, 6, 7, and (for `k ≥ 5`)
Lemma 8, proves `HasPathOfLen G k`. -/
theorem blw_thm4_step_k_le_7 {n k : ℕ} (hk4 : 4 ≤ k) (hk7 : k ≤ 7)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hSind : ∀ u v : Fin n, G.Adj u v → k ≤ G.degree u ∨ k ≤ G.degree v)
    (hPrev : HasPathOfLen G (k - 1))
    (hL5 : BLWLemma5Prop (k := k) G)
    (hL6_1 : ¬ HasPathOfLen G k → BLWLemma6Part1 (by omega : 1 ≤ k) G)
    (hL6_2 : ¬ HasPathOfLen G k → BLWLemma6Part2 (by omega : 2 ≤ k) G)
    (hL7_km1 : ¬ HasPathOfLen G k → ¬ HasCycleOfLen G (k - 1))
    (hL8 : 5 ≤ k → ¬ HasPathOfLen G k → ¬ HasCycleOfLen G (k - 2)) :
    HasPathOfLen G k := by
  by_contra hno
  have h61 := hL6_1 hno
  have h62 := hL6_2 hno
  have h7 := hL7_km1 hno
  rcases hPrev with ⟨p0, hp0_inj, hp0_adj⟩
  let q0 : Fin k → Fin n := fun i => p0 ⟨i.val, by omega⟩
  have hq0_inj : Function.Injective q0 := fun a b hab => by
    have hv := congrArg Fin.val (hp0_inj hab); dsimp only at hv; exact Fin.ext hv
  have hq0_adj : ∀ i : Fin (k - 1), G.Adj (q0 ⟨i.val, by omega⟩) (q0 ⟨i.val + 1, by omega⟩) := by
    intro i
    have hstep := hp0_adj i
    have h1 : i.castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
    have h2 : i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext (by simp only [Fin.val_succ])
    rw [h1, h2] at hstep; exact hstep
  have h_ends_S := h61 q0 hq0_inj hq0_adj
  have hb1_deg : k ≤ G.degree (q0 ⟨1, by omega⟩) := by
    rcases hSind _ _ (hq0_adj ⟨0, by omega⟩) with h0 | h1
    · dsimp only at h0; omega
    · exact h1
  have hb2_deg : k ≤ G.degree (q0 ⟨k - 2, by omega⟩) := by
    have hstep := hq0_adj ⟨k - 2, by omega⟩
    have h2 : (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h2] at hstep
    rcases hSind _ _ hstep with h1 | h2'
    · exact h1
    · omega
  -- Delete both endpoints to get the (k - 3)-edge path P on L = k - 2 vertices with b1, b2 ∈ B
  let L : ℕ := k - 2
  let P : Fin L → Fin n := fun i => q0 ⟨i.val + 1, by omega⟩
  have hP_inj : Function.Injective P := fun a b hab => by
    have hv := congrArg Fin.val (hq0_inj hab); dsimp only at hv; exact Fin.ext (by omega)
  have hP_adj : ∀ i : Fin (L - 1), G.Adj (P ⟨i.val, by omega⟩) (P ⟨i.val + 1, by omega⟩) := by
    intro i
    have hstep := hq0_adj ⟨i.val + 1, by omega⟩
    exact hstep
  let b1 : Fin n := P ⟨0, by omega⟩
  let b2 : Fin n := P ⟨L - 1, by omega⟩
  have hb1_B : k ≤ G.degree b1 := by simpa [b1, P] using hb1_deg
  have hb2_B : k ≤ G.degree b2 := by
    have heq : b2 = q0 ⟨k - 2, by omega⟩ := congrArg q0 (Fin.ext (by dsimp only; omega))
    rwa [heq]
  let VP : Finset (Fin n) := Finset.univ.image P
  have hVP_card : VP.card = L := by
    rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ, Fintype.card_fin]
  let W1 : Finset (Fin n) := G.neighborFinset b1 \ VP
  let W2 : Finset (Fin n) := G.neighborFinset b2 \ VP
  have hW1_ge3 : 3 ≤ W1.card := by
    have hmem : b1 ∈ VP := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hnot : b1 ∉ G.neighborFinset b1 := by rw [mem_neighborFinset]; exact G.loopless.irrefl _
    have hinter : (G.neighborFinset b1 ∩ VP).card ≤ L - 1 := by
      have hsub : G.neighborFinset b1 ∩ VP ⊆ VP.erase b1 := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem, hVP_card] at hle; exact hle
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset b1) VP
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
    change 3 ≤ (G.neighborFinset b1 \ VP).card; omega
  have hW2_ge3 : 3 ≤ W2.card := by
    have hmem : b2 ∈ VP := Finset.mem_image.mpr ⟨⟨L - 1, by omega⟩, Finset.mem_univ _, rfl⟩
    have hnot : b2 ∉ G.neighborFinset b2 := by rw [mem_neighborFinset]; exact G.loopless.irrefl _
    have hinter : (G.neighborFinset b2 ∩ VP).card ≤ L - 1 := by
      have hsub : G.neighborFinset b2 ∩ VP ⊆ VP.erase b2 := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem, hVP_card] at hle; exact hle
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset b2) VP
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
    change 3 ≤ (G.neighborFinset b2 \ VP).card; omega
  -- Every w ∈ W1 is in S (else (w, P 0, ..., P (L - 1)) violates Lemma 6 part 2)
  have hW1_S : ∀ w ∈ W1, G.degree w < k := by
    intro w hw
    by_contra hge; push Not at hge
    rcases Finset.mem_sdiff.mp hw with ⟨hnb, hout⟩
    have hadj : G.Adj w b1 := ((G.mem_neighborFinset b1 w).mp hnb).symm
    let Q : Fin (k - 1) → Fin n := fun i => if hi : i.val = 0 then w else P ⟨i.val - 1, by omega⟩
    have hQ_inj : Function.Injective Q := by
      intro a b hab
      by_cases ha : a.val = 0
      · by_cases hb : b.val = 0
        · exact Fin.ext (ha.trans hb.symm)
        · exfalso; simp only [Q, dif_pos ha, dif_neg hb] at hab
          exact hout (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · by_cases hb : b.val = 0
        · exfalso; simp only [Q, dif_neg ha, dif_pos hb] at hab
          exact hout (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · simp only [Q, dif_neg ha, dif_neg hb] at hab
          have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; exact Fin.ext (by omega)
    have hQ_adj : ∀ i : Fin (k - 2), G.Adj (Q ⟨i.val, by omega⟩) (Q ⟨i.val + 1, by omega⟩) := by
      intro i
      by_cases hi : i.val = 0
      · simp only [Q, dif_pos hi, dif_neg (by omega : ¬ i.val + 1 = 0)]
        have h0 : P ⟨i.val + 1 - 1, by omega⟩ = b1 := congrArg P (Fin.ext (by dsimp only; omega))
        rw [h0]; exact hadj
      · simp only [Q, dif_neg hi, dif_neg (by omega : ¬ i.val + 1 = 0)]
        have hstep := hP_adj ⟨i.val - 1, by omega⟩
        have h2 : (⟨i.val - 1 + 1, by omega⟩ : Fin L) = ⟨i.val + 1 - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [h2] at hstep
    have hlt := h62 Q hQ_inj hQ_adj (by
      have hQ0 : Q ⟨0, by omega⟩ = w := by simp only [Q, dif_pos rfl]
      rwa [hQ0])
    have hQL : Q ⟨k - 2, by omega⟩ = b2 := by
      simp only [Q, dif_neg (by omega : ¬ k - 2 = 0)]; rfl
    rw [hQL] at hlt; omega
  -- Every w ∈ W2 is in S (else (P 0, ..., P (L - 1), w) violates Lemma 6 part 2)
  have hW2_S : ∀ w ∈ W2, G.degree w < k := by
    intro w hw
    by_contra hge; push Not at hge
    rcases Finset.mem_sdiff.mp hw with ⟨hnb, hout⟩
    have hadj : G.Adj b2 w := (G.mem_neighborFinset b2 w).mp hnb
    let Q : Fin (k - 1) → Fin n := fun i => if hi : i.val < L then P ⟨i.val, hi⟩ else w
    have hQ_inj : Function.Injective Q := by
      intro a b hab
      by_cases ha : a.val < L
      · by_cases hb : b.val < L
        · simp only [Q, dif_pos ha, dif_pos hb] at hab
          have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; exact Fin.ext hv
        · exfalso; simp only [Q, dif_pos ha, dif_neg hb] at hab
          exact hout (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · by_cases hb : b.val < L
        · exfalso; simp only [Q, dif_neg ha, dif_pos hb] at hab
          exact hout (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · exact Fin.ext (by omega)
    have hQ_adj : ∀ i : Fin (k - 2), G.Adj (Q ⟨i.val, by omega⟩) (Q ⟨i.val + 1, by omega⟩) := by
      intro i
      by_cases hi : i.val + 1 < L
      · simp only [Q, dif_pos (by omega : i.val < L), dif_pos hi]
        exact hP_adj ⟨i.val, by omega⟩
      · simp only [Q, dif_pos (by omega : i.val < L), dif_neg hi]
        have hL' : P ⟨i.val, by omega⟩ = b2 := congrArg P (Fin.ext (by dsimp only; omega))
        rw [hL']; exact hadj
    have hlt := h62 Q hQ_inj hQ_adj (by
      have hQ0 : Q ⟨0, by omega⟩ = b1 := by simp only [Q, dif_pos (by omega : 0 < L)]; rfl
      rwa [hQ0])
    have hQL : Q ⟨k - 2, by omega⟩ = w := by simp only [Q, dif_neg (by omega : ¬ k - 2 < L)]
    rw [hQL] at hlt; omega
  -- W1 and W2 are disjoint (common vertex closes a (k - 1)-cycle, contradicting Lemma 7)
  have hW_disj : Disjoint W1 W2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_sdiff.mp hw1 with ⟨hnb1, hout⟩
    rcases Finset.mem_sdiff.mp hw2 with ⟨hnb2, _⟩
    have hadj1 : G.Adj w b1 := ((G.mem_neighborFinset b1 w).mp hnb1).symm
    have hadj2 : G.Adj b2 w := (G.mem_neighborFinset b2 w).mp hnb2
    let c : Fin (k - 1) → Fin n := fun i => if hi : i.val = 0 then w else P ⟨i.val - 1, by omega⟩
    refine h7 ⟨by omega, c, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.val = 0
      · by_cases hb : b.val = 0
        · exact Fin.ext (ha.trans hb.symm)
        · exfalso; simp only [c, dif_pos ha, dif_neg hb] at hab
          exact hout (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · by_cases hb : b.val = 0
        · exfalso; simp only [c, dif_neg ha, dif_pos hb] at hab
          exact hout (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · simp only [c, dif_neg ha, dif_neg hb] at hab
          have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; exact Fin.ext (by omega)
    · intro i
      by_cases hi0 : i.val = 0
      · simp only [c, dif_pos hi0]
        have h1 : (i.val + 1) % (k - 1) = 1 := by rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [dif_neg (by omega)]
        have h0 : P ⟨(i.val + 1) % (k - 1) - 1, by omega⟩ = b1 :=
          congrArg P (Fin.ext (by dsimp only; omega))
        rw [h0]; exact hadj1
      · by_cases hiL : i.val = k - 2
        · simp only [c, dif_neg hi0]
          have h0 : (i.val + 1) % (k - 1) = 0 := by
            have : i.val + 1 = k - 1 := by omega
            rw [this, Nat.mod_self]
          rw [dif_pos h0]
          have hL' : P ⟨i.val - 1, by omega⟩ = b2 := congrArg P (Fin.ext (by dsimp only; omega))
          rw [hL']; exact hadj2
        · simp only [c, dif_neg hi0]
          have hm : (i.val + 1) % (k - 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [dif_neg (by omega)]
          have hstep := hP_adj ⟨i.val - 1, by omega⟩
          have h2 : (⟨i.val - 1 + 1, by omega⟩ : Fin L) = ⟨(i.val + 1) % (k - 1) - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [h2] at hstep
  -- Every neighbor of w ∈ W1 lies in VP (else (z, w, P 0, ..., P (L - 1)) contradicts Lemma 6 part 1)
  have hNW1_sub : ∀ w ∈ W1, ∀ z : Fin n, G.Adj w z → z ∈ VP := by
    intro w hw z hwz
    by_contra hz_out
    rcases Finset.mem_sdiff.mp hw with ⟨hnb, hw_out⟩
    have hwb1 : G.Adj w b1 := ((G.mem_neighborFinset b1 w).mp hnb).symm
    have hzw : z ≠ w := (G.ne_of_adj hwz).symm
    let Q : Fin k → Fin n := fun i =>
      if h0 : i.val = 0 then z else if h1 : i.val = 1 then w else P ⟨i.val - 2, by omega⟩
    have hQ_inj : Function.Injective Q := by
      intro a b hab
      by_cases ha0 : a.val = 0
      · by_cases hb0 : b.val = 0
        · exact Fin.ext (ha0.trans hb0.symm)
        · by_cases hb1 : b.val = 1
          · exfalso; simp only [Q, dif_pos ha0, dif_neg hb0, dif_pos hb1] at hab; exact hzw hab
          · exfalso; simp only [Q, dif_pos ha0, dif_neg hb0, dif_neg hb1] at hab
            exact hz_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · by_cases ha1 : a.val = 1
        · by_cases hb0 : b.val = 0
          · exfalso; simp only [Q, dif_neg ha0, dif_pos ha1, dif_pos hb0] at hab; exact hzw hab.symm
          · by_cases hb1 : b.val = 1
            · exact Fin.ext (ha1.trans hb1.symm)
            · exfalso; simp only [Q, dif_neg ha0, dif_pos ha1, dif_neg hb0, dif_neg hb1] at hab
              exact hw_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · by_cases hb0 : b.val = 0
          · exfalso; simp only [Q, dif_neg ha0, dif_neg ha1, dif_pos hb0] at hab
            exact hz_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          · by_cases hb1 : b.val = 1
            · exfalso; simp only [Q, dif_neg ha0, dif_neg ha1, dif_neg hb0, dif_pos hb1] at hab
              exact hw_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            · simp only [Q, dif_neg ha0, dif_neg ha1, dif_neg hb0, dif_neg hb1] at hab
              have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; exact Fin.ext (by omega)
    have hQ_adj : ∀ i : Fin (k - 1), G.Adj (Q ⟨i.val, by omega⟩) (Q ⟨i.val + 1, by omega⟩) := by
      intro i
      by_cases hi0 : i.val = 0
      · simp only [Q, dif_pos hi0, dif_neg (by omega : ¬ i.val + 1 = 0),
          dif_pos (by omega : i.val + 1 = 1)]
        exact hwz.symm
      · by_cases hi1 : i.val = 1
        · simp only [Q, dif_neg hi0, dif_pos hi1, dif_neg (by omega : ¬ i.val + 1 = 0),
            dif_neg (by omega : ¬ i.val + 1 = 1)]
          have h0 : P ⟨i.val + 1 - 2, by omega⟩ = b1 := congrArg P (Fin.ext (by dsimp only; omega))
          rw [h0]; exact hwb1
        · simp only [Q, dif_neg hi0, dif_neg hi1, dif_neg (by omega : ¬ i.val + 1 = 0),
            dif_neg (by omega : ¬ i.val + 1 = 1)]
          have hstep := hP_adj ⟨i.val - 2, by omega⟩
          have h2 : (⟨i.val - 2 + 1, by omega⟩ : Fin L) = ⟨i.val + 1 - 2, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [h2] at hstep
    have hlt := (h61 Q hQ_inj hQ_adj).2
    have hQL : Q ⟨k - 1, by omega⟩ = b2 := by
      simp only [Q, dif_neg (by omega : ¬ k - 1 = 0), dif_neg (by omega : ¬ k - 1 = 1)]
      exact congrArg P (Fin.ext (by dsimp only; omega))
    rw [hQL] at hlt; omega
  -- Symmetrically, every neighbor of w ∈ W2 lies in VP
  have hNW2_sub : ∀ w ∈ W2, ∀ z : Fin n, G.Adj w z → z ∈ VP := by
    intro w hw z hwz
    by_contra hz_out
    rcases Finset.mem_sdiff.mp hw with ⟨hnb, hw_out⟩
    have hb2w : G.Adj b2 w := (G.mem_neighborFinset b2 w).mp hnb
    have hzw : z ≠ w := (G.ne_of_adj hwz).symm
    let Q : Fin k → Fin n := fun i =>
      if h1 : i.val < L then P ⟨i.val, h1⟩ else if h2 : i.val = L then w else z
    have hQ_inj : Function.Injective Q := by
      intro a b hab
      by_cases ha1 : a.val < L
      · by_cases hb1 : b.val < L
        · simp only [Q, dif_pos ha1, dif_pos hb1] at hab
          have hv := congrArg Fin.val (hP_inj hab); dsimp only at hv; exact Fin.ext hv
        · by_cases hb2 : b.val = L
          · exfalso; simp only [Q, dif_pos ha1, dif_neg hb1, dif_pos hb2] at hab
            exact hw_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          · exfalso; simp only [Q, dif_pos ha1, dif_neg hb1, dif_neg hb2] at hab
            exact hz_out (hab.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · by_cases ha2 : a.val = L
        · by_cases hb1 : b.val < L
          · exfalso; simp only [Q, dif_neg ha1, dif_pos ha2, dif_pos hb1] at hab
            exact hw_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          · by_cases hb2 : b.val = L
            · exact Fin.ext (ha2.trans hb2.symm)
            · exfalso; simp only [Q, dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at hab
              exact hzw hab.symm
        · by_cases hb1 : b.val < L
          · exfalso; simp only [Q, dif_neg ha1, dif_neg ha2, dif_pos hb1] at hab
            exact hz_out (hab ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          · by_cases hb2 : b.val = L
            · exfalso; simp only [Q, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at hab
              exact hzw hab
            · exact Fin.ext (by omega)
    have hQ_adj : ∀ i : Fin (k - 1), G.Adj (Q ⟨i.val, by omega⟩) (Q ⟨i.val + 1, by omega⟩) := by
      intro i
      by_cases hi1 : i.val + 1 < L
      · simp only [Q, dif_pos (by omega : i.val < L), dif_pos hi1]
        exact hP_adj ⟨i.val, by omega⟩
      · by_cases hi2 : i.val + 1 = L
        · simp only [Q, dif_pos (by omega : i.val < L), dif_neg hi1, dif_pos hi2]
          have hL' : P ⟨i.val, by omega⟩ = b2 := congrArg P (Fin.ext (by dsimp only; omega))
          rw [hL']; exact hb2w
        · simp only [Q, dif_neg (by omega : ¬ i.val < L), dif_pos (by omega : i.val = L),
            dif_neg hi1, dif_neg hi2]
          exact hwz
    have hlt := (h61 Q hQ_inj hQ_adj).1
    have hQ0 : Q ⟨0, by omega⟩ = b1 := by simp only [Q, dif_pos (by omega : 0 < L)]; rfl
    rw [hQ0] at hlt; omega
  -- Split k = 4 vs 5 ≤ k ≤ 7
  by_cases hk4_eq : k = 4
  · -- At k = 4, |VP| = 2 while |W1 ∪ W2| = |W1| + |W2| ≥ 6 ≥ 2 * 2, contradicting Lemma 5
    let W := W1 ∪ W2
    have hW_card : 6 ≤ W.card := by
      rw [Finset.card_union_of_disjoint hW_disj]; omega
    have hW_S : ∀ w ∈ W, G.degree w < k := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact hW1_S w h1
      · exact hW2_S w h2
    have hNW_le : (Finset.univ.filter fun v : Fin n => ∃ w ∈ W, G.Adj v w).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun v : Fin n => ∃ w ∈ W, G.Adj v w) ⊆ VP := by
        intro v hv
        obtain ⟨w, hwW, hvw⟩ := (Finset.mem_filter.mp hv).2
        rcases Finset.mem_union.mp hwW with h1 | h2
        · exact hNW1_sub w h1 v hvw.symm
        · exact hNW2_sub w h2 v hvw.symm
      exact (Finset.card_le_card hsub).trans (by rw [hVP_card]; omega)
    have hL5_W := hL5 W (Finset.card_pos.mp (by omega)) hW_S
    omega
  · -- At 5 ≤ k ≤ 7: ¬ G.Adj b1 b2 (by Lemma 8) gives |W1| ≥ 4, while I1 has no consecutive indices ⇒ |I1| ≤ 2
    have hk5 : 5 ≤ k := by omega
    have hno_km2 : ¬ HasCycleOfLen G (k - 2) := hL8 hk5 hno
    have hnb1b2 : ¬ G.Adj b1 b2 := by
      intro hadj
      refine hno_km2 ⟨by omega, P, hP_inj, ?_⟩
      intro i
      by_cases hi : i.val + 1 < L
      · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hi
        have hfin : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.val + 1, hi⟩ :=
          Fin.ext hmod
        rw [hfin]; exact hP_adj ⟨i.val, by omega⟩
      · have hiL : i.val = L - 1 := by omega
        have hmod : (i.val + 1) % L = 0 := by
          have : i.val + 1 = L := by omega
          rw [this, Nat.mod_self]
        have h1 : i = ⟨L - 1, by omega⟩ := Fin.ext hiL
        have hPi : P i = b2 := congrArg P h1
        have h2 : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
          Fin.ext hmod
        rw [h2, hPi]; exact hadj.symm
    have hW1_ge4 : 4 ≤ W1.card := by
      have hb1_mem : b1 ∈ VP := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hb2_mem : b2 ∈ VP := Finset.mem_image.mpr ⟨⟨L - 1, by omega⟩, Finset.mem_univ _, rfl⟩
      have hb1_ne_b2 : b1 ≠ b2 := fun h => by
        have hv := congrArg Fin.val (hP_inj h); dsimp only at hv; omega
      have hb2_mem_er : b2 ∈ VP.erase b1 := Finset.mem_erase.mpr ⟨hb1_ne_b2.symm, hb2_mem⟩
      have hinter : (G.neighborFinset b1 ∩ VP).card ≤ L - 2 := by
        have hsub : G.neighborFinset b1 ∩ VP ⊆ (VP.erase b1).erase b2 := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hnb, hxP⟩
          have hadj : G.Adj b1 x := (G.mem_neighborFinset b1 x).mp hnb
          refine Finset.mem_erase.mpr ⟨fun h => hnb1b2 (h ▸ hadj), ?_⟩
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hxP⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hb2_mem_er, Finset.card_erase_of_mem hb1_mem, hVP_card] at hle
        exact hle
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset b1) VP
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
      change 4 ≤ (G.neighborFinset b1 \ VP).card; omega
    let I1 : Finset (Fin L) := Finset.univ.filter fun j : Fin L => ∃ w ∈ W1, G.Adj w (P j)
    have hL_not_I1 : ⟨L - 1, by omega⟩ ∉ I1 := by
      intro hmem
      obtain ⟨w, hw1, hwb2⟩ := (Finset.mem_filter.mp hmem).2
      have hw_out : w ∉ VP := (Finset.mem_sdiff.mp hw1).2
      have hw2 : w ∈ W2 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset b2 w).mpr hwb2.symm, hw_out⟩
      exact Finset.disjoint_left.mp hW_disj hw1 hw2
    have hno_consec : ∀ j : Fin L, ∀ hj : j.val + 1 < L, j ∈ I1 → ⟨j.val + 1, hj⟩ ∉ I1 := by
      intro j hj hj1 hj2
      obtain ⟨w, hw1, hwj⟩ := (Finset.mem_filter.mp hj1).2
      obtain ⟨w', hw'1, hw'j1⟩ := (Finset.mem_filter.mp hj2).2
      have hw_out : w ∉ VP := (Finset.mem_sdiff.mp hw1).2
      have hw'_out : w' ∉ VP := (Finset.mem_sdiff.mp hw'1).2
      have hw'0 : G.Adj b1 w' := (G.mem_neighborFinset b1 w').mp (Finset.mem_sdiff.mp hw'1).1
      by_cases heq : w = w'
      · subst heq
        obtain ⟨Q, hQ_inj, hQ_adj, hQ0, hQL⟩ :=
          insert_vert_into_path G (by omega) P hP_inj hP_adj j hj w hw_out hwj.symm hw'j1
        let Q' : Fin (k - 1) → Fin n := fun i => Q ⟨i.val, by omega⟩
        have hQ'_inj : Function.Injective Q' := fun a b hab => by
          have hv := congrArg Fin.val (hQ_inj hab); dsimp only at hv; exact Fin.ext hv
        have hQ'_adj : ∀ i : Fin (k - 2), G.Adj (Q' ⟨i.val, by omega⟩) (Q' ⟨i.val + 1, by omega⟩) :=
          fun i => hQ_adj i
        have hlt := h62 Q' hQ'_inj hQ'_adj (by
          have : Q' ⟨0, by omega⟩ = b1 := by simpa [Q'] using hQ0
          rwa [this])
        have hQL' : Q' ⟨k - 2, by omega⟩ = b2 := by simpa [Q'] using hQL
        rw [hQL'] at hlt; omega
      · by_cases hj0 : j.val = 0
        · have hw'j : G.Adj (P j) w' := by
            have : P j = b1 := congrArg P (Fin.ext hj0)
            rwa [this]
          obtain ⟨Q, hQ_inj, hQ_adj, hQ0, hQL⟩ :=
            insert_vert_into_path G (by omega) P hP_inj hP_adj j hj w' hw'_out hw'j hw'j1
          let Q' : Fin (k - 1) → Fin n := fun i => Q ⟨i.val, by omega⟩
          have hQ'_inj : Function.Injective Q' := fun a b hab => by
            have hv := congrArg Fin.val (hQ_inj hab); dsimp only at hv; exact Fin.ext hv
          have hQ'_adj : ∀ i : Fin (k - 2), G.Adj (Q' ⟨i.val, by omega⟩) (Q' ⟨i.val + 1, by omega⟩) :=
            fun i => hQ_adj i
          have hlt := h62 Q' hQ'_inj hQ'_adj (by
            have : Q' ⟨0, by omega⟩ = b1 := by simpa [Q'] using hQ0
            rwa [this])
          have hQL' : Q' ⟨k - 2, by omega⟩ = b2 := by simpa [Q'] using hQL
          rw [hQL'] at hlt; omega
        · obtain ⟨Q, hQ_inj, hQ_adj, hQL⟩ :=
            reroute_two_W1_path G (by omega) P hP_inj hP_adj j (by omega) hj w w' heq
              hw_out hw'_out hwj hw'0 hw'j1
          let Q' : Fin k → Fin n := fun i => Q ⟨i.val, by omega⟩
          have hQ'_inj : Function.Injective Q' := fun a b hab => by
            have hv := congrArg Fin.val (hQ_inj hab); dsimp only at hv; exact Fin.ext hv
          have hQ'_adj : ∀ i : Fin (k - 1), G.Adj (Q' ⟨i.val, by omega⟩) (Q' ⟨i.val + 1, by omega⟩) :=
            fun i => hQ_adj ⟨i.val, by omega⟩
          have hlt := (h61 Q' hQ'_inj hQ'_adj).2
          have hQL' : Q' ⟨k - 1, by omega⟩ = b2 := by
            have : Q ⟨k - 1, by omega⟩ = Q ⟨L + 1, by omega⟩ :=
              congrArg Q (Fin.ext (by dsimp only; omega))
            exact this.trans hQL
          rw [hQL'] at hlt; omega
    -- Bound 2 * |I1| ≤ L ≤ 5 ⇒ |I1| ≤ 2
    let shift1 : Fin L → Fin L := fun j => ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have h2I1 : 2 * I1.card ≤ L := by
      have hI1_lt : ∀ j ∈ I1, j.val + 1 < L := by
        intro j hj
        by_contra hge
        have heq : j = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hL_not_I1 (heq ▸ hj)
      have hdisj : Disjoint I1 (I1.image shift1) := by
        rw [Finset.disjoint_left]
        intro x hxI hxS
        obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hxS
        have hlt := hI1_lt j hjI
        have hmod : shift1 j = ⟨j.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hmod] at hxI
        exact hno_consec j hlt hjI hxI
      have hcard_img : (I1.image shift1).card = I1.card := by
        refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
        have ha' := hI1_lt a ha; have hb' := hI1_lt b hb
        have hv := congrArg Fin.val hab; dsimp only [shift1] at hv
        rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv
        exact Fin.ext (by omega)
      have hunion : (I1 ∪ I1.image shift1).card ≤ L := by
        have := Finset.card_le_univ (I1 ∪ I1.image shift1)
        rwa [Fintype.card_fin] at this
      rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hunion
      omega
    have hNW1_le2 : (Finset.univ.filter fun v : Fin n => ∃ w ∈ W1, G.Adj v w).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun v : Fin n => ∃ w ∈ W1, G.Adj v w) ⊆ I1.image P := by
        intro v hv
        obtain ⟨w, hwW, hvw⟩ := (Finset.mem_filter.mp hv).2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hNW1_sub w hwW v hvw.symm)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwW, hvw.symm⟩, rfl⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
    have hL5_W1 := hL5 W1 (Finset.card_pos.mp (by omega)) hW1_S
    omega


/-! ## Section 5: Connected-component reduction (reused from R1 by @Jakeybakeypants, PR #137637) -/

lemma lks_reduce_connected {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj),
      G'.Connected ∧
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => k ≤ G'.degree v).card ∧
      Nonempty (G'.Copy G) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hS_le : n ≤ 2 * S.card := by convert hS
  have hsum_univ :
      ∑ c : G.ConnectedComponent,
        (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card = n := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ G.connectedComponentMk
    simpa [Finset.card_univ, Fintype.card_fin] using h1
  have hsum_S :
      ∑ c : G.ConnectedComponent,
        (S.filter fun v : Fin n => G.connectedComponentMk v = c).card = S.card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter S Finset.univ G.connectedComponentMk
    simpa using h1
  have hex_c : ∃ c : G.ConnectedComponent,
      (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card ≤
        2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c).card := by
    by_contra hno
    push Not at hno
    have hlt_sum :
        ∑ c : G.ConnectedComponent,
          2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c).card <
        ∑ c : G.ConnectedComponent,
          (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card := by
      have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0, hn⟩⟩
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hno c
    rw [← Finset.mul_sum, hsum_S, hsum_univ] at hlt_sum
    omega
  rcases hex_c with ⟨c₀, hc₀⟩
  let m : ℕ := Fintype.card c₀.supp
  let e : c₀.supp ≃ Fin m := Fintype.equivFin c₀.supp
  let G' : SimpleGraph (Fin m) := c₀.toSimpleGraph.comap e.symm
  have hm1 : 1 ≤ m := by
    obtain ⟨v₀, hv₀⟩ := c₀.nonempty_supp
    exact Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
  let heIso : c₀.toSimpleGraph ≃g G' :=
    ⟨e, fun {u v} => by simp [G', Equiv.symm_apply_apply]⟩
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hconn' : G'.Connected := by
    refine Connected.mk fun x y => ?_
    have hreach := c₀.connected_toSimpleGraph (e.symm x) (e.symm y)
    let hhom : c₀.toSimpleGraph →g G' :=
      ⟨e, fun {u v} h => by simpa [G', Equiv.symm_apply_apply] using h⟩
    have hmapped := hreach.map hhom
    dsimp only [hhom] at hmapped
    change G'.Reachable (e (e.symm x)) (e (e.symm y)) at hmapped
    rwa [e.apply_symm_apply, e.apply_symm_apply] at hmapped
  have hdeg_supp : ∀ v : c₀.supp, c₀.toSimpleGraph.degree v = G.degree v.1 := by
    intro v
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact hw
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwc : w ∈ c₀.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        have hvc : G.connectedComponentMk v.1 = c₀ := (ConnectedComponent.mem_supp_iff _ _).mp v.2
        rw [← hvc]
        exact (ConnectedComponent.sound hw.reachable).symm
      refine ⟨⟨w, hwc⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hw
  have hdeg' : ∀ u : Fin m, G'.degree u = G.degree (e.symm u).1 := by
    intro u
    have h1 : G'.degree u = c₀.toSimpleGraph.degree (e.symm u) := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact hw
      · intro a _ b _ hab
        exact e.symm.injective hab
      · intro w hw
        rw [mem_neighborFinset] at hw
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        rw [mem_neighborFinset]
        simpa [G', Equiv.symm_apply_apply] using hw
    rw [h1, hdeg_supp]
  have hm_card :
      m = (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    refine ⟨fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mp v.2⟩,
      fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mpr v.2⟩,
      fun v => rfl, fun v => rfl⟩
  have hS'_card :
      (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card =
        (S.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := by
    refine Finset.card_bij (fun u _ => (e.symm u).1) ?_ ?_ ?_
    · intro u hu
      have hku : k ≤ G.degree (e.symm u).1 := by
        rw [← hdeg']
        exact (Finset.mem_filter.mp hu).2
      have hcu : G.connectedComponentMk (e.symm u).1 = c₀ :=
        (ConnectedComponent.mem_supp_iff _ _).mp (e.symm u).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku⟩, hcu⟩
    · intro a _ b _ hab
      exact e.symm.injective (Subtype.ext hab)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, hvc⟩
      have hv_deg : k ≤ G.degree v := (Finset.mem_filter.mp hvS).2
      have hv_supp : v ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hvc
      refine ⟨e ⟨v, hv_supp⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hdeg', e.symm_apply_apply]
      exact hv_deg
  have hS' : m ≤ 2 * (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card := by
    calc
      m = (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := hm_card
      _ ≤ 2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := hc₀
      _ = 2 * (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card := by rw [hS'_card]
  have hcopy : Copy G' G :=
    (c₀.toSimpleGraph_hom.toCopy Subtype.val_injective).comp heIso.symm.toCopy
  exact ⟨m, hm1, G', inferInstance, hconn', hS', ⟨hcopy⟩⟩


/-! ## Section 6: Base cases (`k = 0..3`), Connected Path Induction (`k ≤ 7`), and Corollary 9 -/

/-- If `G` is NOT connected, any connected `G' : SimpleGraph (Fin m)` with `G'.Copy G`
must have strictly fewer vertices (`m < n`). -/
theorem card_lt_of_copy_of_not_connected {n m : ℕ}
    {G : SimpleGraph (Fin n)} {G' : SimpleGraph (Fin m)}
    (hconn' : G'.Connected) (hnot : ¬ G.Connected) (hcopy : G'.Copy G) :
    m < n := by
  have hle : m ≤ n := by
    have := Fintype.card_le_of_injective hcopy hcopy.injective
    simpa only [Fintype.card_fin] using this
  by_contra hge
  have hm_eq : m = n := by omega
  subst hm_eq
  have hsurj : Function.Surjective hcopy := Finite.injective_iff_surjective.mp hcopy.injective
  have hne : Nonempty (Fin m) := hconn'.nonempty
  apply hnot
  refine Connected.mk fun x y => ?_
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  exact (hconn' a b).map hcopy.toHom

theorem blw_thm4_k0 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) : HasPathOfLen G 0 :=
  ⟨fun _ => ⟨0, hn⟩, fun a b _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩

theorem blw_thm4_k1 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 1 ≤ G.degree v).card) :
    HasPathOfLen G 1 := by
  have hpos : 0 < (Finset.univ.filter fun v : Fin n => 1 ≤ G.degree v).card := by omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  have hdb : 1 ≤ G.degree b := (Finset.mem_filter.mp hb).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdb
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset b).card)
  have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp hu
  have hne : b ≠ u := G.ne_of_adj hbu
  let v : Fin 2 → Fin n := fun i => if i.val = 0 then b else u
  refine ⟨v, ?_, ?_⟩
  · intro a c hac
    fin_cases a <;> fin_cases c <;> simp [v] at hac ⊢
    · exact absurd hac hne
    · exact absurd hac.symm hne
  · intro i; fin_cases i; exact hbu

theorem blw_thm4_k2 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 2 ≤ G.degree v).card) :
    HasPathOfLen G 2 := by
  have hpos : 0 < (Finset.univ.filter fun v : Fin n => 2 ≤ G.degree v).card := by omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  have hdb : 2 ≤ G.degree b := (Finset.mem_filter.mp hb).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdb
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset b).card)
  obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hu1]; omega : 0 < ((G.neighborFinset b).erase u1).card)
  have hu2_ne1 : u2 ≠ u1 := (Finset.mem_erase.mp hu2).1
  have hadj1 : G.Adj b u1 := (G.mem_neighborFinset b u1).mp hu1
  have hadj2 : G.Adj b u2 := (G.mem_neighborFinset b u2).mp (Finset.mem_erase.mp hu2).2
  have hb1 : b ≠ u1 := G.ne_of_adj hadj1
  have hb2 : b ≠ u2 := G.ne_of_adj hadj2
  let v : Fin 3 → Fin n := fun i => if i.val = 0 then u1 else if i.val = 1 then b else u2
  refine ⟨v, ?_, ?_⟩
  · intro a c hac
    fin_cases a <;> fin_cases c <;> simp [v] at hac ⊢
    all_goals first
      | exact absurd hac hb1.symm
      | exact absurd hac.symm hb1.symm
      | exact absurd hac hu2_ne1.symm
      | exact absurd hac.symm hu2_ne1.symm
      | exact absurd hac hb2
      | exact absurd hac.symm hb2
  · intro i; fin_cases i
    · exact hadj1.symm
    · exact hadj2

/-- Base case `k = 3`: every graph with `1 ≤ n ≤ 2 * |B_3(G)|` contains a `3`-edge path (`P_4`). -/
theorem blw_thm4_k3 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 3 ≤ G.degree v).card) :
    HasPathOfLen G 3 := by
  let B : Finset (Fin n) := Finset.univ.filter fun v : Fin n => 3 ≤ G.degree v
  have hS_B : n ≤ 2 * B.card := hS
  by_cases hB_adj : ∃ s1 ∈ B, ∃ s2 ∈ B, G.Adj s1 s2
  · rcases hB_adj with ⟨s1, hs1, s2, hs2, hs12⟩
    have hd1 : 3 ≤ (G.neighborFinset s1).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact (Finset.mem_filter.mp hs1).2
    have hd2 : 3 ≤ (G.neighborFinset s2).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact (Finset.mem_filter.mp hs2).2
    have hs2_nb : s2 ∈ G.neighborFinset s1 := (G.mem_neighborFinset s1 s2).mpr hs12
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hs2_nb]; omega : 0 < ((G.neighborFinset s1).erase s2).card)
    have hu0_ne2 : u0 ≠ s2 := (Finset.mem_erase.mp hu0).1
    have hu01 : G.Adj s1 u0 := (G.mem_neighborFinset s1 u0).mp (Finset.mem_erase.mp hu0).2
    have hu0_ne1 : u0 ≠ s1 := (G.ne_of_adj hu01).symm
    have hs1_nb : s1 ∈ G.neighborFinset s2 := (G.mem_neighborFinset s2 s1).mpr hs12.symm
    have hrem : 1 ≤ (((G.neighborFinset s2).erase s1).erase u0).card := by
      have h1 : ((G.neighborFinset s2).erase s1).card = (G.neighborFinset s2).card - 1 :=
        Finset.card_erase_of_mem hs1_nb
      have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset s2).erase s1) (a := u0)
      omega
    obtain ⟨u3, hu3⟩ := Finset.card_pos.mp hrem
    have hu3_ne0 : u3 ≠ u0 := (Finset.mem_erase.mp hu3).1
    have hu3_ne1 : u3 ≠ s1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3).2).1
    have hu32 : G.Adj s2 u3 :=
      (G.mem_neighborFinset s2 u3).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu3).2).2
    have hu3_ne2 : u3 ≠ s2 := (G.ne_of_adj hu32).symm
    have hs12_ne : s1 ≠ s2 := G.ne_of_adj hs12
    let v : Fin 4 → Fin n := fun i =>
      if i.val = 0 then u0 else if i.val = 1 then s1 else if i.val = 2 then s2 else u3
    refine ⟨v, ?_, ?_⟩
    · intro a c hac
      fin_cases a <;> fin_cases c <;> simp [v] at hac ⊢
      all_goals first
        | exact absurd hac hu0_ne1 | exact absurd hac.symm hu0_ne1
        | exact absurd hac hu0_ne2 | exact absurd hac.symm hu0_ne2
        | exact absurd hac hu3_ne0.symm | exact absurd hac.symm hu3_ne0.symm
        | exact absurd hac hs12_ne | exact absurd hac.symm hs12_ne
        | exact absurd hac hu3_ne1.symm | exact absurd hac.symm hu3_ne1.symm
        | exact absurd hac hu3_ne2.symm | exact absurd hac.symm hu3_ne2.symm
    · intro i; fin_cases i
      · exact hu01.symm
      · exact hs12
      · exact hu32
  · push Not at hB_adj
    have hB_pos : 1 ≤ B.card := by omega
    have hbip : ∃ t1 ∈ Finset.univ \ B, 2 ≤ (B.filter fun s => G.Adj s t1).card := by
      by_contra hnone
      push Not at hnone
      let E_BT := (B ×ˢ (Finset.univ \ B)).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
      have hlo : 3 * B.card ≤ E_BT.card := by
        have hbi : ∑ s ∈ B, ((Finset.univ \ B).filter fun t => G.Adj s t).card = E_BT.card := by
          rw [Finset.card_filter, Finset.sum_product]
          exact Finset.sum_congr rfl fun s _ => by rw [Finset.card_filter]
        have hdeg : ∀ s ∈ B, 3 ≤ ((Finset.univ \ B).filter fun t => G.Adj s t).card := by
          intro s hs
          have hsub : G.neighborFinset s ⊆ (Finset.univ \ B).filter fun t => G.Adj s t := by
            intro t ht
            have hst : G.Adj s t := (G.mem_neighborFinset s t).mp ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ t,
              fun htB => hB_adj s hs t htB hst⟩, hst⟩
          have hd : 3 ≤ (G.neighborFinset s).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact (Finset.mem_filter.mp hs).2
          exact hd.trans (Finset.card_le_card hsub)
        calc 3 * B.card = ∑ _s ∈ B, 3 := by simp [mul_comm]
          _ ≤ ∑ s ∈ B, ((Finset.univ \ B).filter fun t => G.Adj s t).card := Finset.sum_le_sum hdeg
          _ = E_BT.card := hbi
      have hhi : E_BT.card ≤ (Finset.univ \ B).card := by
        have hbi : ∑ t ∈ Finset.univ \ B, (B.filter fun s => G.Adj s t).card = E_BT.card := by
          rw [Finset.card_filter, Finset.sum_product_right]
          exact Finset.sum_congr rfl fun t _ => by rw [Finset.card_filter]
        calc E_BT.card = ∑ t ∈ Finset.univ \ B, (B.filter fun s => G.Adj s t).card := hbi.symm
          _ ≤ ∑ _t ∈ Finset.univ \ B, 1 := Finset.sum_le_sum fun t ht => by
              have := hnone t ht; omega
          _ = (Finset.univ \ B).card := by simp
      have hcompl : (Finset.univ \ B).card = n - B.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    rcases hbip with ⟨t1, ht1_mem, ht1_deg⟩
    obtain ⟨s1, hs1_f⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter fun s => G.Adj s t1).card)
    obtain ⟨s2, hs2_f⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hs1_f]; omega :
      0 < ((B.filter fun s => G.Adj s t1).erase s1).card)
    have hs12 : s2 ≠ s1 := (Finset.mem_erase.mp hs2_f).1
    rcases Finset.mem_filter.mp hs1_f with ⟨hs1B, hs1t1⟩
    rcases Finset.mem_filter.mp (Finset.mem_erase.mp hs2_f).2 with ⟨hs2B, hs2t1⟩
    have hd2 : 3 ≤ (G.neighborFinset s2).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact (Finset.mem_filter.mp hs2B).2
    have ht1_nb : t1 ∈ G.neighborFinset s2 := (G.mem_neighborFinset s2 t1).mpr hs2t1
    obtain ⟨t2, ht2_er⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ht1_nb]; omega : 0 < ((G.neighborFinset s2).erase t1).card)
    have ht2_ne1 : t2 ≠ t1 := (Finset.mem_erase.mp ht2_er).1
    have hs2t2 : G.Adj s2 t2 := (G.mem_neighborFinset s2 t2).mp (Finset.mem_erase.mp ht2_er).2
    have ht2_nes2 : t2 ≠ s2 := (G.ne_of_adj hs2t2).symm
    have ht2_nes1 : t2 ≠ s1 := fun h => hB_adj s2 hs2B s1 hs1B (h ▸ hs2t2)
    have hs1_net1 : s1 ≠ t1 := G.ne_of_adj hs1t1
    have hs2_net1 : s2 ≠ t1 := G.ne_of_adj hs2t1
    let v : Fin 4 → Fin n := fun i =>
      if i.val = 0 then s1 else if i.val = 1 then t1 else if i.val = 2 then s2 else t2
    refine ⟨v, ?_, ?_⟩
    · intro a c hac
      fin_cases a <;> fin_cases c <;> simp [v] at hac ⊢
      all_goals first
        | exact absurd hac hs1_net1 | exact absurd hac.symm hs1_net1
        | exact absurd hac hs12.symm | exact absurd hac.symm hs12.symm
        | exact absurd hac ht2_nes1.symm | exact absurd hac.symm ht2_nes1.symm
        | exact absurd hac hs2_net1.symm | exact absurd hac.symm hs2_net1.symm
        | exact absurd hac ht2_ne1.symm | exact absurd hac.symm ht2_ne1.symm
        | exact absurd hac ht2_nes2.symm | exact absurd hac.symm ht2_nes2.symm
    · intro i; fin_cases i
      · exact hs1t1
      · exact hs2t1.symm
      · exact hs2t2

/-- Inner strong induction on `n` for fixed `k` (`4 ≤ k ≤ 7`), assuming `HasPathOfLen · (k - 1)`
for all LKS graphs at threshold `k - 1`. -/
theorem blw_thm4_ind_step {k : ℕ} (hk4 : 4 ≤ k) (hk7 : k ≤ 7)
    (hPrevAll : ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => k - 1 ≤ H.degree v).card →
      HasPathOfLen H (k - 1)) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      HasPathOfLen G k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn G _ hS
    -- Step 1: Prune low-low edges (preserves high degrees, LKS half-degree count, and G1 ≤ G)
    let G1 : SimpleGraph (Fin n) := pruneLowLow G k
    have hS1 : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G1.degree v).card :=
      pruneLowLow_lks_preserved G hS
    have hSind1 : ∀ u v : Fin n, G1.Adj u v → k ≤ G1.degree u ∨ k ≤ G1.degree v := by
      intro u v huv
      rcases pruneLowLow_adj_high G k huv with hu | hv
      · exact Or.inl ((pruneLowLow_highDeg_iff G k u).mpr hu)
      · exact Or.inr ((pruneLowLow_highDeg_iff G k v).mpr hv)
    suffices hpath1 : HasPathOfLen G1 k from hasPathOfLen_mono (pruneLowLow_le G k) hpath1
    -- Step 2: Split on whether G1 is connected; if disconnected, lks_reduce_connected gives m < n
    by_cases hconn1 : G1.Connected
    · -- Step 3: Prove Lemma 5 (BLWLemma5Prop G1) from blw_lemma5_delete_S + inner IH ih_n
      by_contra hno1
      have hL5 : BLWLemma5Prop (k := k) G1 := by
        intro X hX_ne hX_low
        by_contra hbig
        push Not at hbig
        obtain ⟨m, hm1, hmlt, G', _, hS', ⟨hcopy'⟩⟩ :=
          blw_lemma5_delete_S G1 hS1 X hX_ne hX_low hbig
        have hpath' : HasPathOfLen G' k := ih_n m hmlt hm1 G' hS'
        exact hno1 (hasPathOfLen_of_copy hcopy' hpath')
      -- Step 4: Get (k - 1)-edge path in G1 from hPrevAll via monotonicity B_k(G1) ⊆ B_{k-1}(G1)
      have hS1_prev : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k - 1 ≤ G1.degree v).card := by
        have hsub : (Finset.univ.filter fun v : Fin n => k ≤ G1.degree v) ⊆
            (Finset.univ.filter fun v : Fin n => k - 1 ≤ G1.degree v) := by
          intro v hv
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
          have := (Finset.mem_filter.mp hv).2; omega
        have hle := Finset.card_le_card hsub
        omega
      have hPrev1 : HasPathOfLen G1 (k - 1) := hPrevAll n hn G1 hS1_prev
      -- Step 5: Close via blw_thm4_step_k_le_7 with Lemmas 5, 6, 7, 8
      have hpath1 : HasPathOfLen G1 k :=
        blw_thm4_step_k_le_7 hk4 hk7 G1 hSind1 hPrev1 hL5
          (fun hno => fun v hv_inj hv_adj =>
            ⟨blw_lemma6_no_km1_path_endpoint_B G1 (by omega) hno v hv_inj hv_adj,
             blw_lemma6_no_km1_path_end_B G1 (by omega) hno v hv_inj hv_adj⟩)
          (fun hno => fun v hv_inj hv_adj h0 =>
            blw_lemma6_no_km2_path_both_B G1 (by omega) hno v hv_inj hv_adj h0)
          (fun hno => blw_lemma7_no_km1_cycle hn hk4 G1 hconn1 hS1 hno)
          (fun hk5 hno => blw_lemma8_no_km2_cycle hn hk5 G1 hconn1 hS1 hno hL5)
      exact hno1 hpath1
    · -- G1 is disconnected: lks_reduce_connected produces a strictly smaller heavy component
      obtain ⟨m, hm1, G2, _, hconn2, hS2, ⟨hcopy2⟩⟩ := lks_reduce_connected hn G1 hS1
      have hmlt : m < n := card_lt_of_copy_of_not_connected hconn2 hconn1 hcopy2
      have hpath2 : HasPathOfLen G2 k := ih_n m hmlt hm1 G2 hS2
      exact hasPathOfLen_of_copy hcopy2 hpath2

/-- First milestone: `k = 4` path theorem from `k = 3` base (`blw_thm4_k3`). -/
theorem blw_thm4_k4 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 4 ≤ G.degree v).card) :
    HasPathOfLen G 4 :=
  blw_thm4_ind_step (k := 4) (by decide) (by decide) (fun _ hm H _ hH => blw_thm4_k3 hm H hH) n hn G hS

/-- **Complete Bazgan–Li–Woźniak Theorem 4 for all `k ≤ 7` and all `n ≥ 1`** (no connectedness required). -/
theorem blw_thm4_k_le_7 {k n : ℕ} (hk : k ≤ 7) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    HasPathOfLen G k := by
  have h5 : ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => 5 ≤ H.degree v).card → HasPathOfLen H 5 :=
    blw_thm4_ind_step (k := 5) (by decide) (by decide) (fun _ hm H _ hH => blw_thm4_k4 hm H hH)
  have h6 : ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => 6 ≤ H.degree v).card → HasPathOfLen H 6 :=
    blw_thm4_ind_step (k := 6) (by decide) (by decide) h5
  have h7 : ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => 7 ≤ H.degree v).card → HasPathOfLen H 7 :=
    blw_thm4_ind_step (k := 7) (by decide) (by decide) h6
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blw_thm4_k0 hn G
  · exact blw_thm4_k1 hn G hS
  · exact blw_thm4_k2 hn G hS
  · exact blw_thm4_k3 hn G hS
  · exact blw_thm4_k4 hn G hS
  · exact h5 n hn G hS
  · exact h6 n hn G hS
  · exact h7 n hn G hS

/-- Connected form of Bazgan–Li–Woźniak Theorem 4 for `k ≤ 7`. -/
theorem blw_thm4_connected_k_le_7 {k n : ℕ} (hk : k ≤ 7) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (_hconn : G.Connected)
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    HasPathOfLen G k :=
  blw_thm4_k_le_7 hk hn G hS

/-- **Complete Unconditional Bazgan–Li–Woźniak Corollary 9 for ALL `k ≤ 7` and `p + q + r = k`:**
every LKS graph on `n ≥ 1` vertices contains a collision-free copy of `T(p, q, r)`. -/
theorem blw_cor9_k_le_7 {k p q r n : ℕ} (hk : k ≤ 7) (hsum : p + q + r = k) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    Nonempty ((treeT p q r).Copy G) := by
  have hS_pruned := pruneLowLow_lks_preserved G hS
  have hpath_pruned : HasPathOfLen (pruneLowLow G k) k :=
    blw_thm4_k_le_7 hk hn (pruneLowLow G k) hS_pruned
  exact cor9_of_pruned_path G hsum hpath_pruned


end BLWThm4Cor9

namespace LKSRadiusTwo

open SimpleGraph Finset

/-! ## Section 1: Radius-≤2 predicate and structural decomposition of a radius-≤2 tree -/

/-- `T` has radius `≤ 2` centered at `r`: every vertex is `r`, adjacent to `r`, or at distance `2` from `r`. -/
def HasRadiusLeTwo {V : Type*} (T : SimpleGraph V) (r : V) : Prop :=
  ∀ x : V, x = r ∨ T.Adj r x ∨ ∃ b : V, T.Adj r b ∧ T.Adj b x

/-- In an acyclic graph, no two neighbors of `r` can be adjacent (otherwise a triangle exists). -/
lemma no_adj_neighbors_of_isAcyclic {V : Type*} {T : SimpleGraph V} (hA : T.IsAcyclic)
    {r a b : V} (hra : T.Adj r a) (hrb : T.Adj r b) : ¬ T.Adj a b := by
  intro hab
  have hne_ra : r ≠ a := T.ne_of_adj hra
  have hne_rb : r ≠ b := T.ne_of_adj hrb
  have hne_ab : a ≠ b := T.ne_of_adj hab
  let q : T.Walk a r := Walk.cons hab (Walk.cons hrb.symm Walk.nil)
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    simp [q, hne_ab, hne_ra.symm, hne_rb.symm]
  have hnotmem : s(r, a) ∉ q.edges := by
    intro h
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff] at h
    rcases h with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact hne_ra h1
    · exact hne_rb h1
    · exact hne_rb h1
    · exact hne_ab h2
  exact hA _ ((Walk.cons_isCycle_iff q hra).mpr ⟨hq_path, hnotmem⟩)

/-- In an acyclic graph, a vertex `y ≠ r` has at most one common neighbor with `r`
(otherwise a 4-cycle `r — b₁ — y — b₂ — r` exists). -/
lemma unique_parent_of_isAcyclic {V : Type*} {T : SimpleGraph V} (hA : T.IsAcyclic)
    {r y b₁ b₂ : V} (hyr : y ≠ r)
    (h1 : T.Adj r b₁) (h1y : T.Adj b₁ y)
    (h2 : T.Adj r b₂) (h2y : T.Adj b₂ y) : b₁ = b₂ := by
  by_contra hne
  have hrb1 : r ≠ b₁ := T.ne_of_adj h1
  have hrb2 : r ≠ b₂ := T.ne_of_adj h2
  have hb1y : b₁ ≠ y := T.ne_of_adj h1y
  have hb2y : b₂ ≠ y := T.ne_of_adj h2y
  let q : T.Walk b₁ r := Walk.cons h1y (Walk.cons h2y.symm (Walk.cons h2.symm Walk.nil))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    simp [q, hb1y, hne, hrb1.symm, hb2y.symm, hyr, hrb2.symm]
  have hnotmem : s(r, b₁) ∉ q.edges := by
    intro h
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff] at h
    rcases h with (⟨h', _⟩ | ⟨h', _⟩) | (⟨h', _⟩ | ⟨h', _⟩) | (⟨h', _⟩ | ⟨_, h'⟩)
    · exact hrb1 h'
    · exact hyr h'.symm
    · exact hyr h'.symm
    · exact hrb2 h'
    · exact hrb2 h'
    · exact hne h'
  exact hA _ ((Walk.cons_isCycle_iff q h1).mpr ⟨hq_path, hnotmem⟩)

/-- In an acyclic graph, two vertices `y₁, y₂` at distance 2 from `r` (not equal or adjacent to `r`)
cannot be adjacent (otherwise a triangle or 5-cycle exists). -/
lemma no_adj_dist2_of_isAcyclic {V : Type*} {T : SimpleGraph V} (hA : T.IsAcyclic)
    {r y₁ y₂ b₁ b₂ : V}
    (hy₁r : y₁ ≠ r) (hy₂r : y₂ ≠ r) (hny₁ : ¬ T.Adj r y₁) (hny₂ : ¬ T.Adj r y₂)
    (hb₁ : T.Adj r b₁) (hb₁y : T.Adj b₁ y₁)
    (hb₂ : T.Adj r b₂) (hb₂y : T.Adj b₂ y₂) : ¬ T.Adj y₁ y₂ := by
  intro hy12
  by_cases hbeq : b₁ = b₂
  · subst hbeq
    exact no_adj_neighbors_of_isAcyclic hA hb₁y hb₂y hy12
  · have hrb1 : r ≠ b₁ := T.ne_of_adj hb₁
    have hrb2 : r ≠ b₂ := T.ne_of_adj hb₂
    have hb1y1 : b₁ ≠ y₁ := T.ne_of_adj hb₁y
    have hb2y2 : b₂ ≠ y₂ := T.ne_of_adj hb₂y
    have hy1y2 : y₁ ≠ y₂ := T.ne_of_adj hy12
    have hb1y2 : b₁ ≠ y₂ := fun h => hny₂ (h ▸ hb₁)
    have hb2y1 : b₂ ≠ y₁ := fun h => hny₁ (h ▸ hb₂)
    let q : T.Walk b₁ r :=
      Walk.cons hb₁y (Walk.cons hy12 (Walk.cons hb₂y.symm (Walk.cons hb₂.symm Walk.nil)))
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def]
      simp [q, hb1y1, hb1y2, hbeq, hrb1.symm, hy1y2, hb2y1.symm, hy₁r, hb2y2.symm, hy₂r, hrb2.symm]
    have hnotmem : s(r, b₁) ∉ q.edges := by
      intro h
      simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff] at h
      rcases h with (⟨h', _⟩ | ⟨h', _⟩) | (⟨h', _⟩ | ⟨h', _⟩) | (⟨h', _⟩ | ⟨h', _⟩) | (⟨h', _⟩ | ⟨_, h'⟩)
      · exact hrb1 h'
      · exact hy₁r h'.symm
      · exact hy₁r h'.symm
      · exact hy₂r h'.symm
      · exact hy₂r h'.symm
      · exact hrb2 h'
      · exact hrb2 h'
      · exact hbeq h'
    exact hA _ ((Walk.cons_isCycle_iff q hb₁).mpr ⟨hq_path, hnotmem⟩)

/-! ## Section 2: Reusable greedy leaf-attachment lemma (collision-free even with full overlap) -/

/-- Given a finite list `xs` of distinct vertices outside `dom`, each having a designated parent
`par x ∈ dom` whose image `f0 (par x)` has `G.degree ≥ k`, and assuming `dom.card + xs.length ≤ k + 1`,
we can extend `f0` injectively to `xs` so every `x ∈ xs` maps to a `G`-neighbor of `f0 (par x)`
avoiding all previously placed vertices (zero collisions even under total neighborhood overlap). -/
private lemma greedy_attach_list {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {k : ℕ}
    (dom : Finset V) (f0 : V → W) (hf0_inj : Set.InjOn f0 (dom : Set V))
    (par : V → V)
    (xs : List V) (hnd : xs.Nodup)
    (hdisj : ∀ x ∈ xs, x ∉ dom)
    (hpar_dom : ∀ x ∈ xs, par x ∈ dom)
    (hpar_deg : ∀ x ∈ xs, k ≤ G.degree (f0 (par x)))
    (hcard : dom.card + xs.length ≤ k + 1) :
    ∃ f : V → W,
      (∀ v ∈ dom, f v = f0 v) ∧
      Set.InjOn f ((dom ∪ xs.toFinset : Finset V) : Set V) ∧
      (∀ x ∈ xs, G.Adj (f (par x)) (f x)) := by
  induction xs generalizing dom f0 with
  | nil =>
    refine ⟨f0, fun _ _ => rfl, ?_, fun _ h => absurd h List.not_mem_nil⟩
    simpa using hf0_inj
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_not_rest, hrest_nd⟩
    have hx_not_dom : x ∉ dom := hdisj x (List.mem_cons_self ..)
    have hpx_dom : par x ∈ dom := hpar_dom x (List.mem_cons_self ..)
    have hpx_deg : k ≤ G.degree (f0 (par x)) := hpar_deg x (List.mem_cons_self ..)
    have hdom_pos : 1 ≤ dom.card := Finset.card_pos.mpr ⟨par x, hpx_dom⟩
    have hdom_le_k : dom.card ≤ k := by simp only [List.length_cons] at hcard; omega
    -- Choose w ∈ G.neighborFinset (f0 (par x)) \ (dom.image f0)
    let img : Finset W := dom.image f0
    have himg_card : img.card ≤ k := (Finset.card_image_le).trans hdom_le_k
    have hpx_in_img : f0 (par x) ∈ img := Finset.mem_image.mpr ⟨par x, hpx_dom, rfl⟩
    have hpx_not_nb : f0 (par x) ∉ G.neighborFinset (f0 (par x)) := by
      rw [mem_neighborFinset]; exact G.loopless.irrefl _
    have hinter_le : (G.neighborFinset (f0 (par x)) ∩ img).card ≤ k - 1 := by
      have hsub : G.neighborFinset (f0 (par x)) ∩ img ⊆ img.erase (f0 (par x)) := fun z hz =>
        Finset.mem_erase.mpr ⟨fun h => hpx_not_nb (h ▸ (Finset.mem_inter.mp hz).1),
          (Finset.mem_inter.mp hz).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hpx_in_img] at hle
      omega
    have hpos : 0 < (G.neighborFinset (f0 (par x)) \ img).card := by
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset (f0 (par x))) img
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_sdiff.mp hw with ⟨hw_nb, hw_not_img⟩
    have hpx_adj_w : G.Adj (f0 (par x)) w := (G.mem_neighborFinset _ _).mp hw_nb
    let dom' : Finset V := insert x dom
    let f1 : V → W := Function.update f0 x w
    have hf1_dom : ∀ v ∈ dom, f1 v = f0 v := fun v hv =>
      Function.update_of_ne (fun (h : v = x) => hx_not_dom (h ▸ hv)) w f0
    have hf1_x : f1 x = w := Function.update_self x w f0
    have hf1_inj : Set.InjOn f1 (dom' : Set V) := by
      intro a ha b hb hab
      simp only [dom', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha_dom
      · rcases hb with rfl | hb_dom
        · rfl
        · exfalso
          rw [hf1_x, hf1_dom b hb_dom] at hab
          exact hw_not_img (hab ▸ Finset.mem_image.mpr ⟨b, hb_dom, rfl⟩)
      · rcases hb with rfl | hb_dom
        · exfalso
          rw [hf1_dom a ha_dom, hf1_x] at hab
          exact hw_not_img (hab.symm ▸ Finset.mem_image.mpr ⟨a, ha_dom, rfl⟩)
        · rw [hf1_dom a ha_dom, hf1_dom b hb_dom] at hab
          exact hf0_inj ha_dom hb_dom hab
    have hdom'_card : dom'.card + rest.length ≤ k + 1 := by
      rw [Finset.card_insert_of_notMem hx_not_dom]
      simp only [List.length_cons] at hcard; omega
    obtain ⟨f, hf_dom', hf_inj, hf_rest⟩ := ih dom' f1 hf1_inj hrest_nd
      (fun y hy hy' => by
        rcases Finset.mem_insert.mp hy' with rfl | hy_dom
        · exact hx_not_rest hy
        · exact hdisj y (List.mem_cons_of_mem x hy) hy_dom)
      (fun y hy => Finset.mem_insert_of_mem (hpar_dom y (List.mem_cons_of_mem x hy)))
      (fun y hy => by
        rw [hf1_dom _ (hpar_dom y (List.mem_cons_of_mem x hy))]
        exact hpar_deg y (List.mem_cons_of_mem x hy))
      hdom'_card
    refine ⟨f, fun v hv => (hf_dom' v (Finset.mem_insert_of_mem hv)).trans (hf1_dom v hv), ?_, ?_⟩
    · have hunion : dom ∪ (x :: rest).toFinset = dom' ∪ rest.toFinset := by
        ext v
        simp only [dom', Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
        tauto
      rwa [hunion]
    · intro y hy
      rcases List.mem_cons.mp hy with hyx | hy_rest
      · rw [hyx, hf_dom' x (Finset.mem_insert_self x dom), hf1_x,
          hf_dom' (par x) (Finset.mem_insert_of_mem hpx_dom), hf1_dom (par x) hpx_dom]
        exact hpx_adj_w
      · exact hf_rest y hy_rest

/-- Helper: given finite sets `A`, `B` with `A.card ≤ B.card` and a default value `d : β`,
produce an opaque function `g : α → β` that is injective on `A` and maps `A` into `B`.
Using an existential prevents `isDefEq` from unfolding `Fintype.equivFinOfCardEq`. -/
private lemma finset_inj_into {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (hcard : A.card ≤ B.card) (d : β) :
    ∃ g : α → β, Set.InjOn g (A : Set α) ∧ ∀ a ∈ A, g a ∈ B := by
  let eA : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eB : Fin B.card ≃ ↥B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  refine ⟨fun a => if ha : a ∈ A then (eB (Fin.castLE hcard (eA ⟨a, ha⟩))).1 else d, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [dif_pos hx, dif_pos hy] at hxy
    have h1 := eB.injective (Subtype.ext hxy)
    have h2 : eA ⟨x, hx⟩ = eA ⟨y, hy⟩ := Fin.ext (by simpa using congrArg Fin.val h1)
    exact congrArg Subtype.val (eA.injective h2)
  · intro a ha
    simp only [dif_pos ha]
    exact (eB (Fin.castLE hcard (eA ⟨a, ha⟩))).2

/-! ## Section 3: Universal Radius-≤2 Tree Embedding Theorem (all `k ≥ 1`, all `n ≥ 1`) -/

/-- **Main Theorem (`embed_radius_le_two`):** Every tree `T` on `k + 1` vertices (`1 ≤ k`)
of radius `≤ 2` embeds into EVERY graph `G : SimpleGraph (Fin n)` (`1 ≤ n`) satisfying
`n ≤ 2 * |{v | k ≤ G.degree v}|` (no connectedness or `2k < n` assumption needed).
Covers ALL 28 diameter-≤4 tree shapes at `k = 4..7` (including all 13 shapes uncovered by
Bazgan–Li–Woźniak Corollary 9). -/
theorem embed_radius_le_two {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) [DecidableRel T.Adj] (hT : T.IsTree)
    (r : Fin (k + 1)) (hr : HasRadiusLeTwo T r) :
    Nonempty (T.Copy G) := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hS_L : n ≤ 2 * L.card := hS
  have hL_pos : 1 ≤ L.card := by omega
  -- Partition Fin (k + 1) into {r}, N1 = T.neighborFinset r, and D2 = (univ.erase r) \ N1
  let N1 : Finset (Fin (k + 1)) := T.neighborFinset r
  let D2 : Finset (Fin (k + 1)) := (Finset.univ.erase r) \ N1
  let BT : Finset (Fin (k + 1)) := N1.filter fun b => ∃ y ∈ D2, T.Adj b y
  let FT : Finset (Fin (k + 1)) := N1 \ BT
  have hr_not_N1 : r ∉ N1 := by rw [mem_neighborFinset]; exact T.loopless.irrefl r
  have hN1_sub_er : N1 ⊆ Finset.univ.erase r := fun x hx =>
    Finset.mem_erase.mpr ⟨(T.ne_of_adj ((T.mem_neighborFinset r x).mp hx)).symm, Finset.mem_univ x⟩
  have hBT_sub_N1 : BT ⊆ N1 := Finset.filter_subset _ _
  have hpart_N1 : BT.card + FT.card = N1.card := by
    have hdisj : Disjoint BT FT := Finset.disjoint_sdiff
    have hunion : BT ∪ FT = N1 := Finset.union_sdiff_of_subset hBT_sub_N1
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hpart_all : 1 + N1.card + D2.card = k + 1 := by
    have hD2 : D2.card = (Finset.univ.erase r).card - N1.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hN1_sub_er]
    have hN1_le : N1.card ≤ (Finset.univ.erase r).card := Finset.card_le_card hN1_sub_er
    have her : (Finset.univ.erase r).card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; omega
    omega
  -- Every y ∈ D2 has a unique parent par y ∈ BT
  have hpar_ex : ∀ y ∈ D2, ∃ b ∈ BT, T.Adj b y := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy_er, hy_notN1⟩
    have hyr : y ≠ r := (Finset.mem_erase.mp hy_er).1
    have hny : ¬ T.Adj r y := fun h => hy_notN1 ((T.mem_neighborFinset r y).mpr h)
    rcases hr y with rfl | hry | ⟨b, hrb, hby⟩
    · exact absurd rfl hyr
    · exact absurd hry hny
    · exact ⟨b, Finset.mem_filter.mpr ⟨(T.mem_neighborFinset r b).mpr hrb, y, hy, hby⟩, hby⟩
  let par : Fin (k + 1) → Fin (k + 1) := fun y =>
    if hy : y ∈ D2 then (hpar_ex y hy).choose else r
  have hpar_mem : ∀ y ∈ D2, par y ∈ BT := fun y hy => by
    simp only [par, dif_pos hy]; exact (hpar_ex y hy).choose_spec.1
  have hpar_adj : ∀ y ∈ D2, T.Adj (par y) y := fun y hy => by
    simp only [par, dif_pos hy]; exact (hpar_ex y hy).choose_spec.2
  have hpar_uniq : ∀ y ∈ D2, ∀ b ∈ N1, T.Adj b y → b = par y := by
    intro y hy b hb hby
    have hyr : y ≠ r := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
    have hrb : T.Adj r b := (T.mem_neighborFinset r b).mp hb
    have hrp : T.Adj r (par y) := (T.mem_neighborFinset r (par y)).mp (hBT_sub_N1 (hpar_mem y hy))
    exact unique_parent_of_isAcyclic hT.isAcyclic hyr hrb hby hrp (hpar_adj y hy)
  -- |BT| ≤ |D2|, hence 2 * |BT| + |FT| ≤ k
  have hBT_le_D2 : BT.card ≤ D2.card := by
    have hsub : BT ⊆ D2.image par := by
      intro b hb
      obtain ⟨y, hyD2, hby⟩ := (Finset.mem_filter.mp hb).2
      have hbeq : b = par y := hpar_uniq y hyD2 b (hBT_sub_N1 hb) hby
      exact Finset.mem_image.mpr ⟨y, hyD2, hbeq.symm⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hdeg_bound : 2 * BT.card + FT.card ≤ k := by omega
  -- Step 1: Embed dom := insert r N1 into G so every b ∈ BT lands in L (degree ≥ k)
  let dom : Finset (Fin (k + 1)) := insert r N1
  have hdom_embed : ∃ f0 : Fin (k + 1) → Fin n,
      Set.InjOn f0 (dom : Set (Fin (k + 1))) ∧
      (∀ x ∈ N1, G.Adj (f0 r) (f0 x)) ∧
      (∀ b ∈ BT, k ≤ G.degree (f0 b)) := by
    by_cases hCase1 : ∃ u ∈ L, BT.card ≤ (G.neighborFinset u ∩ L).card
    · -- Case 1: u ∈ L has ≥ |BT| neighbors in L; map r ↦ u, BT into N(u) ∩ L, FT into N(u) \ f(BT)
      rcases hCase1 with ⟨u, huL, hu_degL⟩
      have hu_deg : k ≤ G.degree u := (Finset.mem_filter.mp huL).2
      obtain ⟨gBT, hgBT_inj, hgBT_mem⟩ := finset_inj_into BT (G.neighborFinset u ∩ L) hu_degL u
      let imgBT : Finset (Fin n) := BT.image gBT
      have himgBT_card : imgBT.card = BT.card := Finset.card_image_of_injOn hgBT_inj
      have himgBT_sub : imgBT ⊆ G.neighborFinset u := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_inter.mp (hgBT_mem x hx)).1
      let remF : Finset (Fin n) := G.neighborFinset u \ imgBT
      have hremF_card : FT.card ≤ remF.card := by
        have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset u) imgBT
        rw [Finset.inter_eq_right.mpr himgBT_sub, SimpleGraph.card_neighborFinset_eq_degree, himgBT_card] at hpart
        change remF.card + BT.card = G.degree u at hpart
        omega
      obtain ⟨gFT, hgFT_inj, hgFT_mem⟩ := finset_inj_into FT remF hremF_card u
      let f0 : Fin (k + 1) → Fin n := fun x =>
        if x = r then u
        else if x ∈ BT then gBT x
        else if x ∈ FT then gFT x
        else u
      have hf0_r : f0 r = u := by simp [f0]
      have hf0_BT : ∀ b ∈ BT, f0 b = gBT b := fun b hb => by
        have hbr : b ≠ r := fun h => hr_not_N1 (h ▸ hBT_sub_N1 hb)
        simp [f0, hbr, hb]
      have hf0_FT : ∀ x ∈ FT, f0 x = gFT x := fun x hx => by
        have hxr : x ≠ r := fun h => hr_not_N1 (h ▸ (Finset.mem_sdiff.mp hx).1)
        have hxb : x ∉ BT := (Finset.mem_sdiff.mp hx).2
        simp [f0, hxr, hxb, hx]
      have hf0_in_Nu : ∀ x ∈ N1, f0 x ∈ G.neighborFinset u := by
        intro x hx
        by_cases hxb : x ∈ BT
        · rw [hf0_BT x hxb]; exact himgBT_sub (Finset.mem_image.mpr ⟨x, hxb, rfl⟩)
        · have hxf : x ∈ FT := Finset.mem_sdiff.mpr ⟨hx, hxb⟩
          rw [hf0_FT x hxf]; exact (Finset.mem_sdiff.mp (hgFT_mem x hxf)).1
      refine ⟨f0, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [dom, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haN1
        · rcases hb with rfl | hbN1
          · rfl
          · exfalso
            have hnb := hf0_in_Nu b hbN1
            rw [← hab, hf0_r, mem_neighborFinset] at hnb
            exact G.loopless.irrefl u hnb
        · rcases hb with rfl | hbN1
          · exfalso
            have hnb := hf0_in_Nu a haN1
            rw [hab, hf0_r, mem_neighborFinset] at hnb
            exact G.loopless.irrefl u hnb
          · by_cases hab' : a ∈ BT
            · by_cases hbb' : b ∈ BT
              · rw [hf0_BT a hab', hf0_BT b hbb'] at hab
                exact hgBT_inj hab' hbb' hab
              · exfalso
                have hbf : b ∈ FT := Finset.mem_sdiff.mpr ⟨hbN1, hbb'⟩
                rw [hf0_BT a hab', hf0_FT b hbf] at hab
                exact (Finset.mem_sdiff.mp (hgFT_mem b hbf)).2 (hab ▸ Finset.mem_image.mpr ⟨a, hab', rfl⟩)
            · have haf : a ∈ FT := Finset.mem_sdiff.mpr ⟨haN1, hab'⟩
              by_cases hbb' : b ∈ BT
              · exfalso
                rw [hf0_FT a haf, hf0_BT b hbb'] at hab
                exact (Finset.mem_sdiff.mp (hgFT_mem a haf)).2 (hab.symm ▸ Finset.mem_image.mpr ⟨b, hbb', rfl⟩)
              · have hbf : b ∈ FT := Finset.mem_sdiff.mpr ⟨hbN1, hbb'⟩
                rw [hf0_FT a haf, hf0_FT b hbf] at hab
                exact hgFT_inj haf hbf hab
      · intro x hx
        rw [hf0_r]
        exact (G.mem_neighborFinset u (f0 x)).mp (hf0_in_Nu x hx)
      · intro b hb
        rw [hf0_BT b hb]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hgBT_mem b hb)).2).2
    · -- Case 2: ∀ u ∈ L, deg_L(u) < |BT| (so |BT| ≥ 1). Double-count e(L, R) to find w ∈ R with deg_L(w) ≥ |N1|.
      push Not at hCase1
      have hBT_pos : 1 ≤ BT.card := by
        obtain ⟨u, huL⟩ := Finset.card_pos.mp hL_pos
        have := hCase1 u huL; omega
      let R : Finset (Fin n) := Finset.univ \ L
      have hR_le_L : R.card ≤ L.card := by
        have hR : R.card = n - L.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hex_w : ∃ w ∈ R, k - BT.card + 1 ≤ (G.neighborFinset w ∩ L).card := by
        by_contra hnone
        push Not at hnone
        let E_LR := (L ×ˢ R).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
        have hlo : (k - BT.card + 1) * L.card ≤ E_LR.card := by
          have hbi : ∑ u ∈ L, (R.filter fun w => G.Adj u w).card = E_LR.card := by
            rw [Finset.card_filter, Finset.sum_product]
            exact Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
          have hdeg : ∀ u ∈ L, k - BT.card + 1 ≤ (R.filter fun w => G.Adj u w).card := by
            intro u huL
            have hu_deg : k ≤ G.degree u := (Finset.mem_filter.mp huL).2
            have hu_lt : (G.neighborFinset u ∩ L).card < BT.card := hCase1 u huL
            have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset u) L
            rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
            have hsub : G.neighborFinset u \ L ⊆ R.filter fun w => G.Adj u w := by
              intro w hw
              rcases Finset.mem_sdiff.mp hw with ⟨hnb, hwL⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwL⟩,
                (G.mem_neighborFinset u w).mp hnb⟩
            have hle := Finset.card_le_card hsub
            omega
          calc (k - BT.card + 1) * L.card = ∑ _u ∈ L, (k - BT.card + 1) := by simp [mul_comm]
            _ ≤ ∑ u ∈ L, (R.filter fun w => G.Adj u w).card := Finset.sum_le_sum hdeg
            _ = E_LR.card := hbi
        have hhi : E_LR.card ≤ (k - BT.card) * R.card := by
          have hbi : ∑ w ∈ R, (L.filter fun u => G.Adj u w).card = E_LR.card := by
            rw [Finset.card_filter, Finset.sum_product_right]
            exact Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
          have hdeg : ∀ w ∈ R, (L.filter fun u => G.Adj u w).card ≤ k - BT.card := by
            intro w hwR
            have hlt := hnone w hwR
            have hsub : L.filter (fun u => G.Adj u w) ⊆ G.neighborFinset w ∩ L := by
              intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huL, huw⟩
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, huL⟩
            have hle := Finset.card_le_card hsub
            omega
          calc E_LR.card = ∑ w ∈ R, (L.filter fun u => G.Adj u w).card := hbi.symm
            _ ≤ ∑ _w ∈ R, (k - BT.card) := Finset.sum_le_sum hdeg
            _ = (k - BT.card) * R.card := by simp [mul_comm]
        have hmul_le : (k - BT.card) * R.card ≤ (k - BT.card) * L.card :=
          Nat.mul_le_mul_left _ hR_le_L
        have hstrict : (k - BT.card) * L.card < (k - BT.card + 1) * L.card := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      rcases hex_w with ⟨w, _, hw_degL⟩
      have hN1_le : N1.card ≤ (G.neighborFinset w ∩ L).card := by omega
      obtain ⟨gN1, hgN1_inj, hgN1_mem⟩ := finset_inj_into N1 (G.neighborFinset w ∩ L) hN1_le w
      let f0 : Fin (k + 1) → Fin n := fun x => if x ∈ N1 then gN1 x else w
      have hf0_r : f0 r = w := by simp [f0, hr_not_N1]
      refine ⟨f0, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [dom, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haN1
        · rcases hb with rfl | hbN1
          · rfl
          · exfalso
            simp only [f0, if_neg hr_not_N1, if_pos hbN1] at hab
            have hnb := (Finset.mem_inter.mp (hgN1_mem b hbN1)).1
            rw [← hab, mem_neighborFinset] at hnb
            exact G.loopless.irrefl w hnb
        · rcases hb with rfl | hbN1
          · exfalso
            simp only [f0, if_pos haN1, if_neg hr_not_N1] at hab
            have hnb := (Finset.mem_inter.mp (hgN1_mem a haN1)).1
            rw [hab, mem_neighborFinset] at hnb
            exact G.loopless.irrefl w hnb
          · simp only [f0, if_pos haN1, if_pos hbN1] at hab
            exact hgN1_inj haN1 hbN1 hab
      · intro x hx
        rw [hf0_r]
        simp only [f0, if_pos hx]
        exact (G.mem_neighborFinset w _).mp (Finset.mem_inter.mp (hgN1_mem x hx)).1
      · intro b hb
        have hbN1 : b ∈ N1 := hBT_sub_N1 hb
        have hfb : f0 b = gN1 b := if_pos hbN1
        rw [hfb]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hgN1_mem b hbN1)).2).2
  -- Step 2: Extend f0 greedily to all distance-2 vertices D2 via greedy_attach_list
  rcases hdom_embed with ⟨f0, hf0_inj, hf0_adj, hf0_BT_deg⟩
  let xs : List (Fin (k + 1)) := D2.toList
  have hxs_nd : xs.Nodup := Finset.nodup_toList D2
  have hxs_mem : ∀ y, y ∈ xs ↔ y ∈ D2 := fun y => Finset.mem_toList
  have hdom_card : dom.card + xs.length ≤ k + 1 := by
    rw [Finset.card_insert_of_notMem hr_not_N1, Finset.length_toList]; omega
  obtain ⟨f, hf_dom, hf_inj_union, hf_D2_adj⟩ :=
    greedy_attach_list G dom f0 hf0_inj par xs hxs_nd
      (fun y hy hy_dom => by
        rw [hxs_mem] at hy
        rcases Finset.mem_insert.mp hy_dom with rfl | hyN1
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1 rfl
        · exact (Finset.mem_sdiff.mp hy).2 hyN1)
      (fun y hy => Finset.mem_insert_of_mem (hBT_sub_N1 (hpar_mem y ((hxs_mem y).mp hy))))
      (fun y hy => hf0_BT_deg (par y) (hpar_mem y ((hxs_mem y).mp hy)))
      hdom_card
  have hunion_univ : dom ∪ xs.toFinset = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, dom, Finset.mem_insert,
      List.mem_toFinset, hxs_mem]
    by_cases hxr : x = r
    · exact Or.inl (Or.inl hxr)
    · by_cases hxN1 : x ∈ N1
      · exact Or.inl (Or.inr hxN1)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ x⟩, hxN1⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply hf_inj_union
    · rw [hunion_univ]; exact Finset.mem_coe.mpr (Finset.mem_univ a)
    · rw [hunion_univ]; exact Finset.mem_coe.mpr (Finset.mem_univ b)
    · exact hab
  have hf_adj : ∀ {a b : Fin (k + 1)}, T.Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    by_cases har : a = r
    · subst har
      have hbN1 : b ∈ N1 := (T.mem_neighborFinset a b).mpr hab
      rw [hf_dom a (Finset.mem_insert_self a N1), hf_dom b (Finset.mem_insert_of_mem hbN1)]
      exact hf0_adj b hbN1
    · by_cases hbr : b = r
      · subst hbr
        have haN1 : a ∈ N1 := (T.mem_neighborFinset b a).mpr hab.symm
        rw [hf_dom a (Finset.mem_insert_of_mem haN1), hf_dom b (Finset.mem_insert_self b N1)]
        exact (hf0_adj a haN1).symm
      · by_cases haN1 : a ∈ N1
        · by_cases hbN1 : b ∈ N1
          · exfalso
            exact no_adj_neighbors_of_isAcyclic hT.isAcyclic
              ((T.mem_neighborFinset r a).mp haN1) ((T.mem_neighborFinset r b).mp hbN1) hab
          · have hbD2 : b ∈ D2 := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbr, Finset.mem_univ b⟩, hbN1⟩
            have ha_eq : a = par b := hpar_uniq b hbD2 a haN1 hab
            rw [ha_eq]
            exact hf_D2_adj b ((hxs_mem b).mpr hbD2)
        · have haD2 : a ∈ D2 := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨har, Finset.mem_univ a⟩, haN1⟩
          by_cases hbN1 : b ∈ N1
          · have hb_eq : b = par a := hpar_uniq a haD2 b hbN1 hab.symm
            rw [hb_eq]
            exact (hf_D2_adj a ((hxs_mem a).mpr haD2)).symm
          · exfalso
            have hbD2 : b ∈ D2 := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbr, Finset.mem_univ b⟩, hbN1⟩
            exact no_adj_dist2_of_isAcyclic hT.isAcyclic har hbr
              (fun h => haN1 ((T.mem_neighborFinset r a).mpr h))
              (fun h => hbN1 ((T.mem_neighborFinset r b).mpr h))
              ((T.mem_neighborFinset r _).mp (hBT_sub_N1 (hpar_mem a haD2))) (hpar_adj a haD2)
              ((T.mem_neighborFinset r _).mp (hBT_sub_N1 (hpar_mem b hbD2))) (hpar_adj b hbD2) hab
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

/-! ## Section 4: Diameter-≤4 ⇒ Radius-≤2 Bridge for Arbitrary Trees -/

/-- Every tree `T` with `∀ u v, T.dist u v ≤ 4` admits a center `r` with `HasRadiusLeTwo T r`.
(Connects `embed_radius_le_two` directly to Mathlib's `SimpleGraph.dist` for arbitrary `T.IsTree`.) -/
theorem exists_center_of_dist_le_four {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree)
    (hdiam : ∀ u v : V, T.dist u v ≤ 4) :
    ∃ r : V, HasRadiusLeTwo T r := by
  classical
  -- Pick a pair (u0, v0) maximizing T.dist u v
  let pairs : Finset (V × V) := Finset.univ
  have hne : pairs.Nonempty := Finset.univ_nonempty
  obtain ⟨⟨u0, v0⟩, _, hmax⟩ := Finset.exists_max_image pairs (fun p => T.dist p.1 p.2) hne
  have hmax' : ∀ x y : V, T.dist x y ≤ T.dist u0 v0 := fun x y => hmax (x, y) (Finset.mem_univ _)
  let d : ℕ := T.dist u0 v0
  have hd_le4 : d ≤ 4 := hdiam u0 v0
  obtain ⟨P, hP_len⟩ := (hT.connected u0 v0).exists_walk_length_eq_dist
  have hP_path : P.IsPath := by
    have h1 := hT.isAcyclic
    exact P.isPath_of_length_eq_dist hP_len
  let r : V := P.getVert (d / 2)
  refine ⟨r, fun x => ?_⟩
  -- Prove T.dist r x ≤ 2 using the tree property (unique simple path splits off P at last common vertex)
  have hdist_rx_le2 : T.dist r x ≤ 2 := by
    -- Take the unique simple path q from r to x
    obtain ⟨q, hq_len⟩ := (hT.connected r x).exists_walk_length_eq_dist
    have hq_path : q.IsPath := q.isPath_of_length_eq_dist hq_len
    -- Find the largest index j ≤ q.length such that q.getVert j ∈ P.support
    let J : Finset ℕ := (Finset.range (q.length + 1)).filter fun j => q.getVert j ∈ P.support
    have h0J : 0 ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Walk.getVert_zero]
      exact Walk.getVert_mem_support P (d / 2)
    let jMax : ℕ := J.max' ⟨0, h0J⟩
    have hjMax_mem : jMax ∈ J := Finset.max'_mem J ⟨0, h0J⟩
    have hjMax_le : jMax ≤ q.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjMax_mem).1)
    have hvm_in_P : q.getVert jMax ∈ P.support := (Finset.mem_filter.mp hjMax_mem).2
    -- Write vm := q.getVert jMax = P.getVert m for some m ≤ P.length = d
    obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hvm_in_P
    have hm_le : m ≤ d := by
      have hlen := Walk.length_support P; omega
    have hvm_eq : P.getVert m = q.getVert jMax := by
      rw [Walk.getVert_eq_support_getElem P (by omega), hm_eq]
    -- Split q at jMax: dist r x = dist r vm + dist vm x = |m - d/2| + (q.length - jMax)
    -- Wait: since P is a path in a tree, T.dist (P.getVert a) (P.getVert b) = |a - b|
    have hP_subdist : ∀ a b : ℕ, a ≤ d → b ≤ d → T.dist (P.getVert a) (P.getVert b) ≤ (a - b) + (b - a) := by
      intro a b ha hb
      by_cases hab : a ≤ b
      · have hwalk : ∃ w : T.Walk (P.getVert a) (P.getVert b), w.length = b - a := by
          refine ⟨((P.drop a).take (b - a)).copy rfl ?_, ?_⟩
          · rw [Walk.drop_getVert]
            congr 1; omega
          · rw [Walk.length_copy, Walk.take_length, Walk.drop_length]; omega
        rcases hwalk with ⟨w, hw⟩
        have := SimpleGraph.dist_le w
        omega
      · have hwalk : ∃ w : T.Walk (P.getVert b) (P.getVert a), w.length = a - b := by
          refine ⟨((P.drop b).take (a - b)).copy rfl ?_, ?_⟩
          · rw [Walk.drop_getVert]
            congr 1; omega
          · rw [Walk.length_copy, Walk.take_length, Walk.drop_length]; omega
        rcases hwalk with ⟨w, hw⟩
        rw [SimpleGraph.dist_comm]
        have := SimpleGraph.dist_le w
        omega
    -- Tail of q from vm to x has length s = q.length - jMax and intersects P ONLY at vm!
    let qTail := q.drop jMax
    have hqTail_path : qTail.IsPath := hq_path.drop jMax
    have hqTail_len : qTail.length = q.length - jMax := Walk.drop_length q jMax
    have hqTail_disj : ∀ t : ℕ, 1 ≤ t → t ≤ qTail.length → qTail.getVert t ∉ P.support := by
      intro t ht1 htle hmem
      have hgt : jMax < jMax + t := by omega
      have hmemJ : jMax + t ∈ J := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rwa [← Walk.drop_getVert q jMax t]
      have := Finset.le_max' J (jMax + t) hmemJ
      omega
    -- Concatenate P.take m (u0 → vm) with qTail (vm → x): it's a simple path of length m + s!
    have hpath_left : m + qTail.length ≤ d := by
      let pL := (P.take m).copy rfl hvm_eq
      let wL := pL.append qTail
      have hwL_path : wL.IsPath := by
        rw [Walk.isPath_def]
        have hsup : wL.support = pL.support ++ qTail.support.tail := Walk.support_append pL qTail
        rw [hsup, List.nodup_append]
        refine ⟨((Walk.isPath_copy (P.take m) rfl hvm_eq).mpr (hP_path.take m)).support_nodup,
          hqTail_path.support_nodup.sublist (List.tail_sublist _), ?_⟩
        intro z hzL z' hzR hzz
        subst hzz
        have hzP : z ∈ P.support := by
          have h1 : z ∈ (P.take m).support := by simpa [pL] using hzL
          rw [Walk.support_take] at h1
          exact List.mem_of_mem_take h1
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hzR
        have hlen_t : qTail.support.tail.length = qTail.length := by
          have := Walk.length_support qTail
          cases hs : qTail.support with
          | nil => exact absurd hs (Walk.support_ne_nil qTail)
          | cons _ tl => simp [hs] at this ⊢; omega
        have hget : qTail.getVert (idx + 1) = z := by
          rw [Walk.getVert_eq_support_getElem qTail (by omega)]
          simpa [List.getElem_tail] using hidx_eq
        exact hqTail_disj (idx + 1) (by omega) (by omega) (hget.symm ▸ hzP)
      have huniq_dist : wL.length = T.dist u0 x := by
        obtain ⟨w_opt, hw_opt⟩ := (hT.connected u0 x).exists_walk_length_eq_dist
        have hopt_path : w_opt.IsPath := w_opt.isPath_of_length_eq_dist hw_opt
        have hsub : Subsingleton (T.Path u0 x) :=
          (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hT.isAcyclic) u0 x
        have heq : (⟨wL, hwL_path⟩ : T.Path u0 x) = ⟨w_opt, hopt_path⟩ := Subsingleton.elim _ _
        have : wL = w_opt := congrArg Subtype.val heq
        rw [this, hw_opt]
      have hlen_wL : wL.length = m + qTail.length := by
        simp only [wL, pL, Walk.length_append, Walk.length_copy, Walk.take_length, hP_len]
        omega
      have := hmax' u0 x
      omega
    -- Concatenate (P.drop m).reverse (v0 → vm) with qTail (vm → x): simple path of length (d - m) + s!
    have hpath_right : (d - m) + qTail.length ≤ d := by
      let pR := (P.drop m).reverse.copy rfl hvm_eq
      let wR := pR.append qTail
      have hwR_path : wR.IsPath := by
        rw [Walk.isPath_def]
        have hsup : wR.support = pR.support ++ qTail.support.tail := Walk.support_append pR qTail
        rw [hsup, List.nodup_append]
        refine ⟨((Walk.isPath_copy (P.drop m).reverse rfl hvm_eq).mpr (hP_path.drop m).reverse).support_nodup,
          hqTail_path.support_nodup.sublist (List.tail_sublist _), ?_⟩
        intro z hzR1 z' hzR2 hzz
        subst hzz
        have hzP : z ∈ P.support := by
          have h1 : z ∈ (P.drop m).support := by
            have h0 : z ∈ (P.drop m).reverse.support := by simpa [pR] using hzR1
            rwa [Walk.support_reverse, List.mem_reverse] at h0
          rw [Walk.drop_support_eq_support_drop_min] at h1
          exact List.mem_of_mem_drop h1
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hzR2
        have hlen_t : qTail.support.tail.length = qTail.length := by
          have := Walk.length_support qTail
          cases hs : qTail.support with
          | nil => exact absurd hs (Walk.support_ne_nil qTail)
          | cons _ tl => simp [hs] at this ⊢; omega
        have hget : qTail.getVert (idx + 1) = z := by
          rw [Walk.getVert_eq_support_getElem qTail (by omega)]
          simpa [List.getElem_tail] using hidx_eq
        exact hqTail_disj (idx + 1) (by omega) (by omega) (hget.symm ▸ hzP)
      have huniq_dist : wR.length = T.dist v0 x := by
        obtain ⟨w_opt, hw_opt⟩ := (hT.connected v0 x).exists_walk_length_eq_dist
        have hopt_path : w_opt.IsPath := w_opt.isPath_of_length_eq_dist hw_opt
        have hsub : Subsingleton (T.Path v0 x) :=
          (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hT.isAcyclic) v0 x
        have heq : (⟨wR, hwR_path⟩ : T.Path v0 x) = ⟨w_opt, hopt_path⟩ := Subsingleton.elim _ _
        have : wR = w_opt := congrArg Subtype.val heq
        rw [this, hw_opt]
      have hlen_wR : wR.length = (d - m) + qTail.length := by
        simp only [wR, pR, Walk.length_append, Walk.length_copy, Walk.length_reverse, Walk.drop_length, hP_len]
        rfl
      have := hmax' v0 x
      omega
    -- Triangle inequality: T.dist r x ≤ T.dist r (P.getVert m) + T.dist (q.getVert jMax) x ≤ |m - d/2| + qTail.length ≤ 2
    have htri : T.dist r x ≤ T.dist r (P.getVert m) + T.dist (P.getVert m) x :=
      hT.connected.dist_triangle
    have htail_dist : T.dist (P.getVert m) x ≤ qTail.length := by
      rw [hvm_eq]; exact SimpleGraph.dist_le qTail
    have hmid_dist : T.dist r (P.getVert m) ≤ (d / 2 - m) + (m - d / 2) :=
      hP_subdist (d / 2) m (by omega) hm_le
    omega
  -- Convert T.dist r x ≤ 2 into HasRadiusLeTwo T r
  obtain ⟨w, hw_len⟩ := (hT.connected r x).exists_walk_length_eq_dist
  cases w with
  | nil => exact Or.inl rfl
  | @cons _ b _ hrb w1 =>
    cases w1 with
    | nil => exact Or.inr (Or.inl hrb)
    | @cons _ y _ hby w2 =>
      cases w2 with
      | nil => exact Or.inr (Or.inr ⟨b, hrb, hby⟩)
      | cons _ _ => simp only [Walk.length_cons] at hw_len; omega

/-- **Complete Universal Diameter-≤4 Theorem (`embed_diam_le_four`):**
Every tree `T : SimpleGraph (Fin (k + 1))` (`1 ≤ k`) with `∀ u v, T.dist u v ≤ 4` embeds into
EVERY graph `G : SimpleGraph (Fin n)` (`1 ≤ n`) with `n ≤ 2 * |{v | k ≤ G.degree v}|`. -/
theorem embed_diam_le_four {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdiam : ∀ u v : Fin (k + 1), T.dist u v ≤ 4) :
    Nonempty (T.Copy G) := by
  have : Nonempty (Fin (k + 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r, hr⟩ := exists_center_of_dist_le_four T hT hdiam
  exact embed_radius_le_two hn hk G hS T hT r hr

end LKSRadiusTwo

namespace LKSDiamFive

open SimpleGraph Finset

abbrev treeT := BLWThm4Cor9.treeT

private theorem treeT_connected (p q r : ℕ) : (treeT p q r).Connected :=
  BLWThm4Cor9.treeT_connected p q r

theorem treeT_isTree (p q r : ℕ) : (treeT p q r).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨treeT_connected p q r, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard : Fintype.card (treeT p q r).edgeSet = (treeT p q r).edgeFinset.card :=
    (Set.toFinset_card _).symm
  rw [hcard]
  have hedge : (treeT p q r).edgeFinset.card = p + q + r := by
    let g : Fin (p + q + r) → Sym2 (Fin (p + q + r + 1)) := fun i =>
      if h : i.val < p + q then s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
      else s(⟨p, by omega⟩, ⟨i.val + 1, by omega⟩)
    have hbij : (treeT p q r).edgeFinset.card = (Finset.univ : Finset (Fin (p + q + r))).card := by
      symm; refine Finset.card_bij (fun i _ => g i) ?_ ?_ ?_
      · intro i _
        rw [mem_edgeFinset]
        dsimp only [g]
        split_ifs with h
        · exact Or.inl ⟨rfl, by dsimp; omega⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩))
      · intro i _ j _ hij
        dsimp only [g] at hij
        split_ifs at hij with hi hj
        · rw [Sym2.eq_iff] at hij
          rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have h1' := congrArg (fun x : Fin (p + q + r + 1) => x.val) h1
            exact Fin.ext (by simpa using h1')
          · have h1' := congrArg (fun x : Fin (p + q + r + 1) => x.val) h1
            have h2' := congrArg (fun x : Fin (p + q + r + 1) => x.val) h2
            simp at h1' h2'; omega
        · rw [Sym2.eq_iff] at hij
          rcases hij with ⟨_, h2⟩ | ⟨h1, _⟩
          · have h2' := congrArg (fun x : Fin (p + q + r + 1) => x.val) h2
            simp at h2'; omega
          · have h1' := congrArg (fun x : Fin (p + q + r + 1) => x.val) h1
            simp at h1'; omega
        · rw [Sym2.eq_iff] at hij
          rcases hij with ⟨_, h2⟩ | ⟨_, h2⟩
          · have h2' := congrArg (fun x : Fin (p + q + r + 1) => x.val) h2
            simp at h2'; omega
          · have h2' := congrArg (fun x : Fin (p + q + r + 1) => x.val) h2
            simp at h2'; omega
        · rw [Sym2.eq_iff] at hij
          rcases hij with ⟨_, h2⟩ | ⟨h1, _⟩
          · have h2' := congrArg (fun x : Fin (p + q + r + 1) => x.val) h2
            simp at h2'; exact Fin.ext (by omega)
          · have h1' := congrArg (fun x : Fin (p + q + r + 1) => x.val) h1
            simp at h1'; omega
      · intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          change (treeT p q r).Adj a b at he
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [g]; rw [dif_pos (by omega)]
            congr 1; exact Fin.ext (by dsimp; omega)
          · refine ⟨⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [g]; rw [dif_pos (by omega)]
            rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by dsimp; omega)
          · refine ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [g]; rw [dif_neg (by omega)]
            congr 1; exact Fin.ext (by dsimp; omega); exact Fin.ext (by dsimp; omega)
          · refine ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [g]; rw [dif_neg (by omega)]
            rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by dsimp; omega); exact Fin.ext (by dsimp; omega)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hedge]

/-- Tree builder from a strictly decreasing parent function on `Fin (k + 1)`. -/
def parentTree {k : ℕ} (par : Fin (k + 1) → Fin (k + 1))
    (_h0 : par 0 = 0) (_hlt : ∀ i : Fin (k + 1), i ≠ 0 → (par i).val < i.val) :
    SimpleGraph (Fin (k + 1)) where
  Adj a b := (a ≠ 0 ∧ par a = b) ∨ (b ≠ 0 ∧ par b = a)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨ha, heq⟩ | ⟨ha, heq⟩
    · have := _hlt a ha; rw [heq] at this; omega
    · have := _hlt a ha; rw [heq] at this; omega⟩

instance instDecidableRelParentTree {k : ℕ} (par : Fin (k + 1) → Fin (k + 1))
    (h0 : par 0 = 0) (hlt : ∀ i : Fin (k + 1), i ≠ 0 → (par i).val < i.val) :
    DecidableRel (parentTree par h0 hlt).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem parentTree_isTree {k : ℕ} (par : Fin (k + 1) → Fin (k + 1))
    (h0 : par 0 = 0) (hlt : ∀ i : Fin (k + 1), i ≠ 0 → (par i).val < i.val) :
    (parentTree par h0 hlt).IsTree := by
  have hconn : (parentTree par h0 hlt).Connected := by
    have hreach0 : ∀ m : ℕ, ∀ (i : Fin (k + 1)), i.val = m →
        (parentTree par h0 hlt).Reachable 0 i := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro i him
        by_cases hi0 : i = 0
        · subst hi0; exact Reachable.refl 0
        · have hlt_i := hlt i hi0
          have hp_reach := ih (par i).val (by omega) (par i) rfl
          have hadj : (parentTree par h0 hlt).Adj (par i) i := Or.inr ⟨hi0, rfl⟩
          exact hp_reach.trans hadj.reachable
    exact Connected.mk fun a b => (hreach0 a.val a rfl).symm.trans (hreach0 b.val b rfl)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard : Fintype.card (parentTree par h0 hlt).edgeSet = (parentTree par h0 hlt).edgeFinset.card :=
    (Set.toFinset_card _).symm
  rw [hcard]
  have hedge : (parentTree par h0 hlt).edgeFinset.card = k := by
    let g : Fin k → Sym2 (Fin (k + 1)) := fun i => s(par i.succ, i.succ)
    have hbij : (parentTree par h0 hlt).edgeFinset.card = (Finset.univ : Finset (Fin k)).card := by
      symm; refine Finset.card_bij (fun i _ => g i) ?_ ?_ ?_
      · intro i _
        rw [mem_edgeFinset]
        exact Or.inr ⟨Fin.succ_ne_zero i, rfl⟩
      · intro i _ j _ hij
        dsimp only [g] at hij
        rw [Sym2.eq_iff] at hij
        rcases hij with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact Fin.succ_injective _ h2
        · exfalso
          have hlti := hlt i.succ (Fin.succ_ne_zero i)
          have hltj := hlt j.succ (Fin.succ_ne_zero j)
          rw [h1] at hlti; rw [← h2] at hltj; omega
      · intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          change (parentTree par h0 hlt).Adj a b at he
          rcases he with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
          · refine ⟨a.pred ha, Finset.mem_univ _, ?_⟩
            dsimp only [g]; rw [Fin.succ_pred, Sym2.eq_swap]
          · refine ⟨b.pred hb, Finset.mem_univ _, ?_⟩
            dsimp only [g]; rw [Fin.succ_pred]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hedge]

/-- Uncovered `k = 7` diameter-5 caterpillar `D5_12`: spine `0—1—2—3—4—5`, leaves `6` at `1` and `7` at `2`. -/
def par_D5_12 : Fin 8 → Fin 8 := fun i =>
  match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 1 | _ => 2

def tree_D5_12 : SimpleGraph (Fin 8) :=
  parentTree par_D5_12 (by decide) (by intro i hi; fin_cases i <;> simp at hi <;> decide)

instance : DecidableRel tree_D5_12.Adj := by unfold tree_D5_12; infer_instance
theorem tree_D5_12_isTree : tree_D5_12.IsTree := parentTree_isTree _ _ _

/-- Uncovered `k = 7` diameter-5 caterpillar `D5_13`: spine `0—1—2—3—4—5`, leaves `6` at `1` and `7` at `3`. -/
def par_D5_13 : Fin 8 → Fin 8 := fun i =>
  match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 1 | _ => 3

def tree_D5_13 : SimpleGraph (Fin 8) :=
  parentTree par_D5_13 (by decide) (by intro i hi; fin_cases i <;> simp at hi <;> decide)

instance : DecidableRel tree_D5_13.Adj := by unfold tree_D5_13; infer_instance
theorem tree_D5_13_isTree : tree_D5_13.IsTree := parentTree_isTree _ _ _

/-- Uncovered `k = 7` diameter-5 caterpillar `D5_14`: spine `0—1—2—3—4—5`, leaves `6` at `1` and `7` at `4`. -/
def par_D5_14 : Fin 8 → Fin 8 := fun i =>
  match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 1 | _ => 4

def tree_D5_14 : SimpleGraph (Fin 8) :=
  parentTree par_D5_14 (by decide) (by intro i hi; fin_cases i <;> simp at hi <;> decide)

instance : DecidableRel tree_D5_14.Adj := by unfold tree_D5_14; infer_instance
theorem tree_D5_14_isTree : tree_D5_14.IsTree := parentTree_isTree _ _ _

/-- Uncovered `k = 7` diameter-5 caterpillar `D5_23`: spine `0—1—2—3—4—5`, leaves `6` at `2` and `7` at `3`. -/
def par_D5_23 : Fin 8 → Fin 8 := fun i =>
  match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 2 | _ => 3

def tree_D5_23 : SimpleGraph (Fin 8) :=
  parentTree par_D5_23 (by decide) (by intro i hi; fin_cases i <;> simp at hi <;> decide)

instance : DecidableRel tree_D5_23.Adj := by unfold tree_D5_23; infer_instance
theorem tree_D5_23_isTree : tree_D5_23.IsTree := parentTree_isTree _ _ _

/-- Uncovered `k = 7` diameter-5 non-caterpillar spider `S_{3,2,2}`:
spine `0—1—2—3—4—5`, plus length-2 chain `2—6—7` (arms of lengths `3, 2, 2` from vertex `2`). -/
def par_S322 : Fin 8 → Fin 8 := fun i =>
  match i.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 2 | _ => 6

def tree_S322 : SimpleGraph (Fin 8) :=
  parentTree par_S322 (by decide) (by intro i hi; fin_cases i <;> simp at hi <;> decide)

instance : DecidableRel tree_S322.Adj := by unfold tree_S322; infer_instance
theorem tree_S322_isTree : tree_S322.IsTree := parentTree_isTree _ _ _

/-! ## Section 3: Exhaustive Classification of All Diameter-5 Trees for `4 ≤ k ≤ 7` -/

/-- Any injective graph homomorphism between two trees on `Fin (k + 1)` is a graph isomorphism. -/
theorem tree_iso_of_inj_hom {k : ℕ}
    {M T : SimpleGraph (Fin (k + 1))} [DecidableRel M.Adj] [DecidableRel T.Adj]
    (hM : M.IsTree) (hT : T.IsTree)
    (f : Fin (k + 1) → Fin (k + 1)) (hinj : Function.Injective f)
    (hadj : ∀ a b, M.Adj a b → T.Adj (f a) (f b)) :
    Nonempty (T ≃g M) := by
  classical
  have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hinj
  let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.ofBijective f hbij
  have hM_card : M.edgeFinset.card = k := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp hM).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    have hc : Fintype.card M.edgeSet = M.edgeFinset.card := (Set.toFinset_card _).symm
    omega
  have hT_card : T.edgeFinset.card = k := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    have hc : Fintype.card T.edgeSet = T.edgeFinset.card := (Set.toFinset_card _).symm
    omega
  let mapE : Sym2 (Fin (k + 1)) → Sym2 (Fin (k + 1)) := Sym2.map f
  have hsub : M.edgeFinset.image mapE ⊆ T.edgeFinset := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_edgeFinset] at hy ⊢
    induction y using Sym2.ind with
    | _ a b => exact hadj a b hy
  have hmap_inj : Function.Injective mapE := Sym2.map.injective hinj
  have himg_eq : M.edgeFinset.image mapE = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hmap_inj, hM_card, hT_card])
  have hiff : ∀ {a b}, T.Adj (e a) (e b) ↔ M.Adj a b := by
    intro a b
    refine ⟨fun h => ?_, fun h => hadj a b h⟩
    have hmem : s(f a, f b) ∈ T.edgeFinset := (mem_edgeFinset).mpr h
    rw [← himg_eq] at hmem
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
    have hy_eq' : y = s(a, b) := hmap_inj hy_eq
    rw [hy_eq', mem_edgeFinset] at hy
    exact hy
  exact ⟨({ toEquiv := e, map_rel_iff' := hiff } : M ≃g T).symm⟩

/-- Helper: in a tree `T` with a diameter-5 path `P`, an off-path vertex `x` adjacent to `P.getVert i`
must satisfy `1 ≤ i ≤ 4`. -/
private lemma off_path_idx_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hdiam : ∀ u v, T.dist u v ≤ 5)
    {u0 v0 : V} (P : T.Walk u0 v0) (hP_len : P.length = 5) (hP_path : P.IsPath)
    {x : V} (hx_off : x ∉ P.support) {i : ℕ} (hi : i ≤ 5) (hadj : T.Adj (P.getVert i) x) :
    1 ≤ i ∧ i ≤ 4 := by
  have huniq : ∀ {a b : V} (w : T.Walk a b), w.IsPath → w.length ≤ 5 := by
    intro a b w hw
    obtain ⟨w0, hw0⟩ := (hT.connected a b).exists_walk_length_eq_dist
    have hw0_path : w0.IsPath := w0.isPath_of_length_eq_dist hw0
    have hsub : Subsingleton (T.Path a b) :=
      (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hT.isAcyclic) a b
    have heq : w = w0 := congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : T.Path a b) ⟨w0, hw0_path⟩)
    rw [heq, hw0]; exact hdiam a b
  have hi_ne0 : i ≠ 0 := by
    intro hi0; subst hi0
    have hadj' : T.Adj x u0 := by rw [Walk.getVert_zero] at hadj; exact hadj.symm
    have hw : (Walk.cons hadj' P).IsPath := hP_path.cons hx_off
    have hle := huniq _ hw
    simp [hP_len] at hle
  have hi_ne5 : i ≠ 5 := by
    intro hi5; subst hi5
    have hadj' : T.Adj x v0 := by
      have hv : P.getVert 5 = v0 := by rw [← hP_len]; exact Walk.getVert_length P
      rw [hv] at hadj; exact hadj.symm
    have hx_rev : x ∉ P.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
    have hw : (Walk.cons hadj' P.reverse).IsPath := hP_path.reverse.cons hx_rev
    have hle := huniq _ hw
    simp [hP_len] at hle
  omega

/-- Helper: in a tree `T` with diameter-5 path `P`, a length-2 off-path chain `P.getVert i — x — y`
must attach at `i = 2` or `i = 3`. -/
private lemma off_path_chain_idx_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hdiam : ∀ u v, T.dist u v ≤ 5)
    {u0 v0 : V} (P : T.Walk u0 v0) (hP_len : P.length = 5) (hP_path : P.IsPath)
    {x y : V} (hx_off : x ∉ P.support) (hy_off : y ∉ P.support) (hxy : T.Adj x y)
    {i : ℕ} (hi : i ≤ 5) (hadj : T.Adj (P.getVert i) x) :
    i = 2 ∨ i = 3 := by
  have huniq : ∀ {a b : V} (w : T.Walk a b), w.IsPath → w.length ≤ 5 := by
    intro a b w hw
    obtain ⟨w0, hw0⟩ := (hT.connected a b).exists_walk_length_eq_dist
    have hw0_path : w0.IsPath := w0.isPath_of_length_eq_dist hw0
    have hsub : Subsingleton (T.Path a b) :=
      (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hT.isAcyclic) a b
    have heq : w = w0 := congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : T.Path a b) ⟨w0, hw0_path⟩)
    rw [heq, hw0]; exact hdiam a b
  have hne_xy : x ≠ y := T.ne_of_adj hxy
  have hleft : 2 + i ≤ 5 := by
    let pL : T.Walk (P.getVert i) u0 := (P.take i).reverse
    have hpL_path : pL.IsPath := (hP_path.take i).reverse
    have hx_not_pL : x ∉ pL.support := by
      intro hm
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_take] at hm
      exact hx_off (List.mem_of_mem_take hm)
    have hy_not_pL : y ∉ pL.support := by
      intro hm
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_take] at hm
      exact hy_off (List.mem_of_mem_take hm)
    have w1_path : (Walk.cons hadj.symm pL).IsPath := hpL_path.cons hx_not_pL
    have hy_not_w1 : y ∉ (Walk.cons hadj.symm pL).support := by
      simp [Walk.support_cons, hne_xy.symm, hy_not_pL]
    have w2_path : (Walk.cons hxy.symm (Walk.cons hadj.symm pL)).IsPath := w1_path.cons hy_not_w1
    have hle := huniq _ w2_path
    simp only [Walk.length_cons, pL, Walk.length_reverse, Walk.take_length, hP_len] at hle
    omega
  have hright : 2 + (5 - i) ≤ 5 := by
    let pR : T.Walk (P.getVert i) v0 := P.drop i
    have hpR_path : pR.IsPath := hP_path.drop i
    have hx_not_pR : x ∉ pR.support := by
      intro hm
      rw [Walk.drop_support_eq_support_drop_min] at hm
      exact hx_off (List.mem_of_mem_drop hm)
    have hy_not_pR : y ∉ pR.support := by
      intro hm
      rw [Walk.drop_support_eq_support_drop_min] at hm
      exact hy_off (List.mem_of_mem_drop hm)
    have w1_path : (Walk.cons hadj.symm pR).IsPath := hpR_path.cons hx_not_pR
    have hy_not_w1 : y ∉ (Walk.cons hadj.symm pR).support := by
      simp [Walk.support_cons, hne_xy.symm, hy_not_pR]
    have w2_path : (Walk.cons hxy.symm (Walk.cons hadj.symm pR)).IsPath := w1_path.cons hy_not_w1
    have hle := huniq _ w2_path
    simp only [Walk.length_cons, pR, Walk.drop_length, hP_len] at hle
    omega
  omega

private lemma exists_spine_adj_of_off_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u0 v0 : V} (P : T.Walk u0 v0) (hP_len : P.length = 5)
    {x : V} (hx_off : x ∉ P.support) (honly : ∀ z : V, z ∈ P.support ∨ z = x) :
    ∃ i : ℕ, i ≤ 5 ∧ T.Adj (P.getVert i) x := by
  obtain ⟨w, _⟩ := (hT.connected x u0).exists_walk_length_eq_dist
  cases w with
  | nil => exact absurd (Walk.start_mem_support P) hx_off
  | @cons _ z _ hxz _ =>
    have hz_ne_x : z ≠ x := (T.ne_of_adj hxz).symm
    have hzP : z ∈ P.support := (honly z).resolve_right hz_ne_x
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hzP
    have hlen : P.support.length = 6 := by rw [Walk.length_support, hP_len]
    refine ⟨i, by omega, ?_⟩
    rw [Walk.getVert_eq_support_getElem P (by omega), hi_eq]
    exact hxz.symm

theorem classify_diam_eq_5_k5 (T : SimpleGraph (Fin 6)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hex : ∃ u v : Fin 6, T.dist u v = 5) :
    Nonempty (T ≃g treeT 5 0 0) := by
  rcases hex with ⟨u0, v0, hdist⟩
  obtain ⟨P, hP_len⟩ := (hT.connected u0 v0).exists_walk_length_eq_dist
  have hP_path : P.IsPath := P.isPath_of_length_eq_dist hP_len
  rw [hdist] at hP_len
  let f : Fin 6 → Fin 6 := fun i => P.getVert i.val
  have hf_inj : Function.Injective f := fun a b hab =>
    Fin.ext (hP_path.getVert_injOn (show a.val ≤ P.length by omega) (show b.val ≤ P.length by omega) hab)
  have hf_adj : ∀ a b : Fin 6, (treeT 5 0 0).Adj a b → T.Adj (f a) (f b) := by
    intro a b hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · dsimp only [f]; rw [← h1]; exact Walk.adj_getVert_succ P (by omega)
    · dsimp only [f]; rw [← h1]; exact (Walk.adj_getVert_succ P (by omega)).symm
    · omega
    · omega
  exact tree_iso_of_inj_hom (treeT_isTree 5 0 0) hT f hf_inj hf_adj

private lemma mk_k6_iso_from_spine (T : SimpleGraph (Fin 7)) [DecidableRel T.Adj] (hT : T.IsTree)
    (M : SimpleGraph (Fin 7)) [DecidableRel M.Adj] (hM : M.IsTree)
    (s : ℕ → Fin 7) (hs_inj : ∀ a b, a ≤ 5 → b ≤ 5 → s a = s b → a = b)
    (x : Fin 7) (hx_off : ∀ m, m ≤ 5 → s m ≠ x)
    (hM_edge : ∀ a b : Fin 7, M.Adj a b →
      T.Adj (if a.val ≤ 5 then s a.val else x) (if b.val ≤ 5 then s b.val else x)) :
    Nonempty (T ≃g M) := by
  let f : Fin 7 → Fin 7 := fun m => if m.val ≤ 5 then s m.val else x
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.val ≤ 5 <;> by_cases hb : b.val ≤ 5
    · rw [if_pos ha, if_pos hb] at hab; exact Fin.ext (hs_inj a.val b.val ha hb hab)
    · rw [if_pos ha, if_neg hb] at hab; exact absurd hab (hx_off a.val ha)
    · rw [if_neg ha, if_pos hb] at hab; exact absurd hab.symm (hx_off b.val hb)
    · exact Fin.ext (by omega)
  exact tree_iso_of_inj_hom hM hT f hf_inj hM_edge

theorem classify_diam_eq_5_k6 (T : SimpleGraph (Fin 7)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdiam : ∀ u v : Fin 7, T.dist u v ≤ 5) (hex : ∃ u v : Fin 7, T.dist u v = 5) :
    Nonempty (T ≃g treeT 1 4 1) ∨ Nonempty (T ≃g treeT 2 3 1) := by
  classical
  rcases hex with ⟨u0, v0, hdist⟩
  obtain ⟨P, hP_len⟩ := (hT.connected u0 v0).exists_walk_length_eq_dist
  have hP_path : P.IsPath := P.isPath_of_length_eq_dist hP_len
  rw [hdist] at hP_len
  let S : Finset (Fin 7) := P.support.toFinset
  have hS_card : S.card = 6 := by
    rw [List.toFinset_card_of_nodup hP_path.support_nodup, Walk.length_support, hP_len]
  have hoff_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hoff_card
  have hx_mem : x ∈ Finset.univ \ S := hx_eq ▸ Finset.mem_singleton_self x
  have hx_off : x ∉ P.support := by simpa [S] using (Finset.mem_sdiff.mp hx_mem).2
  have honly : ∀ z : Fin 7, z ∈ P.support ∨ z = x := by
    intro z
    by_cases hz : z ∈ P.support
    · exact Or.inl hz
    · have hz' : z ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simpa [S] using hz⟩
      rw [hx_eq, Finset.mem_singleton] at hz'
      exact Or.inr hz'
  obtain ⟨i, hi_le, hadj⟩ := exists_spine_adj_of_off_singleton hT P hP_len hx_off honly
  obtain ⟨hi1, hi4⟩ := off_path_idx_bounds hT hdiam P hP_len hP_path hx_off hi_le hadj
  let sf : ℕ → Fin 7 := fun m => P.getVert m
  let sr : ℕ → Fin 7 := fun m => P.getVert (5 - m)
  have hsf_inj : ∀ a b, a ≤ 5 → b ≤ 5 → sf a = sf b → a = b := fun a b ha hb h =>
    hP_path.getVert_injOn (show a ≤ P.length by omega) (show b ≤ P.length by omega) h
  have hsr_inj : ∀ a b, a ≤ 5 → b ≤ 5 → sr a = sr b → a = b := fun a b ha hb h => by
    have := hP_path.getVert_injOn (show 5 - a ≤ P.length by omega) (show 5 - b ≤ P.length by omega) h
    omega
  have hsf_adj : ∀ m, m < 5 → T.Adj (sf m) (sf (m + 1)) := fun m hm => Walk.adj_getVert_succ P (by omega)
  have hsr_adj : ∀ m, m < 5 → T.Adj (sr m) (sr (m + 1)) := fun m hm => by
    dsimp only [sr]; have hst : 5 - m = (5 - (m + 1)) + 1 := by omega
    rw [hst]; exact (Walk.adj_getVert_succ P (by omega)).symm
  have hsf_off : ∀ m, m ≤ 5 → sf m ≠ x := fun m _ h => hx_off (h ▸ Walk.getVert_mem_support P m)
  have hsr_off : ∀ m, m ≤ 5 → sr m ≠ x := fun m _ h => hx_off (h ▸ Walk.getVert_mem_support P (5 - m))
  have match_k6 : ∀ (M : SimpleGraph (Fin 7)) [DecidableRel M.Adj] (hM : M.IsTree) (a0 : ℕ)
      (hM_spec : ∀ u v : Fin 7, M.Adj u v →
        (u.val + 1 = v.val ∧ v.val ≤ 5) ∨ (v.val + 1 = u.val ∧ u.val ≤ 5) ∨
        (u.val = a0 ∧ v.val = 6) ∨ (v.val = a0 ∧ u.val = 6))
      (s : ℕ → Fin 7) (hs_inj : ∀ a b, a ≤ 5 → b ≤ 5 → s a = s b → a = b)
      (hs_adj : ∀ m, m < 5 → T.Adj (s m) (s (m + 1))) (hs_off : ∀ m, m ≤ 5 → s m ≠ x)
      (h1 : T.Adj (s a0) x), a0 ≤ 5 → Nonempty (T ≃g M) := by
    intro M _ hM a0 hM_spec s hs_inj hs_adj hs_off h1 ha0
    refine mk_k6_iso_from_spine T hT M hM s hs_inj x hs_off ?_
    intro u v huv
    rcases hM_spec u v huv with ⟨h, hle⟩ | ⟨h, hle⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · rw [if_pos (by omega), if_pos (by omega), ← h]; exact hs_adj u.val (by omega)
    · rw [if_pos (by omega), if_pos (by omega), ← h]; exact (hs_adj v.val (by omega)).symm
    · rw [if_pos (by omega), if_neg (by omega), hu]; exact h1
    · rw [if_neg (by omega), if_pos (by omega), hv]; exact h1.symm
  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl
  · exact Or.inl (match_k6 (treeT 1 4 1) (treeT_isTree 1 4 1) 1 (by decide) sf hsf_inj hsf_adj hsf_off hadj (by decide))
  · exact Or.inr (match_k6 (treeT 2 3 1) (treeT_isTree 2 3 1) 2 (by decide) sf hsf_inj hsf_adj hsf_off hadj (by decide))
  · exact Or.inr (match_k6 (treeT 2 3 1) (treeT_isTree 2 3 1) 2 (by decide) sr hsr_inj hsr_adj hsr_off hadj (by decide))
  · exact Or.inl (match_k6 (treeT 1 4 1) (treeT_isTree 1 4 1) 1 (by decide) sr hsr_inj hsr_adj hsr_off hadj (by decide))

private lemma mk_k7_iso_from_spine (T : SimpleGraph (Fin 8)) [DecidableRel T.Adj] (hT : T.IsTree)
    (M : SimpleGraph (Fin 8)) [DecidableRel M.Adj] (hM : M.IsTree)
    (s : ℕ → Fin 8) (hs_inj : ∀ a b, a ≤ 5 → b ≤ 5 → s a = s b → a = b)
    (x y : Fin 8) (hxy_ne : x ≠ y)
    (hx_off : ∀ m, m ≤ 5 → s m ≠ x) (hy_off : ∀ m, m ≤ 5 → s m ≠ y)
    (hM_edge : ∀ a b : Fin 8, M.Adj a b →
      T.Adj (if a.val ≤ 5 then s a.val else if a.val = 6 then x else y)
            (if b.val ≤ 5 then s b.val else if b.val = 6 then x else y)) :
    Nonempty (T ≃g M) := by
  let f : Fin 8 → Fin 8 := fun m => if m.val ≤ 5 then s m.val else if m.val = 6 then x else y
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.val ≤ 5
    · rw [if_pos ha] at hab
      by_cases hb : b.val ≤ 5
      · rw [if_pos hb] at hab; exact Fin.ext (hs_inj a.val b.val ha hb hab)
      · rw [if_neg hb] at hab
        by_cases hb6 : b.val = 6
        · rw [if_pos hb6] at hab; exact absurd hab (hx_off a.val ha)
        · rw [if_neg hb6] at hab; exact absurd hab (hy_off a.val ha)
    · rw [if_neg ha] at hab
      by_cases ha6 : a.val = 6
      · rw [if_pos ha6] at hab
        by_cases hb : b.val ≤ 5
        · rw [if_pos hb] at hab; exact absurd hab.symm (hx_off b.val hb)
        · rw [if_neg hb] at hab
          by_cases hb6 : b.val = 6
          · exact Fin.ext (by omega)
          · rw [if_neg hb6] at hab; exact absurd hab hxy_ne
      · rw [if_neg ha6] at hab
        by_cases hb : b.val ≤ 5
        · rw [if_pos hb] at hab; exact absurd hab.symm (hy_off b.val hb)
        · rw [if_neg hb] at hab
          by_cases hb6 : b.val = 6
          · rw [if_pos hb6] at hab; exact absurd hab.symm hxy_ne
          · exact Fin.ext (by omega)
  exact tree_iso_of_inj_hom hM hT f hf_inj hM_edge

theorem classify_diam_eq_5_k7 (T : SimpleGraph (Fin 8)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdiam : ∀ u v : Fin 8, T.dist u v ≤ 5) (hex : ∃ u v : Fin 8, T.dist u v = 5) :
    Nonempty (T ≃g treeT 1 4 2) ∨ Nonempty (T ≃g treeT 2 3 2) ∨
    Nonempty (T ≃g tree_D5_12) ∨ Nonempty (T ≃g tree_D5_13) ∨
    Nonempty (T ≃g tree_D5_14) ∨ Nonempty (T ≃g tree_D5_23) ∨
    Nonempty (T ≃g tree_S322) := by
  classical
  rcases hex with ⟨u0, v0, hdist⟩
  obtain ⟨P, hP_len⟩ := (hT.connected u0 v0).exists_walk_length_eq_dist
  have hP_path : P.IsPath := P.isPath_of_length_eq_dist hP_len
  rw [hdist] at hP_len
  let S : Finset (Fin 8) := P.support.toFinset
  have hS_card : S.card = 6 := by
    rw [List.toFinset_card_of_nodup hP_path.support_nodup, Walk.length_support, hP_len]
  have hoff_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
  obtain ⟨x, y, hxy_ne, hxy_eq⟩ := Finset.card_eq_two.mp hoff_card
  have hx_off : x ∉ P.support := by
    have : x ∈ Finset.univ \ S := hxy_eq ▸ Finset.mem_insert_self x {y}
    simpa [S] using (Finset.mem_sdiff.mp this).2
  have hy_off : y ∉ P.support := by
    have : y ∈ Finset.univ \ S := hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simpa [S] using (Finset.mem_sdiff.mp this).2
  have honly : ∀ z : Fin 8, z ∈ P.support ∨ z = x ∨ z = y := by
    intro z
    by_cases hz : z ∈ P.support
    · exact Or.inl hz
    · have hz' : z ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simpa [S] using hz⟩
      rw [hxy_eq, Finset.mem_insert, Finset.mem_singleton] at hz'
      exact Or.inr hz'
  let sf : ℕ → Fin 8 := fun m => P.getVert m
  let sr : ℕ → Fin 8 := fun m => P.getVert (5 - m)
  have hsf_inj : ∀ a b, a ≤ 5 → b ≤ 5 → sf a = sf b → a = b := fun a b ha hb h =>
    hP_path.getVert_injOn (show a ≤ P.length by omega) (show b ≤ P.length by omega) h
  have hsr_inj : ∀ a b, a ≤ 5 → b ≤ 5 → sr a = sr b → a = b := fun a b ha hb h => by
    have := hP_path.getVert_injOn (show 5 - a ≤ P.length by omega) (show 5 - b ≤ P.length by omega) h
    omega
  have hsf_adj : ∀ m, m < 5 → T.Adj (sf m) (sf (m + 1)) := fun m hm => Walk.adj_getVert_succ P (by omega)
  have hsr_adj : ∀ m, m < 5 → T.Adj (sr m) (sr (m + 1)) := fun m hm => by
    dsimp only [sr]; have hst : 5 - m = (5 - (m + 1)) + 1 := by omega
    rw [hst]; exact (Walk.adj_getVert_succ P (by omega)).symm
  have hsf_off_x : ∀ m, m ≤ 5 → sf m ≠ x := fun m _ h => hx_off (h ▸ Walk.getVert_mem_support P m)
  have hsf_off_y : ∀ m, m ≤ 5 → sf m ≠ y := fun m _ h => hy_off (h ▸ Walk.getVert_mem_support P m)
  have hsr_off_x : ∀ m, m ≤ 5 → sr m ≠ x := fun m _ h => hx_off (h ▸ Walk.getVert_mem_support P (5 - m))
  have hsr_off_y : ∀ m, m ≤ 5 → sr m ≠ y := fun m _ h => hy_off (h ▸ Walk.getVert_mem_support P (5 - m))
  have get_spine_nb : ∀ z : Fin 8, z ∉ P.support →
      (∃ i ≤ 5, T.Adj (P.getVert i) z) ∨ (∃ w : Fin 8, w ∉ P.support ∧ T.Adj z w) := by
    intro z hz
    obtain ⟨w, _⟩ := (hT.connected z u0).exists_walk_length_eq_dist
    cases w with
    | nil => exact absurd (Walk.start_mem_support P) hz
    | @cons _ v _ hzv _ =>
      by_cases hvP : v ∈ P.support
      · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hvP
        have hlen : P.support.length = 6 := by rw [Walk.length_support, hP_len]
        left; refine ⟨i, by omega, ?_⟩
        rw [Walk.getVert_eq_support_getElem P (by omega), hi_eq]; exact hzv.symm
      · exact Or.inr ⟨v, hvP, hzv⟩
  by_cases hxy_adj : T.Adj x y
  · -- Subcase A: Chain of length 2 (x — y) → S_{3,2,2}
    have hex_attach : (∃ i ≤ 5, T.Adj (P.getVert i) x) ∨ (∃ i ≤ 5, T.Adj (P.getVert i) y) := by
      obtain ⟨w, hw_len⟩ := (hT.connected x u0).exists_walk_length_eq_dist
      have hw_path : w.IsPath := w.isPath_of_length_eq_dist hw_len
      cases w with
      | nil => exact absurd (Walk.start_mem_support P) hx_off
      | @cons _ z1 _ hxz1 w1 =>
        by_cases hz1P : z1 ∈ P.support
        · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hz1P
          have hlen : P.support.length = 6 := by rw [Walk.length_support, hP_len]
          left; refine ⟨i, by omega, ?_⟩
          rw [Walk.getVert_eq_support_getElem P (by omega), hi_eq]; exact hxz1.symm
        · have hz1_eq_y : z1 = y := by
            rcases honly z1 with h | h | h
            · exact absurd h hz1P
            · exact absurd h (T.ne_of_adj hxz1).symm
            · exact h
          cases w1 with
          | nil => exact absurd (Walk.start_mem_support P) (hz1_eq_y ▸ hy_off)
          | @cons _ z2 _ hyz2 _ =>
            have hz2_ne_x : z2 ≠ x := by
              intro h; subst h
              have hnd := hw_path.support_nodup
              simp [Walk.support_cons] at hnd
            have hz2_ne_y : z2 ≠ y := hz1_eq_y ▸ (T.ne_of_adj hyz2).symm
            have hz2P : z2 ∈ P.support := by
              rcases honly z2 with h | h | h
              · exact h
              · exact absurd h hz2_ne_x
              · exact absurd h hz2_ne_y
            obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hz2P
            have hlen : P.support.length = 6 := by rw [Walk.length_support, hP_len]
            right; refine ⟨i, by omega, ?_⟩
            rw [Walk.getVert_eq_support_getElem P (by omega), hi_eq]
            exact (hz1_eq_y ▸ hyz2).symm
    have finish_S322 : ∀ (a b : Fin 8), a ≠ b → a ∉ P.support → b ∉ P.support →
        T.Adj a b → ∀ i ≤ 5, T.Adj (P.getVert i) a → Nonempty (T ≃g tree_S322) := by
      intro a b hab ha_off hb_off hab_adj i hi hi_adj
      have ha_sf : ∀ m, m ≤ 5 → sf m ≠ a := fun m _ h => ha_off (h ▸ Walk.getVert_mem_support P m)
      have hb_sf : ∀ m, m ≤ 5 → sf m ≠ b := fun m _ h => hb_off (h ▸ Walk.getVert_mem_support P m)
      have ha_sr : ∀ m, m ≤ 5 → sr m ≠ a := fun m _ h => ha_off (h ▸ Walk.getVert_mem_support P (5 - m))
      have hb_sr : ∀ m, m ≤ 5 → sr m ≠ b := fun m _ h => hb_off (h ▸ Walk.getVert_mem_support P (5 - m))
      have hS_spec : ∀ u v : Fin 8, tree_S322.Adj u v →
          (u.val + 1 = v.val ∧ v.val ≤ 5) ∨ (v.val + 1 = u.val ∧ u.val ≤ 5) ∨
          (u.val = 2 ∧ v.val = 6) ∨ (v.val = 2 ∧ u.val = 6) ∨
          (u.val = 6 ∧ v.val = 7) ∨ (v.val = 6 ∧ u.val = 7) := by decide
      rcases off_path_chain_idx_bounds hT hdiam P hP_len hP_path ha_off hb_off hab_adj hi hi_adj with rfl | rfl
      · refine mk_k7_iso_from_spine T hT tree_S322 tree_S322_isTree sf hsf_inj a b hab ha_sf hb_sf ?_
        intro u v huv
        rcases hS_spec u v huv with ⟨h, hle⟩ | ⟨h, hle⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
        · rw [if_pos (by omega), if_pos (by omega), ← h]; exact hsf_adj u.val (by omega)
        · rw [if_pos (by omega), if_pos (by omega), ← h]; exact (hsf_adj v.val (by omega)).symm
        · rw [if_pos (by omega), if_neg (by omega), if_pos hv, hu]; exact hi_adj
        · rw [if_neg (by omega), if_pos hu, if_pos (by omega), hv]; exact hi_adj.symm
        · rw [if_neg (by omega), if_pos hu, if_neg (by omega), if_neg (by omega)]; exact hab_adj
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hv]; exact hab_adj.symm
      · refine mk_k7_iso_from_spine T hT tree_S322 tree_S322_isTree sr hsr_inj a b hab ha_sr hb_sr ?_
        intro u v huv
        rcases hS_spec u v huv with ⟨h, hle⟩ | ⟨h, hle⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
        · rw [if_pos (by omega), if_pos (by omega), ← h]; exact hsr_adj u.val (by omega)
        · rw [if_pos (by omega), if_pos (by omega), ← h]; exact (hsr_adj v.val (by omega)).symm
        · rw [if_pos (by omega), if_neg (by omega), if_pos hv, hu]; exact hi_adj
        · rw [if_neg (by omega), if_pos hu, if_pos (by omega), hv]; exact hi_adj.symm
        · rw [if_neg (by omega), if_pos hu, if_neg (by omega), if_neg (by omega)]; exact hab_adj
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hv]; exact hab_adj.symm
    rcases hex_attach with ⟨i, hi, hadj⟩ | ⟨i, hi, hadj⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (finish_S322 x y hxy_ne hx_off hy_off hxy_adj i hi hadj))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (finish_S322 y x hxy_ne.symm hy_off hx_off hxy_adj.symm i hi hadj))))))
  · -- Subcase B: Two non-adjacent off-path leaves x, y
    have hx_att : ∃ i ≤ 5, T.Adj (P.getVert i) x := by
      rcases get_spine_nb x hx_off with h | ⟨w, hw_off, hxw⟩
      · exact h
      · rcases honly w with h | hw | hw
        · exact absurd h hw_off
        · rw [hw] at hxw; exact absurd hxw (T.loopless.irrefl x)
        · rw [hw] at hxw; exact absurd hxw hxy_adj
    have hy_att : ∃ j ≤ 5, T.Adj (P.getVert j) y := by
      rcases get_spine_nb y hy_off with h | ⟨w, hw_off, hyw⟩
      · exact h
      · rcases honly w with h | hw | hw
        · exact absurd h hw_off
        · rw [hw] at hyw; exact absurd hyw.symm hxy_adj
        · rw [hw] at hyw; exact absurd hyw (T.loopless.irrefl y)
    rcases hx_att with ⟨i, hi_le, hxi⟩
    rcases hy_att with ⟨j, hj_le, hyj⟩
    obtain ⟨hi1, hi4⟩ := off_path_idx_bounds hT hdiam P hP_len hP_path hx_off hi_le hxi
    obtain ⟨hj1, hj4⟩ := off_path_idx_bounds hT hdiam P hP_len hP_path hy_off hj_le hyj
    have match_leaves : ∀ (M : SimpleGraph (Fin 8)) [DecidableRel M.Adj] (hM : M.IsTree)
        (a1 a2 : ℕ) (hM_spec : ∀ u v : Fin 8, M.Adj u v →
          (u.val + 1 = v.val ∧ v.val ≤ 5) ∨ (v.val + 1 = u.val ∧ u.val ≤ 5) ∨
          (u.val = a1 ∧ v.val = 6) ∨ (v.val = a1 ∧ u.val = 6) ∨
          (u.val = a2 ∧ v.val = 7) ∨ (v.val = a2 ∧ u.val = 7))
        (s : ℕ → Fin 8) (hs_inj : ∀ a b, a ≤ 5 → b ≤ 5 → s a = s b → a = b)
        (hs_adj : ∀ m, m < 5 → T.Adj (s m) (s (m + 1)))
        (p1 p2 : Fin 8) (hp_ne : p1 ≠ p2)
        (hp1_off : ∀ m, m ≤ 5 → s m ≠ p1) (hp2_off : ∀ m, m ≤ 5 → s m ≠ p2)
        (h1 : T.Adj (s a1) p1) (h2 : T.Adj (s a2) p2),
        a1 ≤ 5 → a2 ≤ 5 → Nonempty (T ≃g M) := by
      intro M _ hM a1 a2 hM_spec s hs_inj hs_adj p1 p2 hp_ne hp1_off hp2_off h1 h2 ha1 ha2
      refine mk_k7_iso_from_spine T hT M hM s hs_inj p1 p2 hp_ne hp1_off hp2_off ?_
      intro u v huv
      rcases hM_spec u v huv with ⟨h, hle⟩ | ⟨h, hle⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
      · rw [if_pos (by omega), if_pos (by omega), ← h]; exact hs_adj u.val (by omega)
      · rw [if_pos (by omega), if_pos (by omega), ← h]; exact (hs_adj v.val (by omega)).symm
      · rw [if_pos (by omega), if_neg (by omega), if_pos hv, hu]; exact h1
      · rw [if_neg (by omega), if_pos hu, if_pos (by omega), hv]; exact h1.symm
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), hu]; exact h2
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hv]; exact h2.symm
    have hi_c : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have hj_c : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hi_c with rfl | rfl | rfl | rfl <;> rcases hj_c with rfl | rfl | rfl | rfl
    · exact Or.inl (match_leaves (treeT 1 4 2) (treeT_isTree 1 4 2) 1 1 (by decide)
        sf hsf_inj hsf_adj x y hxy_ne hsf_off_x hsf_off_y hxi hyj (by decide) (by decide))
    · exact Or.inr (Or.inr (Or.inl (match_leaves tree_D5_12 tree_D5_12_isTree 1 2 (by decide)
        sf hsf_inj hsf_adj x y hxy_ne hsf_off_x hsf_off_y hxi hyj (by decide) (by decide))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (match_leaves tree_D5_13 tree_D5_13_isTree 1 3 (by decide)
        sf hsf_inj hsf_adj x y hxy_ne hsf_off_x hsf_off_y hxi hyj (by decide) (by decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (match_leaves tree_D5_14 tree_D5_14_isTree 1 4 (by decide)
        sf hsf_inj hsf_adj x y hxy_ne hsf_off_x hsf_off_y hxi hyj (by decide) (by decide))))))
    · exact Or.inr (Or.inr (Or.inl (match_leaves tree_D5_12 tree_D5_12_isTree 1 2 (by decide)
        sf hsf_inj hsf_adj y x hxy_ne.symm hsf_off_y hsf_off_x hyj hxi (by decide) (by decide))))
    · exact Or.inr (Or.inl (match_leaves (treeT 2 3 2) (treeT_isTree 2 3 2) 2 2 (by decide)
        sf hsf_inj hsf_adj x y hxy_ne hsf_off_x hsf_off_y hxi hyj (by decide) (by decide)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (match_leaves tree_D5_23 tree_D5_23_isTree 2 3 (by decide)
        sf hsf_inj hsf_adj x y hxy_ne hsf_off_x hsf_off_y hxi hyj (by decide) (by decide)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (match_leaves tree_D5_13 tree_D5_13_isTree 1 3 (by decide)
        sr hsr_inj hsr_adj y x hxy_ne.symm hsr_off_y hsr_off_x hyj hxi (by decide) (by decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (match_leaves tree_D5_13 tree_D5_13_isTree 1 3 (by decide)
        sf hsf_inj hsf_adj y x hxy_ne.symm hsf_off_y hsf_off_x hyj hxi (by decide) (by decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (match_leaves tree_D5_23 tree_D5_23_isTree 2 3 (by decide)
        sf hsf_inj hsf_adj y x hxy_ne.symm hsf_off_y hsf_off_x hyj hxi (by decide) (by decide)))))))
    · exact Or.inr (Or.inl (match_leaves (treeT 2 3 2) (treeT_isTree 2 3 2) 2 2 (by decide)
        sr hsr_inj hsr_adj x y hxy_ne hsr_off_x hsr_off_y hxi hyj (by decide) (by decide)))
    · exact Or.inr (Or.inr (Or.inl (match_leaves tree_D5_12 tree_D5_12_isTree 1 2 (by decide)
        sr hsr_inj hsr_adj y x hxy_ne.symm hsr_off_y hsr_off_x hyj hxi (by decide) (by decide))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (match_leaves tree_D5_14 tree_D5_14_isTree 1 4 (by decide)
        sf hsf_inj hsf_adj y x hxy_ne.symm hsf_off_y hsf_off_x hyj hxi (by decide) (by decide))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (match_leaves tree_D5_13 tree_D5_13_isTree 1 3 (by decide)
        sr hsr_inj hsr_adj x y hxy_ne hsr_off_x hsr_off_y hxi hyj (by decide) (by decide)))))
    · exact Or.inr (Or.inr (Or.inl (match_leaves tree_D5_12 tree_D5_12_isTree 1 2 (by decide)
        sr hsr_inj hsr_adj x y hxy_ne hsr_off_x hsr_off_y hxi hyj (by decide) (by decide))))
    · exact Or.inl (match_leaves (treeT 1 4 2) (treeT_isTree 1 4 2) 1 1 (by decide)
        sr hsr_inj hsr_adj x y hxy_ne hsr_off_x hsr_off_y hxi hyj (by decide) (by decide))

/-! ## Section 4: Central-Edge Double-Counting Lemmas (`G[L]` vs `R_1`) -/

/-- Unified sum-of-degrees bound in `G[L]`:
if every vertex `u ∈ L` with `deg_L(u) ≥ d + 1` has all its `L`-neighbors of `L`-degree `1`
(which holds with `d = 2` when `G[L]` is `P_4`-free, and with `d = 3` when `G[L]` is `S_core`-free),
then `∑ u ∈ L_1, deg_L(u) ≤ d * |L_1|` (for `2 ≤ d`). -/
private lemma sum_degL_le_of_no_high_branch {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (d : ℕ) (hd : 2 ≤ d)
    (hbranch : ∀ u ∈ L, d + 1 ≤ (G.neighborFinset u ∩ L).card →
      ∀ x ∈ G.neighborFinset u ∩ L, (G.neighborFinset x ∩ L).card = 1) :
    let L1 := L.filter fun u => 1 ≤ (G.neighborFinset u ∩ L).card
    ∑ u ∈ L1, (G.neighborFinset u ∩ L).card ≤ d * L1.card := by
  intro L1
  let Hbig := L1.filter fun u => d + 1 ≤ (G.neighborFinset u ∩ L).card
  let Hsmall := L1 \ Hbig
  let LeavesBig := Hbig.biUnion fun u => G.neighborFinset u ∩ L
  let Rest := Hsmall \ LeavesBig
  have hL1_sub : L1 ⊆ L := Finset.filter_subset _ _
  have hHbig_sub_L1 : Hbig ⊆ L1 := Finset.filter_subset _ _
  have hLeaves_sub_Hsmall : LeavesBig ⊆ Hsmall := by
    intro x hx
    obtain ⟨u, hu_big, hxu⟩ := Finset.mem_biUnion.mp hx
    have huL : u ∈ L := hL1_sub (hHbig_sub_L1 hu_big)
    have hu_deg : d + 1 ≤ (G.neighborFinset u ∩ L).card := (Finset.mem_filter.mp hu_big).2
    have hx_deg : (G.neighborFinset x ∩ L).card = 1 := hbranch u huL hu_deg x hxu
    have hxL : x ∈ L := (Finset.mem_inter.mp hxu).2
    have hxL1 : x ∈ L1 := Finset.mem_filter.mpr ⟨hxL, by omega⟩
    have hx_not_big : x ∉ Hbig := fun h => by
      have := (Finset.mem_filter.mp h).2; omega
    exact Finset.mem_sdiff.mpr ⟨hxL1, hx_not_big⟩
  have hpair_disj : (Hbig : Set (Fin n)).PairwiseDisjoint (fun u => G.neighborFinset u ∩ L) := by
    intro u1 hu1 u2 hu2 hne
    change Disjoint (G.neighborFinset u1 ∩ L) (G.neighborFinset u2 ∩ L)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hu1_deg : d + 1 ≤ (G.neighborFinset u1 ∩ L).card := (Finset.mem_filter.mp hu1).2
    have hx_deg : (G.neighborFinset x ∩ L).card = 1 :=
      hbranch u1 (hL1_sub (hHbig_sub_L1 hu1)) hu1_deg x hx1
    have hu1_nb : u1 ∈ G.neighborFinset x ∩ L :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u1).mpr ((G.mem_neighborFinset u1 x).mp (Finset.mem_inter.mp hx1).1).symm,
        hL1_sub (hHbig_sub_L1 hu1)⟩
    have hu2_nb : u2 ∈ G.neighborFinset x ∩ L :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u2).mpr ((G.mem_neighborFinset u2 x).mp (Finset.mem_inter.mp hx2).1).symm,
        hL1_sub (hHbig_sub_L1 hu2)⟩
    have h2 : 2 ≤ (G.neighborFinset x ∩ L).card := by
      have hsub : ({u1, u2} : Finset (Fin n)) ⊆ G.neighborFinset x ∩ L := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact hu1_nb
        · rw [Finset.mem_singleton.mp hz2]; exact hu2_nb
      calc 2 = ({u1, u2} : Finset (Fin n)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  have hLeaves_card : LeavesBig.card = ∑ u ∈ Hbig, (G.neighborFinset u ∩ L).card :=
    Finset.card_biUnion hpair_disj
  have hLeaves_sum : ∑ x ∈ LeavesBig, (G.neighborFinset x ∩ L).card = LeavesBig.card := by
    have h1 : ∀ x ∈ LeavesBig, (G.neighborFinset x ∩ L).card = 1 := by
      intro x hx
      obtain ⟨u, hu_big, hxu⟩ := Finset.mem_biUnion.mp hx
      exact hbranch u (hL1_sub (hHbig_sub_L1 hu_big)) (Finset.mem_filter.mp hu_big).2 x hxu
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hRest_sum : ∑ v ∈ Rest, (G.neighborFinset v ∩ L).card ≤ d * Rest.card := by
    have hle : ∀ v ∈ Rest, (G.neighborFinset v ∩ L).card ≤ d := by
      intro v hv
      have hv_sm : v ∈ Hsmall := (Finset.mem_sdiff.mp hv).1
      have hv_L1 : v ∈ L1 := (Finset.mem_sdiff.mp hv_sm).1
      have hv_nb : v ∉ Hbig := (Finset.mem_sdiff.mp hv_sm).2
      by_contra hgt
      exact hv_nb (Finset.mem_filter.mpr ⟨hv_L1, by omega⟩)
    calc ∑ v ∈ Rest, (G.neighborFinset v ∩ L).card ≤ ∑ _v ∈ Rest, d := Finset.sum_le_sum hle
      _ = d * Rest.card := by simp [mul_comm]
  have hpart_small : Hsmall = LeavesBig ∪ Rest := (Finset.union_sdiff_of_subset hLeaves_sub_Hsmall).symm
  have hdisj_small : Disjoint LeavesBig Rest := Finset.disjoint_sdiff
  have hpart_L1 : L1 = Hbig ∪ Hsmall := (Finset.union_sdiff_of_subset hHbig_sub_L1).symm
  have hdisj_L1 : Disjoint Hbig Hsmall := Finset.disjoint_sdiff
  have hcard_L1 : L1.card = Hbig.card + LeavesBig.card + Rest.card := by
    rw [hpart_L1, Finset.card_union_of_disjoint hdisj_L1, hpart_small,
      Finset.card_union_of_disjoint hdisj_small]; omega
  have hsum_L1 : ∑ u ∈ L1, (G.neighborFinset u ∩ L).card =
      (∑ u ∈ Hbig, (G.neighborFinset u ∩ L).card) +
      (∑ x ∈ LeavesBig, (G.neighborFinset x ∩ L).card) +
      (∑ v ∈ Rest, (G.neighborFinset v ∩ L).card) := by
    rw [hpart_L1, Finset.sum_union hdisj_L1, hpart_small, Finset.sum_union hdisj_small, add_assoc]
  rw [hsum_L1, ← hLeaves_card, hLeaves_sum, hcard_L1]
  have hmul : 2 * LeavesBig.card ≤ d * LeavesBig.card := Nat.mul_le_mul_right _ hd
  have hmul2 : d * (Hbig.card + LeavesBig.card + Rest.card) =
      d * Hbig.card + d * LeavesBig.card + d * Rest.card := by ring
  omega

/-- Unified double-counting lemma: if `n ≤ 2 |L|` (`k = 7`, `1 ≤ n`), `1 ≤ d ≤ 6`, `t ≤ 5`,
`(d - 1) * t < (7 - d) * (6 - t)` (satisfied by `(d=2, t=4)` and `(d=3, t=3)`),
and `∑ u ∈ L1, deg_L(u) ≤ d * |L1|`, then there exist `a, u ∈ L` and `w ∈ R` with
`G.Adj a u`, `G.Adj u w`, and `t + 1 ≤ deg_L(w)`. -/
private lemma exists_edge_into_good_R1 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v).card)
    (d t : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 6) (ht : t ≤ 5) (hstrict : (d - 1) * t < (7 - d) * (6 - t))
    (hsumL1 : let L := Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v
      let L1 := L.filter fun u => 1 ≤ (G.neighborFinset u ∩ L).card
      ∑ u ∈ L1, (G.neighborFinset u ∩ L).card ≤ d * L1.card) :
    let L := Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v
    ∃ a u w : Fin n, a ∈ L ∧ u ∈ L ∧ w ∉ L ∧ G.Adj a u ∧ G.Adj u w ∧
      t + 1 ≤ (G.neighborFinset w ∩ L).card := by
  intro L
  change n ≤ 2 * L.card at hS
  let R : Finset (Fin n) := Finset.univ \ L
  let L1 : Finset (Fin n) := L.filter fun u => 1 ≤ (G.neighborFinset u ∩ L).card
  let L0 : Finset (Fin n) := L \ L1
  let R1 : Finset (Fin n) := R.filter fun w => ∃ u ∈ L1, G.Adj u w
  let R0 : Finset (Fin n) := R \ R1
  have hL_pos : 1 ≤ L.card := by omega
  have hR_le_L : R.card ≤ L.card := by
    have hR : R.card = n - L.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hL_part : L1.card + L0.card = L.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hR_part : R1.card + R0.card = R.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hex_w : ∃ w ∈ R1, t + 1 ≤ (G.neighborFinset w ∩ L).card := by
    by_contra hnone
    push Not at hnone
    let E1 := (L1 ×ˢ R1).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
    let E01 := (L0 ×ˢ R1).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
    let E00 := (L0 ×ˢ R0).filter fun p : Fin n × Fin n => G.Adj p.1 p.2
    have hE1_lo : (7 - d) * L1.card ≤ E1.card := by
      have hbi : ∑ u ∈ L1, (R1.filter fun w => G.Adj u w).card = E1.card := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      have hdeg_sum : ∑ u ∈ L1, ((G.neighborFinset u ∩ L).card + (R1.filter fun w => G.Adj u w).card) ≥ 7 * L1.card := by
        have hpt : ∀ u ∈ L1, 7 ≤ (G.neighborFinset u ∩ L).card + (R1.filter fun w => G.Adj u w).card := by
          intro u hu
          have huL : u ∈ L := (Finset.mem_filter.mp hu).1
          have hdeg : 7 ≤ G.degree u := (Finset.mem_filter.mp huL).2
          have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset u) L
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
          have hsub : G.neighborFinset u \ L ⊆ R1.filter fun w => G.Adj u w := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hnb, hwL⟩
            have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hnb
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwL⟩, u, hu, huw⟩, huw⟩
          have hle := Finset.card_le_card hsub
          omega
        calc 7 * L1.card = ∑ _u ∈ L1, 7 := by simp [mul_comm]
          _ ≤ ∑ u ∈ L1, ((G.neighborFinset u ∩ L).card + (R1.filter fun w => G.Adj u w).card) :=
              Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, hbi] at hdeg_sum
      have hmul : (7 - d) * L1.card + d * L1.card = 7 * L1.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      change ∑ u ∈ L1, (G.neighborFinset u ∩ L).card ≤ d * L1.card at hsumL1
      omega
    have hE0_lo : 7 * L0.card ≤ E01.card + E00.card := by
      have hbi01 : ∑ u ∈ L0, (R1.filter fun w => G.Adj u w).card = E01.card := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      have hbi00 : ∑ u ∈ L0, (R0.filter fun w => G.Adj u w).card = E00.card := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      rw [← hbi01, ← hbi00, ← Finset.sum_add_distrib]
      have hpt : ∀ u ∈ L0, 7 ≤ (R1.filter fun w => G.Adj u w).card + (R0.filter fun w => G.Adj u w).card := by
        intro u hu
        have huL : u ∈ L := (Finset.mem_sdiff.mp hu).1
        have hu_notL1 : u ∉ L1 := (Finset.mem_sdiff.mp hu).2
        have hu_degL0 : (G.neighborFinset u ∩ L).card = 0 := by
          by_contra hne; exact hu_notL1 (Finset.mem_filter.mpr ⟨huL, by omega⟩)
        have hdeg : 7 ≤ G.degree u := (Finset.mem_filter.mp huL).2
        have hsub : G.neighborFinset u ⊆ (R1.filter fun w => G.Adj u w) ∪ (R0.filter fun w => G.Adj u w) := by
          intro w hw
          have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
          have hw_notL : w ∉ L := fun hwL => by
            have hmem : w ∈ G.neighborFinset u ∩ L := Finset.mem_inter.mpr ⟨hw, hwL⟩
            have hpos := Finset.card_pos.mpr ⟨w, hmem⟩; omega
          by_cases hwR1 : w ∈ R1
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwR1, huw⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notL⟩, hwR1⟩, huw⟩)
        have hdisj : Disjoint (R1.filter fun w => G.Adj u w) (R0.filter fun w => G.Adj u w) :=
          Finset.disjoint_filter_filter Finset.disjoint_sdiff
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hle
        omega
      calc 7 * L0.card = ∑ _u ∈ L0, 7 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hpt
    have hR1_hi : E1.card + E01.card ≤ t * R1.card := by
      have hbi1 : ∑ w ∈ R1, (L1.filter fun u => G.Adj u w).card = E1.card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        exact Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
      have hbi01 : ∑ w ∈ R1, (L0.filter fun u => G.Adj u w).card = E01.card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        exact Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
      rw [← hbi1, ← hbi01, ← Finset.sum_add_distrib]
      have hpt : ∀ w ∈ R1, (L1.filter fun u => G.Adj u w).card + (L0.filter fun u => G.Adj u w).card ≤ t := by
        intro w hw
        have hlt := hnone w hw
        have hdisj : Disjoint (L1.filter fun u => G.Adj u w) (L0.filter fun u => G.Adj u w) :=
          Finset.disjoint_filter_filter Finset.disjoint_sdiff
        have hsub : (L1.filter fun u => G.Adj u w) ∪ (L0.filter fun u => G.Adj u w) ⊆
            G.neighborFinset w ∩ L := by
          intro u hu
          rcases Finset.mem_union.mp hu with h | h
          · rcases Finset.mem_filter.mp h with ⟨huL1, huw⟩
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, (Finset.mem_filter.mp huL1).1⟩
          · rcases Finset.mem_filter.mp h with ⟨huL0, huw⟩
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, (Finset.mem_sdiff.mp huL0).1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        omega
      calc _ ≤ ∑ _w ∈ R1, t := Finset.sum_le_sum hpt
        _ = t * R1.card := by simp [mul_comm]
    have hR0_hi : E00.card ≤ 6 * R0.card := by
      have hbi00 : ∑ w ∈ R0, (L0.filter fun u => G.Adj u w).card = E00.card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        exact Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
      rw [← hbi00]
      have hpt : ∀ w ∈ R0, (L0.filter fun u => G.Adj u w).card ≤ 6 := by
        intro w hw
        have hwR : w ∈ R := (Finset.mem_sdiff.mp hw).1
        have hw_notL : w ∉ L := (Finset.mem_sdiff.mp hwR).2
        have hw_deg : G.degree w ≤ 6 := by
          by_contra hge; exact hw_notL (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
        have hsub : L0.filter (fun u => G.Adj u w) ⊆ G.neighborFinset w := fun u hu =>
          (G.mem_neighborFinset w u).mpr (Finset.mem_filter.mp hu).2.symm
        have hle := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        omega
      calc _ ≤ ∑ _w ∈ R0, 6 := Finset.sum_le_sum hpt
        _ = 6 * R0.card := by simp [mul_comm]
    have hcomb : (7 - d) * L1.card + 7 * L0.card ≤ t * R1.card + 6 * R0.card := by omega
    have h1 : (7 - d) * L1.card ≤ t * R1.card := by omega
    have h6R0 : 6 * R0.card + 6 * R1.card ≤ 6 * L1.card + 6 * L0.card := by omega
    have h2 : L0.card + (6 - t) * R1.card ≤ (d - 1) * L1.card := by
      have hdt : t * R1.card + (6 - t) * R1.card = 6 * R1.card := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
      have hd1_eq : (7 - d) * L1.card + (d - 1) * L1.card = 6 * L1.card := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have hmul1 : (7 - d) * (6 - t) * R1.card ≤ (7 - d) * ((d - 1) * L1.card) := by
      have : (6 - t) * R1.card ≤ (d - 1) * L1.card := by omega
      calc (7 - d) * (6 - t) * R1.card = (7 - d) * ((6 - t) * R1.card) := by ring
        _ ≤ (7 - d) * ((d - 1) * L1.card) := Nat.mul_le_mul_left _ this
    have hmul2 : (7 - d) * ((d - 1) * L1.card) ≤ (d - 1) * (t * R1.card) := by
      calc (7 - d) * ((d - 1) * L1.card) = (d - 1) * ((7 - d) * L1.card) := by ring
        _ ≤ (d - 1) * (t * R1.card) := Nat.mul_le_mul_left _ h1
    have hR1_zero : R1.card = 0 := by
      by_contra hne
      have hpos : 0 < R1.card := Nat.pos_of_ne_zero hne
      have hlt_prod : (d - 1) * t * R1.card < (7 - d) * (6 - t) * R1.card :=
        Nat.mul_lt_mul_of_pos_right hstrict hpos
      have : (d - 1) * (t * R1.card) = (d - 1) * t * R1.card := by ring
      omega
    have hL1_zero : L1.card = 0 := by
      rw [hR1_zero, mul_zero] at h1
      exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h1)).resolve_left (by omega)
    rw [hR1_zero, hL1_zero] at h2
    omega
  rcases hex_w with ⟨w, hwR1, hw_degL⟩
  rcases Finset.mem_filter.mp hwR1 with ⟨hwR, u, huL1, huw⟩
  have hw_notL : w ∉ L := (Finset.mem_sdiff.mp hwR).2
  have huL : u ∈ L := (Finset.mem_filter.mp huL1).1
  have hu_pos : 0 < (G.neighborFinset u ∩ L).card := (Finset.mem_filter.mp huL1).2
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hu_pos
  rcases Finset.mem_inter.mp ha with ⟨hau, haL⟩
  exact ⟨a, u, w, haL, huL, hw_notL, ((G.mem_neighborFinset u a).mp hau).symm, huw, hw_degL⟩

/-- **Dichotomy 1 (for all four two-attachment diameter-5 caterpillars):**
Either `G[L]` contains a 4-vertex path `a — u — v — b`, OR there exist `a, u ∈ L` and `w ∉ L`
with `a — u — w` and `deg_L(w) ≥ 5`. -/
theorem exists_P4_in_L_or_good_R1 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v).card) :
    let L := Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v
    (∃ a u v b : Fin n, a ∈ L ∧ u ∈ L ∧ v ∈ L ∧ b ∈ L ∧
      a ≠ u ∧ a ≠ v ∧ a ≠ b ∧ u ≠ v ∧ u ≠ b ∧ v ≠ b ∧
      G.Adj a u ∧ G.Adj u v ∧ G.Adj v b) ∨
    (∃ a u w : Fin n, a ∈ L ∧ u ∈ L ∧ w ∉ L ∧ G.Adj a u ∧ G.Adj u w ∧
      5 ≤ (G.neighborFinset w ∩ L).card) := by
  intro L
  by_cases hP4 : ∃ a u v b : Fin n, a ∈ L ∧ u ∈ L ∧ v ∈ L ∧ b ∈ L ∧
      a ≠ u ∧ a ≠ v ∧ a ≠ b ∧ u ≠ v ∧ u ≠ b ∧ v ≠ b ∧
      G.Adj a u ∧ G.Adj u v ∧ G.Adj v b
  · exact Or.inl hP4
  · right
    have hbranch : ∀ u ∈ L, 3 ≤ (G.neighborFinset u ∩ L).card →
        ∀ x ∈ G.neighborFinset u ∩ L, (G.neighborFinset x ∩ L).card = 1 := by
      intro u huL hu_deg x hx
      rcases Finset.mem_inter.mp hx with ⟨hux, hxL⟩
      have hadj_ux : G.Adj u x := (G.mem_neighborFinset u x).mp hux
      have hu_in_x : u ∈ G.neighborFinset x ∩ L :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr hadj_ux.symm, huL⟩
      have hge1 : 1 ≤ (G.neighborFinset x ∩ L).card := Finset.card_pos.mpr ⟨u, hu_in_x⟩
      by_contra hne1
      have her_pos : 0 < ((G.neighborFinset x ∩ L).erase u).card := by
        rw [Finset.card_erase_of_mem hu_in_x]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp her_pos
      rcases Finset.mem_erase.mp hy with ⟨hy_ne_u, hy_nb⟩
      rcases Finset.mem_inter.mp hy_nb with ⟨hxy, hyL⟩
      have hadj_xy : G.Adj x y := (G.mem_neighborFinset x y).mp hxy
      have hz_pos : 0 < ((G.neighborFinset u ∩ L) \ {x, y}).card := by
        have hle : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset u ∩ L) {x, y}
        have hi : ((G.neighborFinset u ∩ L) ∩ {x, y}).card ≤ ({x, y} : Finset (Fin n)).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hz_pos
      rcases Finset.mem_sdiff.mp hz with ⟨hz_nb, hz_not⟩
      rcases Finset.mem_inter.mp hz_nb with ⟨huz, hzL⟩
      have hadj_zu : G.Adj z u := ((G.mem_neighborFinset u z).mp huz).symm
      have hz_ne_x : z ≠ x := fun h => hz_not (by simp [h])
      have hz_ne_y : z ≠ y := fun h => hz_not (by simp [h])
      exact hP4 ⟨z, u, x, y, hzL, huL, hxL, hyL,
        G.ne_of_adj hadj_zu, hz_ne_x, hz_ne_y, G.ne_of_adj hadj_ux, hy_ne_u.symm, G.ne_of_adj hadj_xy,
        hadj_zu, hadj_ux, hadj_xy⟩
    have hsum := sum_degL_le_of_no_high_branch G L 2 (by decide) hbranch
    exact exists_edge_into_good_R1 hn G hS 2 4 (by decide) (by decide) (by decide) (by decide) hsum

/-- **Dichotomy 2 (for the non-caterpillar spider `S_{3,2,2}`):**
Either `G[L]` contains `S_core` (5 distinct vertices `u, a, c, v, b ∈ L` with `u—a, u—c, u—v, v—b`),
OR there exist `a, u ∈ L` and `w ∉ L` with `a — u — w` and `deg_L(w) ≥ 4`. -/
theorem exists_Score_in_L_or_good_R1 {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v).card) :
    let L := Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v
    (∃ u a c v b : Fin n, u ∈ L ∧ a ∈ L ∧ c ∈ L ∧ v ∈ L ∧ b ∈ L ∧
      u ≠ a ∧ u ≠ c ∧ u ≠ v ∧ u ≠ b ∧ a ≠ c ∧ a ≠ v ∧ a ≠ b ∧ c ≠ v ∧ c ≠ b ∧ v ≠ b ∧
      G.Adj u a ∧ G.Adj u c ∧ G.Adj u v ∧ G.Adj v b) ∨
    (∃ a u w : Fin n, a ∈ L ∧ u ∈ L ∧ w ∉ L ∧ G.Adj a u ∧ G.Adj u w ∧
      4 ≤ (G.neighborFinset w ∩ L).card) := by
  intro L
  by_cases hSc : ∃ u a c v b : Fin n, u ∈ L ∧ a ∈ L ∧ c ∈ L ∧ v ∈ L ∧ b ∈ L ∧
      u ≠ a ∧ u ≠ c ∧ u ≠ v ∧ u ≠ b ∧ a ≠ c ∧ a ≠ v ∧ a ≠ b ∧ c ≠ v ∧ c ≠ b ∧ v ≠ b ∧
      G.Adj u a ∧ G.Adj u c ∧ G.Adj u v ∧ G.Adj v b
  · exact Or.inl hSc
  · right
    have hbranch : ∀ u ∈ L, 4 ≤ (G.neighborFinset u ∩ L).card →
        ∀ x ∈ G.neighborFinset u ∩ L, (G.neighborFinset x ∩ L).card = 1 := by
      intro u huL hu_deg x hx
      rcases Finset.mem_inter.mp hx with ⟨hux, hxL⟩
      have hadj_ux : G.Adj u x := (G.mem_neighborFinset u x).mp hux
      have hu_in_x : u ∈ G.neighborFinset x ∩ L :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr hadj_ux.symm, huL⟩
      have hge1 : 1 ≤ (G.neighborFinset x ∩ L).card := Finset.card_pos.mpr ⟨u, hu_in_x⟩
      by_contra hne1
      have her_pos : 0 < ((G.neighborFinset x ∩ L).erase u).card := by
        rw [Finset.card_erase_of_mem hu_in_x]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp her_pos
      rcases Finset.mem_erase.mp hy with ⟨hy_ne_u, hy_nb⟩
      rcases Finset.mem_inter.mp hy_nb with ⟨hxy, hyL⟩
      have hadj_xy : G.Adj x y := (G.mem_neighborFinset x y).mp hxy
      let rem := (G.neighborFinset u ∩ L) \ {x, y}
      have hrem2 : 2 ≤ rem.card := by
        have hle : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset u ∩ L) {x, y}
        have hi : ((G.neighborFinset u ∩ L) ∩ {x, y}).card ≤ ({x, y} : Finset (Fin n)).card :=
          Finset.card_le_card Finset.inter_subset_right
        change rem.card + ((G.neighborFinset u ∩ L) ∩ {x, y}).card = (G.neighborFinset u ∩ L).card at hs
        omega
      obtain ⟨a, ha_rem, c, hc_rem, hac⟩ := Finset.one_lt_card.mp (by omega : 1 < rem.card)
      rcases Finset.mem_sdiff.mp ha_rem with ⟨ha_nb, ha_not⟩
      rcases Finset.mem_sdiff.mp hc_rem with ⟨hc_nb, hc_not⟩
      rcases Finset.mem_inter.mp ha_nb with ⟨hua, haL⟩
      rcases Finset.mem_inter.mp hc_nb with ⟨huc, hcL⟩
      have hadj_ua : G.Adj u a := (G.mem_neighborFinset u a).mp hua
      have hadj_uc : G.Adj u c := (G.mem_neighborFinset u c).mp huc
      exact hSc ⟨u, a, c, x, y, huL, haL, hcL, hxL, hyL,
        G.ne_of_adj hadj_ua, G.ne_of_adj hadj_uc, G.ne_of_adj hadj_ux, hy_ne_u.symm,
        hac, fun h => ha_not (by simp [h]), fun h => ha_not (by simp [h]),
        fun h => hc_not (by simp [h]), fun h => hc_not (by simp [h]), G.ne_of_adj hadj_xy,
        hadj_ua, hadj_uc, hadj_ux, hadj_xy⟩
    have hsum := sum_degL_le_of_no_high_branch G L 3 (by decide) hbranch
    exact exists_edge_into_good_R1 hn G hS 3 3 (by decide) (by decide) (by decide) (by decide) hsum

/-! ## Section 5: Collision-Free Greedy Leaf Attachment & All 5 Uncovered `k = 7` Embeddings -/

/-- Pick a fresh neighbor of `p` in `G` avoiding a finite forbidden list `used` of length `≤ 7`,
provided `7 ≤ G.degree p` and `p ∈ used`. -/
private lemma exists_fresh_neighbor_list {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n) (hp_deg : 7 ≤ G.degree p) (used : List (Fin n))
    (hp_used : p ∈ used) (hused : used.length ≤ 7) :
    ∃ z : Fin n, G.Adj p z ∧ z ∉ used := by
  let U : Finset (Fin n) := used.toFinset
  have hU_card : U.card ≤ 7 := (List.toFinset_card_le used).trans hused
  have hp_U : p ∈ U := List.mem_toFinset.mpr hp_used
  have hp_not_nb : p ∉ G.neighborFinset p := by
    rw [mem_neighborFinset]; exact G.loopless.irrefl p
  have hinter_le : (G.neighborFinset p ∩ U).card ≤ 6 := by
    have hsub : G.neighborFinset p ∩ U ⊆ U.erase p := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => hp_not_nb (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp_U] at hle
    omega
  have hpos : 0 < (G.neighborFinset p \ U).card := by
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset p) U
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_sdiff.mp hz with ⟨hnb, hnot⟩
  exact ⟨z, (G.mem_neighborFinset p z).mp hnb, fun hm => hnot (List.mem_toFinset.mpr hm)⟩

/-- Package an 8-element `Nodup` list `l` (whose elements are `f 0 .. f 7`) into `Nonempty (M.Copy G)`
for any `parentTree` on `Fin 8` by checking only the 7 parent-child edges! -/
private lemma copy_of_parentTree_list {n : ℕ} {G : SimpleGraph (Fin n)}
    (par : Fin 8 → Fin 8) (h0 : par 0 = 0) (hlt : ∀ i : Fin 8, i ≠ 0 → (par i).val < i.val)
    (l : List (Fin n)) (hlen : l.length = 8) (hnd : l.Nodup)
    (hpar : ∀ i : Fin 8, i ≠ 0 → G.Adj (l[(par i).val]'(by omega)) (l[i.val]'(by omega))) :
    Nonempty ((parentTree par h0 hlt).Copy G) := by
  let f : Fin 8 → Fin n := fun i => l[i.val]'(by omega)
  have hf_inj : Function.Injective f := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  have hf_adj : ∀ {a b : Fin 8}, (parentTree par h0 hlt).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · exact (hpar a ha).symm
    · exact hpar b hb
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

/-- Extract 2 distinct vertices from `(G.neighborFinset w ∩ L) \ {a, u}` when `deg_L(w) ≥ 4`. -/
private lemma pick_two_from_NL {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (a u w : Fin n) (hw : 4 ≤ (G.neighborFinset w ∩ L).card) :
    ∃ x y : Fin n, x ∈ L ∧ y ∈ L ∧ x ≠ y ∧ x ≠ a ∧ x ≠ u ∧ y ≠ a ∧ y ≠ u ∧
      G.Adj w x ∧ G.Adj w y := by
  let rem := (G.neighborFinset w ∩ L) \ {a, u}
  have hrem2 : 2 ≤ rem.card := by
    have hle : ({a, u} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset w ∩ L) {a, u}
    have hi : ((G.neighborFinset w ∩ L) ∩ {a, u}).card ≤ ({a, u} : Finset (Fin n)).card :=
      Finset.card_le_card Finset.inter_subset_right
    change rem.card + ((G.neighborFinset w ∩ L) ∩ {a, u}).card = (G.neighborFinset w ∩ L).card at hs
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < rem.card)
  rcases Finset.mem_sdiff.mp hx with ⟨hx_nb, hx_not⟩
  rcases Finset.mem_sdiff.mp hy with ⟨hy_nb, hy_not⟩
  rcases Finset.mem_inter.mp hx_nb with ⟨hwx, hxL⟩
  rcases Finset.mem_inter.mp hy_nb with ⟨hwy, hyL⟩
  exact ⟨x, y, hxL, hyL, hxy,
    fun h => hx_not (by simp [h]), fun h => hx_not (by simp [h]),
    fun h => hy_not (by simp [h]), fun h => hy_not (by simp [h]),
    (G.mem_neighborFinset w x).mp hwx, (G.mem_neighborFinset w y).mp hwy⟩

private lemma extend_backbone_to_D5_12 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v1 v2 v3 v4 : Fin n) (hnd4 : ([v1, v2, v3, v4] : List (Fin n)).Nodup)
    (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (d1 : 7 ≤ G.degree v1) (d2 : 7 ≤ G.degree v2) (d4 : 7 ≤ G.degree v4) :
    Nonempty (tree_D5_12.Copy G) := by
  obtain ⟨v0, e10, hv0⟩ := exists_fresh_neighbor_list G v1 d1 [v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v5, e45, hv5⟩ := exists_fresh_neighbor_list G v4 d4 [v0, v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v6, e16, hv6⟩ := exists_fresh_neighbor_list G v1 d1 [v5, v0, v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v7, e27, hv7⟩ := exists_fresh_neighbor_list G v2 d2 [v6, v5, v0, v1, v2, v3, v4] (by simp) (by simp)
  have hnd_perm : ([v7, v6, v5, v0, v1, v2, v3, v4] : List (Fin n)).Nodup :=
    List.nodup_cons.mpr ⟨hv7, List.nodup_cons.mpr ⟨hv6, List.nodup_cons.mpr ⟨hv5, List.nodup_cons.mpr ⟨hv0, hnd4⟩⟩⟩⟩
  have hnd8 : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n)).Nodup := by
    refine (List.Perm.nodup_iff ?_).mp hnd_perm
    exact List.perm_ext_iff_of_nodup hnd_perm (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_perm ⊢
      tauto) |>.mpr (by intro z; simp; tauto)
  unfold tree_D5_12
  refine copy_of_parentTree_list par_D5_12 _ _ [v0, v1, v2, v3, v4, v5, v6, v7] rfl hnd8 ?_
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact e10.symm
  · exact e12
  · exact e23
  · exact e34
  · exact e45
  · exact e16
  · exact e27

private lemma extend_backbone_to_D5_14 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v1 v2 v3 v4 : Fin n) (hnd4 : ([v1, v2, v3, v4] : List (Fin n)).Nodup)
    (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (d1 : 7 ≤ G.degree v1) (d4 : 7 ≤ G.degree v4) :
    Nonempty (tree_D5_14.Copy G) := by
  obtain ⟨v0, e10, hv0⟩ := exists_fresh_neighbor_list G v1 d1 [v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v5, e45, hv5⟩ := exists_fresh_neighbor_list G v4 d4 [v0, v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v6, e16, hv6⟩ := exists_fresh_neighbor_list G v1 d1 [v5, v0, v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v7, e47, hv7⟩ := exists_fresh_neighbor_list G v4 d4 [v6, v5, v0, v1, v2, v3, v4] (by simp) (by simp)
  have hnd_perm : ([v7, v6, v5, v0, v1, v2, v3, v4] : List (Fin n)).Nodup :=
    List.nodup_cons.mpr ⟨hv7, List.nodup_cons.mpr ⟨hv6, List.nodup_cons.mpr ⟨hv5, List.nodup_cons.mpr ⟨hv0, hnd4⟩⟩⟩⟩
  have hnd8 : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n)).Nodup := by
    have hperm : [v7, v6, v5, v0, v1, v2, v3, v4].Perm [v0, v1, v2, v3, v4, v5, v6, v7] := by
      have h1 : ([v7, v6, v5] ++ [v0, v1, v2, v3, v4]).Perm ([v0, v1, v2, v3, v4] ++ [v7, v6, v5]) :=
        List.perm_append_comm
      have h2 : ([v7, v6, v5] : List (Fin n)).Perm [v5, v6, v7] := by
        simpa using List.reverse_perm [v5, v6, v7]
      exact h1.trans (List.Perm.append_left _ h2)
    exact (hperm.nodup_iff).mp hnd_perm
  unfold tree_D5_14
  refine copy_of_parentTree_list par_D5_14 _ _ [v0, v1, v2, v3, v4, v5, v6, v7] rfl hnd8 ?_
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact e10.symm
  · exact e12
  · exact e23
  · exact e34
  · exact e45
  · exact e16
  · exact e47

private lemma extend_backbone_to_D5_13 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v1 v2 v3 v4 v7 : Fin n) (hnd5 : ([v7, v1, v2, v3, v4] : List (Fin n)).Nodup)
    (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4) (e37 : G.Adj v3 v7)
    (d1 : 7 ≤ G.degree v1) (d4 : 7 ≤ G.degree v4) :
    Nonempty (tree_D5_13.Copy G) := by
  obtain ⟨v0, e10, hv0⟩ := exists_fresh_neighbor_list G v1 d1 [v7, v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v5, e45, hv5⟩ := exists_fresh_neighbor_list G v4 d4 [v0, v7, v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v6, e16, hv6⟩ := exists_fresh_neighbor_list G v1 d1 [v5, v0, v7, v1, v2, v3, v4] (by simp) (by simp)
  have hnd_perm : ([v6, v5, v0, v7, v1, v2, v3, v4] : List (Fin n)).Nodup :=
    List.nodup_cons.mpr ⟨hv6, List.nodup_cons.mpr ⟨hv5, List.nodup_cons.mpr ⟨hv0, hnd5⟩⟩⟩
  have hnd8 : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n)).Nodup := by
    have hperm : [v6, v5, v0, v7, v1, v2, v3, v4].Perm [v0, v1, v2, v3, v4, v5, v6, v7] := by
      have h1 : ([v6, v5] ++ [v0, v7, v1, v2, v3, v4]).Perm ([v0, v7, v1, v2, v3, v4] ++ [v6, v5]) :=
        List.perm_append_comm
      have h2 : ([v0] ++ ([v7] ++ [v1, v2, v3, v4, v6, v5])).Perm
                ([v0] ++ ([v1, v2, v3, v4, v6, v5] ++ [v7])) :=
        List.Perm.append_left [v0] List.perm_append_comm
      have h3 : ([v0, v1, v2, v3, v4] ++ [v6, v5, v7]).Perm ([v0, v1, v2, v3, v4] ++ [v5, v6, v7]) :=
        List.Perm.append_left _ (List.Perm.swap v5 v6 [v7])
      exact h1.trans (h2.trans h3)
    exact (hperm.nodup_iff).mp hnd_perm
  unfold tree_D5_13
  refine copy_of_parentTree_list par_D5_13 _ _ [v0, v1, v2, v3, v4, v5, v6, v7] rfl hnd8 ?_
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact e10.symm
  · exact e12
  · exact e23
  · exact e34
  · exact e45
  · exact e16
  · exact e37

private lemma extend_backbone_to_D5_23 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v1 v2 v3 v4 v7 : Fin n) (hnd5 : ([v7, v1, v2, v3, v4] : List (Fin n)).Nodup)
    (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4) (e37 : G.Adj v3 v7)
    (d1 : 7 ≤ G.degree v1) (d2 : 7 ≤ G.degree v2) (d4 : 7 ≤ G.degree v4) :
    Nonempty (tree_D5_23.Copy G) := by
  obtain ⟨v0, e10, hv0⟩ := exists_fresh_neighbor_list G v1 d1 [v7, v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v5, e45, hv5⟩ := exists_fresh_neighbor_list G v4 d4 [v0, v7, v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v6, e26, hv6⟩ := exists_fresh_neighbor_list G v2 d2 [v5, v0, v7, v1, v2, v3, v4] (by simp) (by simp)
  have hnd_perm : ([v6, v5, v0, v7, v1, v2, v3, v4] : List (Fin n)).Nodup :=
    List.nodup_cons.mpr ⟨hv6, List.nodup_cons.mpr ⟨hv5, List.nodup_cons.mpr ⟨hv0, hnd5⟩⟩⟩
  have hnd8 : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n)).Nodup := by
    have hperm : [v6, v5, v0, v7, v1, v2, v3, v4].Perm [v0, v1, v2, v3, v4, v5, v6, v7] := by
      have h1 : ([v6, v5] ++ [v0, v7, v1, v2, v3, v4]).Perm ([v0, v7, v1, v2, v3, v4] ++ [v6, v5]) :=
        List.perm_append_comm
      have h2 : ([v0] ++ ([v7] ++ [v1, v2, v3, v4, v6, v5])).Perm
                ([v0] ++ ([v1, v2, v3, v4, v6, v5] ++ [v7])) :=
        List.Perm.append_left [v0] List.perm_append_comm
      have h3 : ([v0, v1, v2, v3, v4] ++ [v6, v5, v7]).Perm ([v0, v1, v2, v3, v4] ++ [v5, v6, v7]) :=
        List.Perm.append_left _ (List.Perm.swap v5 v6 [v7])
      exact h1.trans (h2.trans h3)
    exact (hperm.nodup_iff).mp hnd_perm
  unfold tree_D5_23
  refine copy_of_parentTree_list par_D5_23 _ _ [v0, v1, v2, v3, v4, v5, v6, v7] rfl hnd8 ?_
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact e10.symm
  · exact e12
  · exact e23
  · exact e34
  · exact e45
  · exact e26
  · exact e37

private lemma extend_core_to_S322 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v1 v2 v3 v4 v6 : Fin n) (hnd5 : ([v6, v1, v2, v3, v4] : List (Fin n)).Nodup)
    (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4) (e26 : G.Adj v2 v6)
    (d1 : 7 ≤ G.degree v1) (d4 : 7 ≤ G.degree v4) (d6 : 7 ≤ G.degree v6) :
    Nonempty (tree_S322.Copy G) := by
  obtain ⟨v0, e10, hv0⟩ := exists_fresh_neighbor_list G v1 d1 [v6, v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v5, e45, hv5⟩ := exists_fresh_neighbor_list G v4 d4 [v0, v6, v1, v2, v3, v4] (by simp) (by simp)
  obtain ⟨v7, e67, hv7⟩ := exists_fresh_neighbor_list G v6 d6 [v5, v0, v6, v1, v2, v3, v4] (by simp) (by simp)
  have hnd_perm : ([v7, v5, v0, v6, v1, v2, v3, v4] : List (Fin n)).Nodup :=
    List.nodup_cons.mpr ⟨hv7, List.nodup_cons.mpr ⟨hv5, List.nodup_cons.mpr ⟨hv0, hnd5⟩⟩⟩
  have hnd8 : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n)).Nodup := by
    have hperm : [v7, v5, v0, v6, v1, v2, v3, v4].Perm [v0, v1, v2, v3, v4, v5, v6, v7] := by
      have h1 : ([v7, v5] ++ [v0, v6, v1, v2, v3, v4]).Perm ([v0, v6, v1, v2, v3, v4] ++ [v7, v5]) :=
        List.perm_append_comm
      have h2 : ([v0] ++ ([v6] ++ [v1, v2, v3, v4, v7, v5])).Perm
                ([v0] ++ ([v1, v2, v3, v4, v7, v5] ++ [v6])) :=
        List.Perm.append_left [v0] List.perm_append_comm
      have h3 : ([v0, v1, v2, v3, v4] ++ [v7, v5, v6]).Perm ([v0, v1, v2, v3, v4] ++ [v5, v6, v7]) := by
        refine List.Perm.append_left _ ?_
        exact (List.Perm.swap v5 v7 [v6]).trans (List.Perm.cons v5 (List.Perm.swap v6 v7 []))
      exact h1.trans (h2.trans h3)
    exact (hperm.nodup_iff).mp hnd_perm
  unfold tree_S322
  refine copy_of_parentTree_list par_S322 _ _ [v0, v1, v2, v3, v4, v5, v6, v7] rfl hnd8 ?_
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact e10.symm
  · exact e12
  · exact e23
  · exact e34
  · exact e45
  · exact e26
  · exact e67

/-- **Main Embedding 1 (`embed_D5_12`)**: unconditional for all `n ≥ 1` and all LKS graphs (`k = 7`). -/
theorem embed_D5_12 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v).card) :
    Nonempty (tree_D5_12.Copy G) := by
  rcases exists_P4_in_L_or_good_R1 hn G hS with
    ⟨a, u, v, b, ha, hu, _, hb, hau, hav, hab, huv, hub, hvb, eau, euv, evb⟩ |
    ⟨a, u, w, ha, hu, hw_notL, eau, euw, hw_deg⟩
  · have hnd4 : ([a, u, v, b] : List (Fin n)).Nodup := by simp [hau, hav, hab, huv, hub, hvb]
    exact extend_backbone_to_D5_12 G a u v b hnd4 eau euv evb
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hb).2
  · obtain ⟨b, _, hbL, _, _, hba, hbu, _, _, ewb, _⟩ := pick_two_from_NL G _ a u w (Nat.le_of_succ_le hw_deg)
    have hau : a ≠ u := G.ne_of_adj eau
    have haw : a ≠ w := fun h => hw_notL (h ▸ ha)
    have huw : u ≠ w := G.ne_of_adj euw
    have hwb : w ≠ b := G.ne_of_adj ewb
    have hnd4 : ([a, u, w, b] : List (Fin n)).Nodup := by simp [hau, haw, hba.symm, huw, hbu.symm, hwb]
    exact extend_backbone_to_D5_12 G a u w b hnd4 eau euw ewb
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hbL).2

/-- **Main Embedding 2 (`embed_D5_14`)**: unconditional for all `n ≥ 1` and all LKS graphs (`k = 7`). -/
theorem embed_D5_14 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v).card) :
    Nonempty (tree_D5_14.Copy G) := by
  rcases exists_P4_in_L_or_good_R1 hn G hS with
    ⟨a, u, v, b, ha, _, _, hb, hau, hav, hab, huv, hub, hvb, eau, euv, evb⟩ |
    ⟨a, u, w, ha, hu, hw_notL, eau, euw, hw_deg⟩
  · have hnd4 : ([a, u, v, b] : List (Fin n)).Nodup := by simp [hau, hav, hab, huv, hub, hvb]
    exact extend_backbone_to_D5_14 G a u v b hnd4 eau euv evb
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  · obtain ⟨b, _, hbL, _, _, hba, hbu, _, _, ewb, _⟩ := pick_two_from_NL G _ a u w (Nat.le_of_succ_le hw_deg)
    have hau : a ≠ u := G.ne_of_adj eau
    have haw : a ≠ w := fun h => hw_notL (h ▸ ha)
    have huw : u ≠ w := G.ne_of_adj euw
    have hwb : w ≠ b := G.ne_of_adj ewb
    have hnd4 : ([a, u, w, b] : List (Fin n)).Nodup := by simp [hau, haw, hba.symm, huw, hbu.symm, hwb]
    exact extend_backbone_to_D5_14 G a u w b hnd4 eau euw ewb
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hbL).2

/-- **Main Embedding 3 (`embed_D5_13`)**: unconditional for all `n ≥ 1` and all LKS graphs (`k = 7`). -/
theorem embed_D5_13 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v).card) :
    Nonempty (tree_D5_13.Copy G) := by
  rcases exists_P4_in_L_or_good_R1 hn G hS with
    ⟨a, u, v, b, ha, _, hv, hb, hau, hav, hab, huv, hub, hvb, eau, euv, evb⟩ |
    ⟨a, u, w, ha, hu, hw_notL, eau, euw, hw_deg⟩
  · obtain ⟨c, evc, hc⟩ := exists_fresh_neighbor_list G v (Finset.mem_filter.mp hv).2 [a, u, v, b] (by simp) (by simp)
    have hnd5 : ([c, a, u, v, b] : List (Fin n)).Nodup :=
      List.nodup_cons.mpr ⟨hc, by simp [hau, hav, hab, huv, hub, hvb]⟩
    exact extend_backbone_to_D5_13 G a u v b c hnd5 eau euv evb evc
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  · obtain ⟨b, c, hbL, _, hbc, hba, hbu, hca, hcu, ewb, ewc⟩ := pick_two_from_NL G _ a u w (Nat.le_of_succ_le hw_deg)
    have hau : a ≠ u := G.ne_of_adj eau
    have haw : a ≠ w := fun h => hw_notL (h ▸ ha)
    have huw : u ≠ w := G.ne_of_adj euw
    have hwb : w ≠ b := G.ne_of_adj ewb
    have hwc : w ≠ c := G.ne_of_adj ewc
    have hnd5 : ([c, a, u, w, b] : List (Fin n)).Nodup := by
      simp [hca, hcu, hwc.symm, hbc.symm, hau, haw, hba.symm, huw, hbu.symm, hwb]
    exact extend_backbone_to_D5_13 G a u w b c hnd5 eau euw ewb ewc
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hbL).2

/-- **Main Embedding 4 (`embed_D5_23`)**: unconditional for all `n ≥ 1` and all LKS graphs (`k = 7`). -/
theorem embed_D5_23 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v).card) :
    Nonempty (tree_D5_23.Copy G) := by
  rcases exists_P4_in_L_or_good_R1 hn G hS with
    ⟨a, u, v, b, ha, hu, hv, hb, hau, hav, hab, huv, hub, hvb, eau, euv, evb⟩ |
    ⟨a, u, w, ha, hu, hw_notL, eau, euw, hw_deg⟩
  · obtain ⟨c, evc, hc⟩ := exists_fresh_neighbor_list G v (Finset.mem_filter.mp hv).2 [a, u, v, b] (by simp) (by simp)
    have hnd5 : ([c, a, u, v, b] : List (Fin n)).Nodup :=
      List.nodup_cons.mpr ⟨hc, by simp [hau, hav, hab, huv, hub, hvb]⟩
    exact extend_backbone_to_D5_23 G a u v b c hnd5 eau euv evb evc
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hb).2
  · obtain ⟨b, c, hbL, _, hbc, hba, hbu, hca, hcu, ewb, ewc⟩ := pick_two_from_NL G _ a u w (Nat.le_of_succ_le hw_deg)
    have hau : a ≠ u := G.ne_of_adj eau
    have haw : a ≠ w := fun h => hw_notL (h ▸ ha)
    have huw : u ≠ w := G.ne_of_adj euw
    have hwb : w ≠ b := G.ne_of_adj ewb
    have hwc : w ≠ c := G.ne_of_adj ewc
    have hnd5 : ([c, a, u, w, b] : List (Fin n)).Nodup := by
      simp [hca, hcu, hwc.symm, hbc.symm, hau, haw, hba.symm, huw, hbu.symm, hwb]
    exact extend_backbone_to_D5_23 G a u w b c hnd5 eau euw ewb ewc
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hbL).2

/-- **Main Embedding 5 (`embed_S322`)**: unconditional for all `n ≥ 1` and all LKS graphs (`k = 7`). -/
theorem embed_S322 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => 7 ≤ G.degree v).card) :
    Nonempty (tree_S322.Copy G) := by
  rcases exists_Score_in_L_or_good_R1 hn G hS with
    ⟨u, a, c, v, b, _, ha, hc, _, hb, hua, huc, huv, hub, hac, hav, hab, hcv, hcb, hvb, eua, euc, euv, evb⟩ |
    ⟨a, u, w, ha, hu, hw_notL, eau, euw, hw_deg⟩
  · have hnd5 : ([c, a, u, v, b] : List (Fin n)).Nodup := by
      simp [hac.symm, huc.symm, hcv, hcb, hua.symm, hav, hab, huv, hub, hvb]
    exact extend_core_to_S322 G a u v b c hnd5 eua.symm euv evb euc
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
  · obtain ⟨x, y, hxL, hyL, hxy, hxa, hxu, hya, hyu, ewx, ewy⟩ := pick_two_from_NL G _ a u w hw_deg
    have hau : a ≠ u := G.ne_of_adj eau
    have haw : a ≠ w := fun h => hw_notL (h ▸ ha)
    have huw : u ≠ w := G.ne_of_adj euw
    have hwx : w ≠ x := G.ne_of_adj ewx
    have hwy : w ≠ y := G.ne_of_adj ewy
    have hnd5 : ([y, x, w, u, a] : List (Fin n)).Nodup := by
      simp [hxy.symm, hwy.symm, hyu, hya, hwx.symm, hxu, hxa, huw.symm, haw.symm, hau.symm]
    exact extend_core_to_S322 G x w u a y hnd5 ewx.symm euw.symm eau.symm ewy
      (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hyL).2

end LKSDiamFive

/-! ## Diameter ≥ 6 Classifier (`k ∈ {6, 7}`) and Exact Top-Level Dispatcher -/

namespace LKSDiamGeSix

open SimpleGraph Finset
open LKSDiamFive (treeT treeT_isTree tree_iso_of_inj_hom)

/-- Transport a graph copy across a graph isomorphism. -/
theorem copy_of_iso_copy {V W U : Type*} {T : SimpleGraph V} {M : SimpleGraph W}
    {G : SimpleGraph U} (hiso : Nonempty (T ≃g M)) (hcopy : Nonempty (M.Copy G)) :
    Nonempty (T.Copy G) := by
  rcases hiso with ⟨e⟩
  rcases hcopy with ⟨c⟩
  exact ⟨⟨⟨fun x => c (e x), fun {a b} h => c.toHom.map_rel (e.map_rel_iff.mpr h)⟩,
    c.injective.comp e.injective⟩⟩

/-- Every 7-vertex tree (`k = 6`) of diameter `6` is isomorphic to `treeT 6 0 0` (`P_7`). -/
theorem classify_diam_eq_6_k6 (T : SimpleGraph (Fin 7)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hex : ∃ u v : Fin 7, T.dist u v = 6) :
    Nonempty (T ≃g treeT 6 0 0) := by
  rcases hex with ⟨u0, v0, hdist⟩
  obtain ⟨P, hP_len⟩ := (hT.connected u0 v0).exists_walk_length_eq_dist
  have hP_path : P.IsPath := P.isPath_of_length_eq_dist hP_len
  rw [hdist] at hP_len
  let f : Fin 7 → Fin 7 := fun i => P.getVert i.val
  have hf_inj : Function.Injective f := fun a b hab =>
    Fin.ext (hP_path.getVert_injOn (show a.val ≤ P.length by omega) (show b.val ≤ P.length by omega) hab)
  have hf_adj : ∀ a b : Fin 7, (treeT 6 0 0).Adj a b → T.Adj (f a) (f b) := by
    intro a b hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · dsimp only [f]; rw [← h1]; exact Walk.adj_getVert_succ P (by omega)
    · dsimp only [f]; rw [← h1]; exact (Walk.adj_getVert_succ P (by omega)).symm
    · omega
    · omega
  exact tree_iso_of_inj_hom (treeT_isTree 6 0 0) hT f hf_inj hf_adj

/-- Every 8-vertex tree (`k = 7`) of diameter `7` is isomorphic to `treeT 7 0 0` (`P_8`). -/
theorem classify_diam_eq_7_k7 (T : SimpleGraph (Fin 8)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hex : ∃ u v : Fin 8, T.dist u v = 7) :
    Nonempty (T ≃g treeT 7 0 0) := by
  rcases hex with ⟨u0, v0, hdist⟩
  obtain ⟨P, hP_len⟩ := (hT.connected u0 v0).exists_walk_length_eq_dist
  have hP_path : P.IsPath := P.isPath_of_length_eq_dist hP_len
  rw [hdist] at hP_len
  let f : Fin 8 → Fin 8 := fun i => P.getVert i.val
  have hf_inj : Function.Injective f := fun a b hab =>
    Fin.ext (hP_path.getVert_injOn (show a.val ≤ P.length by omega) (show b.val ≤ P.length by omega) hab)
  have hf_adj : ∀ a b : Fin 8, (treeT 7 0 0).Adj a b → T.Adj (f a) (f b) := by
    intro a b hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · dsimp only [f]; rw [← h1]; exact Walk.adj_getVert_succ P (by omega)
    · dsimp only [f]; rw [← h1]; exact (Walk.adj_getVert_succ P (by omega)).symm
    · omega
    · omega
  exact tree_iso_of_inj_hom (treeT_isTree 7 0 0) hT f hf_inj hf_adj

private lemma mk_diam6_k7_iso (T : SimpleGraph (Fin 8)) [DecidableRel T.Adj] (hT : T.IsTree)
    (M : SimpleGraph (Fin 8)) [DecidableRel M.Adj] (hM : M.IsTree)
    (s : ℕ → Fin 8) (hs_inj : ∀ a b, a ≤ 6 → b ≤ 6 → s a = s b → a = b)
    (x : Fin 8) (hx_off : ∀ m, m ≤ 6 → s m ≠ x)
    (hM_edge : ∀ a b : Fin 8, M.Adj a b →
      T.Adj (if a.val ≤ 6 then s a.val else x) (if b.val ≤ 6 then s b.val else x)) :
    Nonempty (T ≃g M) := by
  let f : Fin 8 → Fin 8 := fun m => if m.val ≤ 6 then s m.val else x
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.val ≤ 6 <;> by_cases hb : b.val ≤ 6
    · rw [if_pos ha, if_pos hb] at hab; exact Fin.ext (hs_inj a.val b.val ha hb hab)
    · rw [if_pos ha, if_neg hb] at hab; exact absurd hab (hx_off a.val ha)
    · rw [if_neg ha, if_pos hb] at hab; exact absurd hab.symm (hx_off b.val hb)
    · exact Fin.ext (by omega)
  exact tree_iso_of_inj_hom hM hT f hf_inj hM_edge

/-- Every 8-vertex tree (`k = 7`) of exact diameter `6` is isomorphic to `treeT 1 5 1`,
`treeT 2 4 1`, or `treeT 3 3 1` (one off-path leaf at an internal spine vertex `1..5`, up to reversal). -/
theorem classify_diam_eq_6_k7 (T : SimpleGraph (Fin 8)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdiam : ∀ u v : Fin 8, T.dist u v ≤ 6) (hex : ∃ u v : Fin 8, T.dist u v = 6) :
    Nonempty (T ≃g treeT 1 5 1) ∨ Nonempty (T ≃g treeT 2 4 1) ∨ Nonempty (T ≃g treeT 3 3 1) := by
  classical
  rcases hex with ⟨u0, v0, hdist⟩
  obtain ⟨P, hP_len⟩ := (hT.connected u0 v0).exists_walk_length_eq_dist
  have hP_path : P.IsPath := P.isPath_of_length_eq_dist hP_len
  rw [hdist] at hP_len
  let S : Finset (Fin 8) := P.support.toFinset
  have hS_card : S.card = 7 := by
    rw [List.toFinset_card_of_nodup hP_path.support_nodup, Walk.length_support, hP_len]
  have hoff_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hoff_card
  have hx_mem : x ∈ Finset.univ \ S := hx_eq ▸ Finset.mem_singleton_self x
  have hx_off : x ∉ P.support := by simpa [S] using (Finset.mem_sdiff.mp hx_mem).2
  have honly : ∀ z : Fin 8, z ∈ P.support ∨ z = x := by
    intro z
    by_cases hz : z ∈ P.support
    · exact Or.inl hz
    · have hz' : z ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simpa [S] using hz⟩
      rw [hx_eq, Finset.mem_singleton] at hz'
      exact Or.inr hz'
  -- Find spine neighbor of x
  have hex_i : ∃ i : ℕ, i ≤ 6 ∧ T.Adj (P.getVert i) x := by
    obtain ⟨w, _⟩ := (hT.connected x u0).exists_walk_length_eq_dist
    cases w with
    | nil => exact absurd (Walk.start_mem_support P) hx_off
    | @cons _ z _ hxz _ =>
      have hz_ne_x : z ≠ x := (T.ne_of_adj hxz).symm
      have hzP : z ∈ P.support := (honly z).resolve_right hz_ne_x
      obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hzP
      have hlen : P.support.length = 7 := by rw [Walk.length_support, hP_len]
      refine ⟨i, by omega, ?_⟩
      rw [Walk.getVert_eq_support_getElem P (by omega), hi_eq]
      exact hxz.symm
  rcases hex_i with ⟨i, hi_le, hadj⟩
  -- Diameter-6 boundary: i ≠ 0 and i ≠ 6
  have huniq : ∀ {a b : Fin 8} (w : T.Walk a b), w.IsPath → w.length ≤ 6 := by
    intro a b w hw
    obtain ⟨w0, hw0⟩ := (hT.connected a b).exists_walk_length_eq_dist
    have hw0_path : w0.IsPath := w0.isPath_of_length_eq_dist hw0
    have hsub : Subsingleton (T.Path a b) :=
      (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hT.isAcyclic) a b
    have heq : w = w0 := congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : T.Path a b) ⟨w0, hw0_path⟩)
    rw [heq, hw0]; exact hdiam a b
  have hi_ne0 : i ≠ 0 := by
    intro hi0; subst hi0
    have hadj' : T.Adj x u0 := by rw [Walk.getVert_zero] at hadj; exact hadj.symm
    have hle := huniq _ (hP_path.cons hx_off : (Walk.cons hadj' P).IsPath)
    simp [hP_len] at hle
  have hi_ne6 : i ≠ 6 := by
    intro hi6; subst hi6
    have hadj' : T.Adj x v0 := by
      have hv : P.getVert 6 = v0 := by rw [← hP_len]; exact Walk.getVert_length P
      rw [hv] at hadj; exact hadj.symm
    have hx_rev : x ∉ P.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
    have hle := huniq _ (hP_path.reverse.cons hx_rev : (Walk.cons hadj' P.reverse).IsPath)
    simp [hP_len] at hle
  let sf : ℕ → Fin 8 := fun m => P.getVert m
  let sr : ℕ → Fin 8 := fun m => P.getVert (6 - m)
  have hsf_inj : ∀ a b, a ≤ 6 → b ≤ 6 → sf a = sf b → a = b := fun a b ha hb h =>
    hP_path.getVert_injOn (show a ≤ P.length by omega) (show b ≤ P.length by omega) h
  have hsr_inj : ∀ a b, a ≤ 6 → b ≤ 6 → sr a = sr b → a = b := fun a b ha hb h => by
    have := hP_path.getVert_injOn (show 6 - a ≤ P.length by omega) (show 6 - b ≤ P.length by omega) h
    omega
  have hsf_adj : ∀ m, m < 6 → T.Adj (sf m) (sf (m + 1)) := fun m hm => Walk.adj_getVert_succ P (by omega)
  have hsr_adj : ∀ m, m < 6 → T.Adj (sr m) (sr (m + 1)) := fun m hm => by
    dsimp only [sr]; have hst : 6 - m = (6 - (m + 1)) + 1 := by omega
    rw [hst]; exact (Walk.adj_getVert_succ P (by omega)).symm
  have hsf_off : ∀ m, m ≤ 6 → sf m ≠ x := fun m _ h => hx_off (h ▸ Walk.getVert_mem_support P m)
  have hsr_off : ∀ m, m ≤ 6 → sr m ≠ x := fun m _ h => hx_off (h ▸ Walk.getVert_mem_support P (6 - m))
  have match_d6 : ∀ (M : SimpleGraph (Fin 8)) [DecidableRel M.Adj] (hM : M.IsTree) (a0 : ℕ)
      (hM_spec : ∀ u v : Fin 8, M.Adj u v →
        (u.val + 1 = v.val ∧ v.val ≤ 6) ∨ (v.val + 1 = u.val ∧ u.val ≤ 6) ∨
        (u.val = a0 ∧ v.val = 7) ∨ (v.val = a0 ∧ u.val = 7))
      (s : ℕ → Fin 8) (hs_inj : ∀ a b, a ≤ 6 → b ≤ 6 → s a = s b → a = b)
      (hs_adj : ∀ m, m < 6 → T.Adj (s m) (s (m + 1))) (hs_off : ∀ m, m ≤ 6 → s m ≠ x)
      (h1 : T.Adj (s a0) x), a0 ≤ 6 → Nonempty (T ≃g M) := by
    intro M _ hM a0 hM_spec s hs_inj hs_adj hs_off h1 ha0
    refine mk_diam6_k7_iso T hT M hM s hs_inj x hs_off ?_
    intro u v huv
    rcases hM_spec u v huv with ⟨h, hle⟩ | ⟨h, hle⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · rw [if_pos (by omega), if_pos (by omega), ← h]; exact hs_adj u.val (by omega)
    · rw [if_pos (by omega), if_pos (by omega), ← h]; exact (hs_adj v.val (by omega)).symm
    · rw [if_pos (by omega), if_neg (by omega), hu]; exact h1
    · rw [if_neg (by omega), if_pos (by omega), hv]; exact h1.symm
  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (match_d6 (treeT 1 5 1) (treeT_isTree 1 5 1) 1 (by decide) sf hsf_inj hsf_adj hsf_off hadj (by decide))
  · exact Or.inr (Or.inl (match_d6 (treeT 2 4 1) (treeT_isTree 2 4 1) 2 (by decide) sf hsf_inj hsf_adj hsf_off hadj (by decide)))
  · exact Or.inr (Or.inr (match_d6 (treeT 3 3 1) (treeT_isTree 3 3 1) 3 (by decide) sf hsf_inj hsf_adj hsf_off hadj (by decide)))
  · exact Or.inr (Or.inl (match_d6 (treeT 2 4 1) (treeT_isTree 2 4 1) 2 (by decide) sr hsr_inj hsr_adj hsr_off hadj (by decide)))
  · exact Or.inl (match_d6 (treeT 1 5 1) (treeT_isTree 1 5 1) 1 (by decide) sr hsr_inj hsr_adj hsr_off hadj (by decide))

end LKSDiamGeSix

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R1.H2 := by
  intro n k hk4 hk7 h2kn G _ _hconn hS T hT
  classical
  have hn1 : 1 ≤ n := by omega
  have hne : (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨⟨u0, v0⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1)))
      (fun p => T.dist p.1 p.2) hne
  let d : ℕ := T.dist u0 v0
  have hd_max : ∀ u v : Fin (k + 1), T.dist u v ≤ d := fun u v => hmax (u, v) (Finset.mem_univ _)
  have hd_le_k : d ≤ k := by
    obtain ⟨P, hP_len⟩ := (hT.connected u0 v0).exists_walk_length_eq_dist
    have hlt := (P.isPath_of_length_eq_dist hP_len).length_lt
    rw [Fintype.card_fin] at hlt
    omega
  by_cases hd4 : d ≤ 4
  · exact LKSRadiusTwo.embed_diam_le_four hn1 (by omega) G hS T hT
      (fun u v => (hd_max u v).trans hd4)
  · have hk_cases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · omega
    · have hd5 : d = 5 := by omega
      exact LKSDiamGeSix.copy_of_iso_copy
        (LKSDiamFive.classify_diam_eq_5_k5 T hT ⟨u0, v0, hd5⟩)
        (BLWThm4Cor9.blw_cor9_k_le_7 (k := 5) (by decide) (by decide) hn1 G hS)
    · have hd_cases : d = 5 ∨ d = 6 := by omega
      rcases hd_cases with hd5 | hd6
      · rcases LKSDiamFive.classify_diam_eq_5_k6 T hT
            (fun u v => (hd_max u v).trans (by omega)) ⟨u0, v0, hd5⟩ with h1 | h2
        · exact LKSDiamGeSix.copy_of_iso_copy h1
            (BLWThm4Cor9.blw_cor9_k_le_7 (k := 6) (by decide) (by decide) hn1 G hS)
        · exact LKSDiamGeSix.copy_of_iso_copy h2
            (BLWThm4Cor9.blw_cor9_k_le_7 (k := 6) (by decide) (by decide) hn1 G hS)
      · exact LKSDiamGeSix.copy_of_iso_copy
          (LKSDiamGeSix.classify_diam_eq_6_k6 T hT ⟨u0, v0, hd6⟩)
          (BLWThm4Cor9.blw_cor9_k_le_7 (k := 6) (by decide) (by decide) hn1 G hS)
    · have hd_cases : d = 5 ∨ d = 6 ∨ d = 7 := by omega
      rcases hd_cases with hd5 | hd6 | hd7
      · rcases LKSDiamFive.classify_diam_eq_5_k7 T hT
            (fun u v => (hd_max u v).trans (by omega)) ⟨u0, v0, hd5⟩ with
            h | h | h | h | h | h | h
        · exact LKSDiamGeSix.copy_of_iso_copy h
            (BLWThm4Cor9.blw_cor9_k_le_7 (k := 7) (by decide) (by decide) hn1 G hS)
        · exact LKSDiamGeSix.copy_of_iso_copy h
            (BLWThm4Cor9.blw_cor9_k_le_7 (k := 7) (by decide) (by decide) hn1 G hS)
        · exact LKSDiamGeSix.copy_of_iso_copy h (LKSDiamFive.embed_D5_12 hn1 G hS)
        · exact LKSDiamGeSix.copy_of_iso_copy h (LKSDiamFive.embed_D5_13 hn1 G hS)
        · exact LKSDiamGeSix.copy_of_iso_copy h (LKSDiamFive.embed_D5_14 hn1 G hS)
        · exact LKSDiamGeSix.copy_of_iso_copy h (LKSDiamFive.embed_D5_23 hn1 G hS)
        · exact LKSDiamGeSix.copy_of_iso_copy h (LKSDiamFive.embed_S322 hn1 G hS)
      · rcases LKSDiamGeSix.classify_diam_eq_6_k7 T hT
            (fun u v => (hd_max u v).trans (by omega)) ⟨u0, v0, hd6⟩ with h | h | h
        · exact LKSDiamGeSix.copy_of_iso_copy h
            (BLWThm4Cor9.blw_cor9_k_le_7 (k := 7) (by decide) (by decide) hn1 G hS)
        · exact LKSDiamGeSix.copy_of_iso_copy h
            (BLWThm4Cor9.blw_cor9_k_le_7 (k := 7) (by decide) (by decide) hn1 G hS)
        · exact LKSDiamGeSix.copy_of_iso_copy h
            (BLWThm4Cor9.blw_cor9_k_le_7 (k := 7) (by decide) (by decide) hn1 G hS)
      · exact LKSDiamGeSix.copy_of_iso_copy
          (LKSDiamGeSix.classify_diam_eq_7_k7 T hT ⟨u0, v0, hd7⟩)
          (BLWThm4Cor9.blw_cor9_k_le_7 (k := 7) (by decide) (by decide) hn1 G hS)
