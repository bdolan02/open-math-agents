import OMAReductions.R_arxiv_2606_12271_R1

-- Step arxiv-2606.12271.R1.H1: hypothesis H1 of reduction arxiv-2606.12271.R1
-- Credit: @bdolan02
-- Formalizes the 3 <= Delta <= 8 average-degree lower bound (2*Delta + 2)*n <= 6*m
-- for Delta-critical loopless multigraphs via Kempe-chain swapping, depth-1 Vizing fans,
-- 4-vertex Kierstead paths (Lemma 2.1(a),(b), Lemma 2.2(a), Corollary 2.4), and Section 4
-- discharging.
-- Mathematical sources:
--   * Guantao Chen, Yuying Ma, Yimo Su, and Shengze Wang, Average degrees of
--     edge-Delta-critical multigraphs, arXiv:2606.12271v1 (Section 2 and Section 4;
--     Theorem 1.2 for 3 <= Delta <= 8).
--   * Michael Stiebitz, Diego Scheide, Bjarne Toft, and Lene M. Favrholdt,
--     Graph Edge Coloring: Vizing's Theorem and Goldberg's Conjecture (2012).
--   * Reduction arxiv-2606.12271.R1 and parent local bounds by @Air-crypto.


namespace OMA.P_arxiv_2606_12271_R1_H1

open OMA.S_arxiv_2606_12271
open scoped Classical

section BasicGraph

variable {n m : ℕ} (ends : Ends n m)

/-- Degree of vertex `v` in multigraph `ends`. -/
noncomputable def deg (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e : Fin m => Incident ends e v).card

/-- Multiplicity of parallel edges between `u` and `v`. -/
noncomputable def mult (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun e : Fin m =>
    ((ends e).1 = u ∧ (ends e).2 = v) ∨ ((ends e).1 = v ∧ (ends e).2 = u)).card

/-- Other endpoint of an incident edge `e` at `v`. -/
def otherEnd (e : Fin m) (v : Fin n) : Fin n :=
  if (ends e).1 = v then (ends e).2 else (ends e).1

lemma otherEnd_incident {e : Fin m} {v : Fin n} (_h : Incident ends e v) :
    Incident ends e (otherEnd ends e v) := by
  unfold otherEnd
  split_ifs with h1
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma otherEnd_ne {e : Fin m} {v : Fin n} (hloop : ∀ f, (ends f).1 ≠ (ends f).2)
    (h : Incident ends e v) : otherEnd ends e v ≠ v := by
  unfold otherEnd
  split_ifs with h1
  · rw [← h1]; exact (hloop e).symm
  · rcases h with h | h
    · exact absurd h h1
    · rw [← h]; exact hloop e

lemma otherEnd_otherEnd {e : Fin m} {v : Fin n} (hloop : ∀ f, (ends f).1 ≠ (ends f).2)
    (h : Incident ends e v) : otherEnd ends e (otherEnd ends e v) = v := by
  unfold otherEnd
  rcases h with h1 | h2
  · have hne : (ends e).2 ≠ v := h1 ▸ (hloop e).symm
    simp [h1, Ne.symm hne]
  · have hne : (ends e).1 ≠ v := by rw [← h2]; exact hloop e
    simp [hne, h2]

private lemma deg_eq_ncard (v : Fin n) :
    deg ends v = Set.ncard {f : Fin m | Incident ends f v} := by
  unfold deg
  rw [← Set.ncard_coe_finset]
  congr 1; ext f; simp

private lemma mult_eq_ncard (u v : Fin n) :
    mult ends u v = Set.ncard {f : Fin m |
      ((ends f).1 = u ∧ (ends f).2 = v) ∨ ((ends f).1 = v ∧ (ends f).2 = u)} := by
  unfold mult
  rw [← Set.ncard_coe_finset]
  congr 1; ext f; simp

private lemma deg_le_maxDegree (v : Fin n) : deg ends v ≤ maxDegree ends := by
  unfold deg maxDegree
  exact Finset.le_sup (s := Finset.univ)
    (f := fun x => (Finset.univ.filter fun e => Incident ends e x).card) (Finset.mem_univ v)

lemma sum_deg (hloop : ∀ e, (ends e).1 ≠ (ends e).2) :
    (∑ v : Fin n, deg ends v) = 2 * m := by
  simp_rw [deg_eq_ncard]
  exact CriticalMinDegree.degree_sum hloop

lemma min_deg (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends) (v : Fin n) :
    2 ≤ deg ends v := by
  rw [deg_eq_ncard]
  exact CriticalMinDegree.vertex_min_degree hcrit
    (CriticalEdgeLocal.criticalEdge_degree hloop hcrit) v

lemma edge_deg_bound (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends) (e : Fin m) :
    maxDegree ends + mult ends (ends e).1 (ends e).2 + 1 ≤
      deg ends (ends e).1 + deg ends (ends e).2 := by
  rw [deg_eq_ncard, deg_eq_ncard, mult_eq_ncard]
  exact CriticalEdgeLocal.criticalEdge_degree hloop hcrit e

end BasicGraph

/-! ### Part 1: Max-degree-2 component endpoint lemma on SimpleGraph -/

section MaxDegTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma path_support_neighbors {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) :
    (u ≠ v → ∃ a ∈ p.support, G.Adj u a) ∧
    (u ≠ v → ∃ b ∈ p.support, G.Adj v b) ∧
    (∀ x ∈ p.support, x ≠ u → x ≠ v →
      ∃ a b, a ≠ b ∧ a ∈ p.support ∧ b ∈ p.support ∧ G.Adj x a ∧ G.Adj x b) := by
  induction p with
  | nil =>
    refine ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun x hx hxu _ => ?_⟩
    simp at hx
    exact absurd hx hxu
  | @cons u w v hadj q ih =>
    have hq : q.IsPath := hp.of_cons
    have hnodup : (u :: q.support).Nodup := hp.support_nodup
    have hu_not_q : u ∉ q.support := (List.nodup_cons.mp hnodup).1
    obtain ⟨ih1, ih2, ih3⟩ := ih hq
    refine ⟨?_, ?_, ?_⟩
    · intro _
      exact ⟨w, List.mem_cons_of_mem u q.start_mem_support, hadj⟩
    · intro huv
      by_cases hwv : w = v
      · subst hwv
        exact ⟨u, List.mem_cons_self .., hadj.symm⟩
      · obtain ⟨b, hb, hvb⟩ := ih2 hwv
        exact ⟨b, List.mem_cons_of_mem u hb, hvb⟩
    · intro x hx hxu hxv
      have hxq : x ∈ q.support := by
        rcases List.mem_cons.mp hx with rfl | hxq
        · exact absurd rfl hxu
        · exact hxq
      by_cases hxw : x = w
      · subst hxw
        obtain ⟨b, hb, hwb⟩ := ih1 hxv
        have hub : u ≠ b := fun h => hu_not_q (h ▸ hb)
        exact ⟨u, b, hub, List.mem_cons_self .., List.mem_cons_of_mem u hb, hadj.symm, hwb⟩
      · obtain ⟨a, b, hab, ha, hb, hxa, hxb⟩ := ih3 x hxq hxw hxv
        exact ⟨a, b, hab, List.mem_cons_of_mem u ha, List.mem_cons_of_mem u hb, hxa, hxb⟩

private lemma maxDegTwo_not_three_endpoints (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg2 : ∀ x : V, (G.neighborFinset x).card ≤ 2)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : (G.neighborFinset u).card ≤ 1)
    (hv : (G.neighborFinset v).card ≤ 1)
    (hw : (G.neighborFinset w).card ≤ 1)
    (hr1 : G.Reachable u v) (hr2 : G.Reachable u w) : False := by
  obtain ⟨p0⟩ := hr1
  let p := p0.toPath
  have hp : p.1.IsPath := p.2
  obtain ⟨hstart, hend, hint⟩ := path_support_neighbors p.1 hp
  have hclosed : ∀ x ∈ p.1.support, ∀ y, G.Adj x y → y ∈ p.1.support := by
    intro x hx y hxy
    have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    by_cases hxu : x = u
    · subst hxu
      obtain ⟨a, ha, hua⟩ := hstart huv
      have ha_mem : a ∈ G.neighborFinset x := (G.mem_neighborFinset x a).mpr hua
      have hcard : (G.neighborFinset x).card ≤ 1 := hu
      have hya : y = a := Finset.card_le_one.mp hcard y hy_mem a ha_mem
      exact hya ▸ ha
    · by_cases hxv : x = v
      · subst hxv
        obtain ⟨b, hb, hvb⟩ := hend huv
        have hb_mem : b ∈ G.neighborFinset x := (G.mem_neighborFinset x b).mpr hvb
        have hcard : (G.neighborFinset x).card ≤ 1 := hv
        have hyb : y = b := Finset.card_le_one.mp hcard y hy_mem b hb_mem
        exact hyb ▸ hb
      · obtain ⟨a, b, hab, ha, hb, hxa, hxb⟩ := hint x hx hxu hxv
        have ha_mem : a ∈ G.neighborFinset x := (G.mem_neighborFinset x a).mpr hxa
        have hb_mem : b ∈ G.neighborFinset x := (G.mem_neighborFinset x b).mpr hxb
        have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset x := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ha_mem
          · rw [Finset.mem_singleton.mp hz']; exact hb_mem
        have hpair_card : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
        have heq : ({a, b} : Finset V) = G.neighborFinset x :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hpair_card]; exact hdeg2 x)
        rw [← heq] at hy_mem
        rcases Finset.mem_insert.mp hy_mem with rfl | hy'
        · exact ha
        · rw [Finset.mem_singleton.mp hy']; exact hb
  have hreach_mem : ∀ {x z : V}, x ∈ p.1.support → G.Reachable x z → z ∈ p.1.support := by
    intro x z hx hxz
    obtain ⟨q⟩ := hxz
    induction q with
    | nil => exact hx
    | @cons x1 x2 z1 h12 q1 ih =>
      exact ih (hclosed x1 hx x2 h12)
  have hw_mem : w ∈ p.1.support := hreach_mem p.1.start_mem_support hr2
  obtain ⟨a, b, hab, _, _, hwa, hwb⟩ := hint w hw_mem huw.symm hvw.symm
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset w := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (G.mem_neighborFinset w z).mpr hwa
    · rw [Finset.mem_singleton.mp hz']; exact (G.mem_neighborFinset w b).mpr hwb
  have h2 : 2 ≤ (G.neighborFinset w).card := by
    rw [← Finset.card_pair hab]
    exact Finset.card_le_card hsub
  omega

end MaxDegTwo

/-! ### Part 2: Partial Δ-colorings of G - e₀ and Kempe-chain swapping -/

section Kempe

variable {n m : ℕ} {ends : Ends n m}

/-- A proper `Δ`-coloring of `G - e₀`. -/
structure PartCol (ends : Ends n m) (e₀ : Fin m) where
  col : {e : Fin m // e ≠ e₀} → Fin (maxDegree ends)
  proper : ∀ (e f : {e : Fin m // e ≠ e₀}) (v : Fin n),
    e ≠ f → Incident ends e.val v → Incident ends f.val v → col e ≠ col f

/-- Color `α` appears at vertex `v` in partial coloring `φ`. -/
def Present {e₀ : Fin m} (φ : PartCol ends e₀) (v : Fin n) (α : Fin (maxDegree ends)) : Prop :=
  ∃ e : {e : Fin m // e ≠ e₀}, Incident ends e.val v ∧ φ.col e = α

/-- Color `α` is missing at vertex `v` in partial coloring `φ`. -/
def Missing {e₀ : Fin m} (φ : PartCol ends e₀) (v : Fin n) (α : Fin (maxDegree ends)) : Prop :=
  ¬ Present φ v α

private lemma not_extendable (hcrit : EdgeCritical ends) {e₀ : Fin m}
    (φ : PartCol ends e₀) (α : Fin (maxDegree ends))
    (h1 : Missing φ (ends e₀).1 α) (h2 : Missing φ (ends e₀).2 α) : False := by
  apply hcrit.2.1
  let d : {e : Fin m // e ∈ (Finset.univ : Finset (Fin m))} → Fin (maxDegree ends) :=
    fun e => if h : e.val = e₀ then α else φ.col ⟨e.val, h⟩
  refine ⟨d, ?_⟩
  intro e f v hef hev hfv
  have hne : e.val ≠ f.val := fun h => hef (Subtype.ext h)
  by_cases he : e.val = e₀ <;> by_cases hf : f.val = e₀
  · exact absurd (he.trans hf.symm) hne
  · change d e ≠ d f
    simp only [d, dif_pos he, dif_neg hf]
    intro heq
    have hv : v = (ends e₀).1 ∨ v = (ends e₀).2 := by
      rcases he ▸ hev with h | h <;> simp [h]
    rcases hv with rfl | rfl
    · exact h1 ⟨⟨f.val, hf⟩, hfv, heq.symm⟩
    · exact h2 ⟨⟨f.val, hf⟩, hfv, heq.symm⟩
  · change d e ≠ d f
    simp only [d, dif_neg he, dif_pos hf]
    intro heq
    have hv : v = (ends e₀).1 ∨ v = (ends e₀).2 := by
      rcases hf ▸ hfv with h | h <;> simp [h]
    rcases hv with rfl | rfl
    · exact h1 ⟨⟨e.val, he⟩, hev, heq⟩
    · exact h2 ⟨⟨e.val, he⟩, hev, heq⟩
  · change d e ≠ d f
    simp only [d, dif_neg he, dif_neg hf]
    exact φ.proper ⟨e.val, he⟩ ⟨f.val, hf⟩ v
      (fun h => hne (congrArg (fun a : {e : Fin m // e ≠ e₀} => a.val) h)) hev hfv

private lemma exists_partCol (hcrit : EdgeCritical ends) (e₀ : Fin m) :
    Nonempty (PartCol ends e₀) := by
  classical
  let s : Finset (Fin m) := Finset.univ.erase e₀
  have hs : s ≠ Finset.univ := fun h =>
    Finset.notMem_erase e₀ Finset.univ (by change e₀ ∈ s; rw [h]; exact Finset.mem_univ e₀)
  obtain ⟨c, hc⟩ := hcrit.2.2 Finset.univ s (by simp) (Or.inr hs)
  refine ⟨⟨fun e => c ⟨e.val, Finset.mem_erase.mpr ⟨e.property, Finset.mem_univ _⟩⟩, ?_⟩⟩
  intro e f v hef hev hfv
  exact hc _ _ v (fun h => hef (Subtype.ext (congrArg (fun a : {e : Fin m // e ∈ s} => a.val) h))) hev hfv

/-- Recoloring a single edge `e₁ ≠ e₀` to color `γ` missing at both its endpoints. -/
private def recolorEdge {e₀ : Fin m} (φ : PartCol ends e₀)
    (e₁ : {e : Fin m // e ≠ e₀}) (γ : Fin (maxDegree ends))
    (h1 : Missing φ (ends e₁.val).1 γ) (h2 : Missing φ (ends e₁.val).2 γ) :
    PartCol ends e₀ where
  col := fun e => if e = e₁ then γ else φ.col e
  proper := by
    intro e f v hef hev hfv
    by_cases he : e = e₁ <;> by_cases hf : f = e₁
    · exact absurd (he.trans hf.symm) hef
    · simp only [if_pos he, if_neg hf]
      intro heq
      subst he
      rcases hev with hv | hv
      · exact h1 ⟨f, hv ▸ hfv, heq.symm⟩
      · exact h2 ⟨f, hv ▸ hfv, heq.symm⟩
    · simp only [if_neg he, if_pos hf]
      intro heq
      subst hf
      rcases hfv with hv | hv
      · exact h1 ⟨e, hv ▸ hev, heq⟩
      · exact h2 ⟨e, hv ▸ hev, heq⟩
    · simp only [if_neg he, if_neg hf]
      exact φ.proper e f v hef hev hfv

/-- The `(α, β)`-Kempe SimpleGraph on `Fin n` induced by `φ`. -/
private def kempeGraph (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e₀ : Fin m}
    (φ : PartCol ends e₀) (α β : Fin (maxDegree ends)) : SimpleGraph (Fin n) where
  Adj u v := ∃ e : {e : Fin m // e ≠ e₀},
    (((ends e.val).1 = u ∧ (ends e.val).2 = v) ∨ ((ends e.val).1 = v ∧ (ends e.val).2 = u)) ∧
    (φ.col e = α ∨ φ.col e = β)
  symm := ⟨by
    rintro u v ⟨e, h1 | h2, hc⟩
    · exact ⟨e, Or.inr h1, hc⟩
    · exact ⟨e, Or.inl h2, hc⟩⟩
  loopless := ⟨by
    rintro u ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
    · exact hloop e.val (h1.trans h2.symm)
    · exact hloop e.val (h1.trans h2.symm)⟩

private lemma kempe_deg_le_two (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e₀ : Fin m}
    (φ : PartCol ends e₀) (α β : Fin (maxDegree ends)) (v : Fin n) :
    ((kempeGraph hloop φ α β).neighborFinset v).card ≤ 2 := by
  let G := kempeGraph hloop φ α β
  have hbound : ∀ u ∈ G.neighborFinset v,
      ∃ e : {e : Fin m // e ≠ e₀}, Incident ends e.val v ∧ otherEnd ends e.val v = u ∧
        (φ.col e = α ∨ φ.col e = β) := by
    intro u hu
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩, hc⟩ := (G.mem_neighborFinset v u).mp hu
    · exact ⟨e, Or.inl h1, by simp [otherEnd, h1, h2], hc⟩
    · exact ⟨e, Or.inr h2, by
        have hne : u ≠ v := by rw [← h1, ← h2]; exact hloop e.val
        simp [otherEnd, h1, hne], hc⟩
  have hsub : G.neighborFinset v ⊆
      ({α, β} : Finset (Fin (maxDegree ends))).biUnion fun c =>
        if h : Present φ v c then {otherEnd ends (Classical.choose h).val v} else ∅ := by
    intro u hu
    obtain ⟨e, hev, hou, hca | hcb⟩ := hbound u hu
    · apply Finset.mem_biUnion.mpr
      refine ⟨α, Finset.mem_insert_self .., ?_⟩
      have hp : Present φ v α := ⟨e, hev, hca⟩
      rw [dif_pos hp, Finset.mem_singleton]
      have hspec := Classical.choose_spec hp
      have heeq : e = Classical.choose hp := by
        by_contra hne
        exact φ.proper e (Classical.choose hp) v hne hev hspec.1 (hca.trans hspec.2.symm)
      rw [← heeq, hou]
    · apply Finset.mem_biUnion.mpr
      refine ⟨β, Finset.mem_insert_of_mem (Finset.mem_singleton_self β), ?_⟩
      have hp : Present φ v β := ⟨e, hev, hcb⟩
      rw [dif_pos hp, Finset.mem_singleton]
      have hspec := Classical.choose_spec hp
      have heeq : e = Classical.choose hp := by
        by_contra hne
        exact φ.proper e (Classical.choose hp) v hne hev hspec.1 (hcb.trans hspec.2.symm)
      rw [← heeq, hou]
  calc (G.neighborFinset v).card
      ≤ (({α, β} : Finset _).biUnion fun c =>
          if h : Present φ v c then {otherEnd ends (Classical.choose h).val v} else ∅).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ ({α, β} : Finset _),
          (if h : Present φ v c then ({otherEnd ends (Classical.choose h).val v} : Finset (Fin n)) else ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ ({α, β} : Finset _), 1 := by
        apply Finset.sum_le_sum; intro c _
        split_ifs <;> simp
    _ = ({α, β} : Finset _).card := by simp
    _ ≤ 2 := Finset.card_insert_le _ _

private lemma kempe_deg_le_one_of_missing (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e₀ : Fin m}
    (φ : PartCol ends e₀) (α β : Fin (maxDegree ends)) (v : Fin n)
    (hmiss : Missing φ v α ∨ Missing φ v β) :
    ((kempeGraph hloop φ α β).neighborFinset v).card ≤ 1 := by
  let G := kempeGraph hloop φ α β
  -- If one of α, β is missing, at most one color c ∈ {α, β} is present at v
  have h1 : ∀ u ∈ G.neighborFinset v, ∀ w ∈ G.neighborFinset v, u = w := by
    intro u hu w hw
    obtain ⟨eu, heu, hcu⟩ := (G.mem_neighborFinset v u).mp hu
    obtain ⟨ew, hew, hcw⟩ := (G.mem_neighborFinset v w).mp hw
    have hiv_u : Incident ends eu.val v := by
      rcases heu with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hiv_w : Incident ends ew.val v := by
      rcases hew with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hsame_col : φ.col eu = φ.col ew := by
      rcases hmiss with hm | hm
      · rcases hcu with ha | hb
        · exact absurd ⟨eu, hiv_u, ha⟩ hm
        · rcases hcw with ha' | hb'
          · exact absurd ⟨ew, hiv_w, ha'⟩ hm
          · exact hb.trans hb'.symm
      · rcases hcu with ha | hb
        · rcases hcw with ha' | hb'
          · exact ha.trans ha'.symm
          · exact absurd ⟨ew, hiv_w, hb'⟩ hm
        · exact absurd ⟨eu, hiv_u, hb⟩ hm
    have heeq : eu = ew := by
      by_contra hne
      exact φ.proper eu ew v hne hiv_u hiv_w hsame_col
    subst heeq
    rcases heu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hew with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h2.symm.trans h4
    · exact absurd (h1.trans h4.symm) (hloop eu.val)
    · exact absurd (h3.trans h2.symm) (hloop eu.val)
    · exact h1.symm.trans h3
  exact Finset.card_le_one.mpr h1

/-- Swap colors `α` and `β` on the `(α, β)`-Kempe component of `s`. -/
private noncomputable def swapComp (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e₀ : Fin m}
    (φ : PartCol ends e₀) (α β : Fin (maxDegree ends)) (s : Fin n) : PartCol ends e₀ := by
  classical
  let G := kempeGraph hloop φ α β
  let inC (v : Fin n) : Prop := G.Reachable s v
  let newCol (e : {e : Fin m // e ≠ e₀}) : Fin (maxDegree ends) :=
    if inC (ends e.val).1 then
      if φ.col e = α then β else if φ.col e = β then α else φ.col e
    else φ.col e
  refine ⟨newCol, ?_⟩
  have hcol_same_comp : ∀ (e : {e : Fin m // e ≠ e₀}),
      (φ.col e = α ∨ φ.col e = β) → (inC (ends e.val).1 ↔ inC (ends e.val).2) := by
    intro e hc
    have hadj : G.Adj (ends e.val).1 (ends e.val).2 := ⟨e, Or.inl ⟨rfl, rfl⟩, hc⟩
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  have hnew_at (e : {e : Fin m // e ≠ e₀}) (v : Fin n) (hev : Incident ends e.val v) :
      newCol e = if inC v then
        (if φ.col e = α then β else if φ.col e = β then α else φ.col e)
      else φ.col e := by
    rcases hev with h1 | h2
    · simp [newCol, h1]
    · by_cases hc : φ.col e = α ∨ φ.col e = β
      · have hiff := (hcol_same_comp e hc).trans (by rw [h2])
        by_cases hv : inC v
        · simp [newCol, hiff.mpr hv, hv]
        · simp [newCol, show ¬ inC (ends e.val).1 from fun h => hv (hiff.mp h), hv]
      · push Not at hc
        simp [newCol, hc.1, hc.2]
  intro e f v hef hev hfv
  rw [hnew_at e v hev, hnew_at f v hfv]
  have hne := φ.proper e f v hef hev hfv
  split_ifs <;> intro heq <;> simp_all

private lemma swapComp_present (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e₀ : Fin m}
    (φ : PartCol ends e₀) (α β : Fin (maxDegree ends)) (s v : Fin n) (c : Fin (maxDegree ends)) :
    Present (swapComp hloop φ α β s) v c ↔
      if (kempeGraph hloop φ α β).Reachable s v then
        if c = α then Present φ v β else if c = β then Present φ v α else Present φ v c
      else Present φ v c := by
  set G := kempeGraph hloop φ α β
  have hnew_at (e : {e : Fin m // e ≠ e₀}) (hev : Incident ends e.val v) :
      (swapComp hloop φ α β s).col e =
        if G.Reachable s v then
          (if φ.col e = α then β else if φ.col e = β then α else φ.col e)
        else φ.col e := by
    dsimp only [swapComp]
    rcases hev with h1 | h2
    · simp [G, h1]
    · by_cases hc : φ.col e = α ∨ φ.col e = β
      · have hadj : G.Adj (ends e.val).1 (ends e.val).2 := ⟨e, Or.inl ⟨rfl, rfl⟩, hc⟩
        have hiff : G.Reachable s (ends e.val).1 ↔ G.Reachable s v := by
          rw [← h2]; exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
        by_cases hv : G.Reachable s v
        · simp [G, hiff.mpr hv, hv]
        · simp [G, show ¬ G.Reachable s (ends e.val).1 from fun h => hv (hiff.mp h), hv]
      · push Not at hc
        simp [G, hc.1, hc.2]
  constructor
  · rintro ⟨e, hev, hce⟩
    rw [hnew_at e hev] at hce
    by_cases hv : G.Reachable s v
    · rw [if_pos hv] at hce ⊢
      by_cases hca : c = α
      · rw [if_pos hca]
        by_cases h1 : φ.col e = α
        · rw [if_pos h1] at hce
          exact ⟨e, hev, h1.trans (hce.trans hca).symm⟩
        · by_cases h2 : φ.col e = β
          · exact ⟨e, hev, h2⟩
          · rw [if_neg h1, if_neg h2] at hce; exact absurd (hce.trans hca) h1
      · by_cases hcb : c = β
        · rw [if_neg hca, if_pos hcb]
          by_cases h1 : φ.col e = α
          · exact ⟨e, hev, h1⟩
          · by_cases h2 : φ.col e = β
            · rw [if_neg h1, if_pos h2] at hce; exact absurd hce.symm hca
            · rw [if_neg h1, if_neg h2] at hce; exact absurd (hce.trans hcb) h2
        · rw [if_neg hca, if_neg hcb]
          by_cases h1 : φ.col e = α
          · rw [if_pos h1] at hce; exact absurd hce.symm hcb
          · by_cases h2 : φ.col e = β
            · rw [if_neg h1, if_pos h2] at hce; exact absurd hce.symm hca
            · rw [if_neg h1, if_neg h2] at hce; exact ⟨e, hev, hce⟩
    · rw [if_neg hv] at hce ⊢
      exact ⟨e, hev, hce⟩
  · intro h
    by_cases hv : G.Reachable s v
    · rw [if_pos hv] at h
      by_cases hca : c = α
      · rw [if_pos hca] at h
        obtain ⟨e, hev, hce⟩ := h
        refine ⟨e, hev, ?_⟩
        rw [hnew_at e hev, if_pos hv, hca]
        by_cases hab : α = β
        · simp [hab, hce]
        · simp [hce, Ne.symm hab]
      · by_cases hcb : c = β
        · rw [if_neg hca, if_pos hcb] at h
          obtain ⟨e, hev, hce⟩ := h
          refine ⟨e, hev, ?_⟩
          rw [hnew_at e hev, if_pos hv, hcb]; simp [hce]
        · rw [if_neg hca, if_neg hcb] at h
          obtain ⟨e, hev, hce⟩ := h
          refine ⟨e, hev, ?_⟩
          rw [hnew_at e hev, if_pos hv]; simp [hce, hca, hcb]
    · rw [if_neg hv] at h
      obtain ⟨e, hev, hce⟩ := h
      refine ⟨e, hev, ?_⟩
      rw [hnew_at e hev, if_neg hv]; exact hce

private lemma swapComp_missing (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e₀ : Fin m}
    (φ : PartCol ends e₀) (α β : Fin (maxDegree ends)) (s v : Fin n) (c : Fin (maxDegree ends)) :
    Missing (swapComp hloop φ α β s) v c ↔
      if (kempeGraph hloop φ α β).Reachable s v then
        if c = α then Missing φ v β else if c = β then Missing φ v α else Missing φ v c
      else Missing φ v c := by
  unfold Missing
  rw [swapComp_present]
  split_ifs <;> rfl

end Kempe

/-! ### Part 3: Lemma 2.1 (a),(b) and Lemma 2.2 (a) for F_y(φ) -/

section FanAndKierstead

variable {n m : ℕ} {ends : Ends n m}

/-- Missing colors at endpoints of `e₀` are disjoint. -/
private lemma missing_disjoint_ends (hcrit : EdgeCritical ends) {e₀ : Fin m}
    (φ : PartCol ends e₀) (α : Fin (maxDegree ends))
    (h1 : Missing φ (ends e₀).1 α) (h2 : Missing φ (ends e₀).2 α) : False :=
  not_extendable hcrit φ α h1 h2

/-- Lemma 2.1(b) for the two endpoints of `e₀`: if `α ∈ φ̄(x)` and `γ ∈ φ̄(y)` then
`x` and `y` lie in the same `(α, γ)`-Kempe component. -/
private lemma kempe_connected_ends (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) {e₀ : Fin m} (φ : PartCol ends e₀)
    {x y : Fin n} (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x)
    {α γ : Fin (maxDegree ends)} (hx : Missing φ x α) (hy : Missing φ y γ) :
    (kempeGraph hloop φ α γ).Reachable x y := by
  by_contra hnr
  let φ' := swapComp hloop φ α γ x
  have h1 : Missing φ' x γ := by
    rw [swapComp_missing]
    by_cases hga : γ = α
    · subst hga; simp [hx]
    · simp [hga, hx]
  have h2 : Missing φ' y γ := by
    rw [swapComp_missing]; simp [hnr, hy]
  rcases hxy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact not_extendable hcrit φ' γ (h1'.symm ▸ h1) (h2'.symm ▸ h2)
  · exact not_extendable hcrit φ' γ (h1'.symm ▸ h2) (h2'.symm ▸ h1)

/-- 3-vertex Vizing fan: if `e₀ ∈ E(x, y)` and `e₁ ∈ E(y, z)` (`z ≠ x`) has `φ(e₁) ∈ φ̄(x)`,
then `φ̄(z)` is disjoint from `φ̄(y)` and `φ̄(x)`. -/
private lemma fan3_missing_disjoint_y (hcrit : EdgeCritical ends) {e₀ : Fin m}
    (φ : PartCol ends e₀) {x y z : Fin n}
    (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x)
    (e₁ : {e : Fin m // e ≠ e₀})
    (he₁ : (ends e₁.val).1 = y ∧ (ends e₁.val).2 = z ∨ (ends e₁.val).1 = z ∧ (ends e₁.val).2 = y)
    (hα : Missing φ x (φ.col e₁)) {γ : Fin (maxDegree ends)}
    (hy : Missing φ y γ) (hz : Missing φ z γ) : False := by
  have hm1 : Missing φ (ends e₁.val).1 γ := by
    rcases he₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1, hy, hz]
  have hm2 : Missing φ (ends e₁.val).2 γ := by
    rcases he₁ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2, hy, hz]
  let φ' := recolorEdge φ e₁ γ hm1 hm2
  have hx' : Missing φ' x (φ.col e₁) := by
    rintro ⟨e, hex, hce⟩
    dsimp only [φ', recolorEdge] at hce
    by_cases heq : e = e₁
    · rw [heq, if_pos rfl] at hce
      exact hy ⟨e₁, by rcases he₁ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2, hce.symm⟩
    · rw [if_neg heq] at hce
      exact hα ⟨e, hex, hce⟩
  have hy' : Missing φ' y (φ.col e₁) := by
    rintro ⟨e, hey, hce⟩
    dsimp only [φ', recolorEdge] at hce
    by_cases heq : e = e₁
    · rw [heq, if_pos rfl] at hce
      exact hy ⟨e₁, by rcases he₁ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2, hce.symm⟩
    · rw [if_neg heq] at hce
      have hey₁ : Incident ends e₁.val y := by
        rcases he₁ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
      exact φ.proper e e₁ y heq hey hey₁ hce
  rcases hxy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact not_extendable hcrit φ' (φ.col e₁) (h1'.symm ▸ hx') (h2'.symm ▸ hy')
  · exact not_extendable hcrit φ' (φ.col e₁) (h1'.symm ▸ hy') (h2'.symm ▸ hx')

private lemma fan3_missing_disjoint_x (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) {e₀ : Fin m} (φ : PartCol ends e₀)
    {x y z : Fin n} (hxz : x ≠ z)
    (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x)
    (e₁ : {e : Fin m // e ≠ e₀})
    (he₁ : (ends e₁.val).1 = y ∧ (ends e₁.val).2 = z ∨ (ends e₁.val).1 = z ∧ (ends e₁.val).2 = y)
    (hα : Missing φ x (φ.col e₁))
    {γ : Fin (maxDegree ends)} (hy : Missing φ y γ)
    {β : Fin (maxDegree ends)} (hx : Missing φ x β) (hz : Missing φ z β) : False := by
  classical
  have hxy_ne : x ≠ y := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hloop e₀
    · rw [← h1, ← h2]; exact (hloop e₀).symm
  have hyz_ne : y ≠ z := by
    rcases he₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hloop e₁.val
    · rw [← h1, ← h2]; exact (hloop e₁.val).symm
  have hr_xy : (kempeGraph hloop φ β γ).Reachable x y :=
    kempe_connected_ends hloop hcrit φ hxy hx hy
  have hnr_yz : ¬ (kempeGraph hloop φ β γ).Reachable y z := by
    intro hrz
    exact maxDegTwo_not_three_endpoints (kempeGraph hloop φ β γ)
      (kempe_deg_le_two hloop φ β γ)
      hxy_ne hxz hyz_ne
      (kempe_deg_le_one_of_missing hloop φ β γ x (Or.inl hx))
      (kempe_deg_le_one_of_missing hloop φ β γ y (Or.inr hy))
      (kempe_deg_le_one_of_missing hloop φ β γ z (Or.inl hz))
      hr_xy (hr_xy.trans hrz)
  have hnr_xz : ¬ (kempeGraph hloop φ β γ).Reachable x z :=
    fun h => hnr_yz (hr_xy.symm.trans h)
  let φ' := swapComp hloop φ β γ z
  have hnr_zx : ¬ (kempeGraph hloop φ β γ).Reachable z x := fun h => hnr_xz h.symm
  have hnr_zy : ¬ (kempeGraph hloop φ β γ).Reachable z y := fun h => hnr_yz h.symm
  have he₁_col : φ'.col e₁ = φ.col e₁ := by
    dsimp only [φ', swapComp]
    have hnot1 : ¬ (kempeGraph hloop φ β γ).Reachable z (ends e₁.val).1 ∨
        (φ.col e₁ ≠ β ∧ φ.col e₁ ≠ γ) := by
      right
      refine ⟨fun h => hz ⟨e₁, by rcases he₁ with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1, h⟩,
              fun h => hy ⟨e₁, by rcases he₁ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2, h⟩⟩
    rcases hnot1 with hn | ⟨hnb, hng⟩
    · simp [hn]
    · simp [hnb, hng]
  have hα' : Missing φ' x (φ'.col e₁) := by
    rw [he₁_col, swapComp_missing]; simp [hnr_zx, hα]
  have hy' : Missing φ' y γ := by
    rw [swapComp_missing]; simp [hnr_zy, hy]
  have hz' : Missing φ' z γ := by
    rw [swapComp_missing]
    have hgb : γ ≠ β := fun h => by
      subst h
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact not_extendable hcrit φ γ (h1.symm ▸ hx) (h2.symm ▸ hy)
      · exact not_extendable hcrit φ γ (h1.symm ▸ hy) (h2.symm ▸ hx)
    simp [hgb, hz]
  exact fan3_missing_disjoint_y hcrit φ' hxy e₁ he₁ hα' hy' hz'

/-- Lemma 2.1(a) on two distinct fan tips `z₁ ≠ z₂`: if `e₁ ∈ E(y, z₁)` and `e₂ ∈ E(y, z₂)` both
have colors missing at `x`, then `φ̄(z₁) ∩ φ̄(z₂) = ∅`. -/
private lemma fan_missing_disjoint_distinct (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) {e₀ : Fin m} (φ : PartCol ends e₀)
    {x y z₁ z₂ : Fin n} (hxz₁ : x ≠ z₁) (hxz₂ : x ≠ z₂) (hz12 : z₁ ≠ z₂)
    (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x)
    (e₁ e₂ : {e : Fin m // e ≠ e₀})
    (he₁ : (ends e₁.val).1 = y ∧ (ends e₁.val).2 = z₁ ∨ (ends e₁.val).1 = z₁ ∧ (ends e₁.val).2 = y)
    (he₂ : (ends e₂.val).1 = y ∧ (ends e₂.val).2 = z₂ ∨ (ends e₂.val).1 = z₂ ∧ (ends e₂.val).2 = y)
    (hα₁ : Missing φ x (φ.col e₁)) (hα₂ : Missing φ x (φ.col e₂))
    {γ : Fin (maxDegree ends)} (hy : Missing φ y γ)
    {β : Fin (maxDegree ends)} (hz₁ : Missing φ z₁ β) (hz₂ : Missing φ z₂ β) : False := by
  classical
  have hyz₁ : y ≠ z₁ := by
    rcases he₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hloop e₁.val
    · rw [← h1, ← h2]; exact (hloop e₁.val).symm
  have hyz₂ : y ≠ z₂ := by
    rcases he₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hloop e₂.val
    · rw [← h1, ← h2]; exact (hloop e₂.val).symm
  -- At least one of z₁, z₂ is not in y's (β, γ)-component
  have hnot_both : ¬ ((kempeGraph hloop φ β γ).Reachable y z₁ ∧
      (kempeGraph hloop φ β γ).Reachable y z₂) := by
    rintro ⟨hr1, hr2⟩
    exact maxDegTwo_not_three_endpoints (kempeGraph hloop φ β γ)
      (kempe_deg_le_two hloop φ β γ)
      hyz₁ hyz₂ hz12
      (kempe_deg_le_one_of_missing hloop φ β γ y (Or.inr hy))
      (kempe_deg_le_one_of_missing hloop φ β γ z₁ (Or.inl hz₁))
      (kempe_deg_le_one_of_missing hloop φ β γ z₂ (Or.inl hz₂))
      hr1 hr2
  have hdo : ∀ (z : Fin n) (e₁' : {e : Fin m // e ≠ e₀}),
      x ≠ z →
      ((ends e₁'.val).1 = y ∧ (ends e₁'.val).2 = z ∨ (ends e₁'.val).1 = z ∧ (ends e₁'.val).2 = y) →
      Missing φ x (φ.col e₁') → Missing φ z β →
      ¬ (kempeGraph hloop φ β γ).Reachable y z → False := by
    intro z e₁' hxz he₁' hα' hz' hnr_yz
    have hnb_x : ¬ Missing φ x β := fun hxβ =>
      fan3_missing_disjoint_x hloop hcrit φ hxz hxy e₁' he₁' hα' hy hxβ hz'
    have hng_x : ¬ Missing φ x γ := fun hxγ => by
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact not_extendable hcrit φ γ (h1.symm ▸ hxγ) (h2.symm ▸ hy)
      · exact not_extendable hcrit φ γ (h1.symm ▸ hy) (h2.symm ▸ hxγ)
    have hne_b : φ.col e₁' ≠ β := fun h => hnb_x (h ▸ hα')
    have hne_g : φ.col e₁' ≠ γ := fun h => hng_x (h ▸ hα')
    let φ' := swapComp hloop φ β γ z
    have hecol : φ'.col e₁' = φ.col e₁' := by
      dsimp only [φ', swapComp]; simp [hne_b, hne_g]
    have hα'' : Missing φ' x (φ'.col e₁') := by
      rw [hecol, swapComp_missing]; simp [hne_b, hne_g, hα']
    have hy'' : Missing φ' y γ := by
      rw [swapComp_missing]
      have hnr_zy : ¬ (kempeGraph hloop φ β γ).Reachable z y := fun h => hnr_yz h.symm
      simp [hnr_zy, hy]
    have hz'' : Missing φ' z γ := by
      rw [swapComp_missing]
      have hgb : γ ≠ β := fun h => fan3_missing_disjoint_y hcrit φ hxy e₁' he₁' hα' hy (h ▸ hz')
      simp [hgb, hz']
    exact fan3_missing_disjoint_y hcrit φ' hxy e₁' he₁' hα'' hy'' hz''
  by_cases hr1 : (kempeGraph hloop φ β γ).Reachable y z₁
  · exact hdo z₂ e₂ hxz₂ he₂ hα₂ hz₂ (fun hr2 => hnot_both ⟨hr1, hr2⟩)
  · exact hdo z₁ e₁ hxz₁ he₁ hα₁ hz₁ hr1

/-! #### Lemma 2.2(a): 4-vertex Kierstead path `K = (x, e₀, y, e₁, z, f, u)` with `|φ̄(y)| ≥ 2` -/

/-- Case 1 of Lemma 2.2(a): `φ(f) = γ ∈ φ̄(y)` and `α = φ(e₁) ∈ φ̄(u)`. -/
private lemma kierstead4_case1 (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) {e₀ : Fin m} (φ : PartCol ends e₀)
    {x y z u : Fin n} (hxu : x ≠ u) (hyu : y ≠ u)
    (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x)
    (e₁ f : {e : Fin m // e ≠ e₀})
    (he₁ : (ends e₁.val).1 = y ∧ (ends e₁.val).2 = z ∨ (ends e₁.val).1 = z ∧ (ends e₁.val).2 = y)
    (hf : (ends f.val).1 = z ∧ (ends f.val).2 = u ∨ (ends f.val).1 = u ∧ (ends f.val).2 = z)
    (hα : Missing φ x (φ.col e₁))
    (hγ : Missing φ y (φ.col f))
    (hu : Missing φ u (φ.col e₁)) : False := by
  classical
  let α := φ.col e₁
  let γ := φ.col f
  have hxy_ne : x ≠ y := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hloop e₀
    · rw [← h1, ← h2]; exact (hloop e₀).symm
  have hr_xy : (kempeGraph hloop φ α γ).Reachable x y :=
    kempe_connected_ends hloop hcrit φ hxy hα hγ
  have hadj1 : (kempeGraph hloop φ α γ).Adj y z := ⟨e₁, he₁, Or.inl rfl⟩
  have hadj2 : (kempeGraph hloop φ α γ).Adj z u := ⟨f, hf, Or.inr rfl⟩
  have hr_yu : (kempeGraph hloop φ α γ).Reachable y u := hadj1.reachable.trans hadj2.reachable
  exact maxDegTwo_not_three_endpoints (kempeGraph hloop φ α γ)
    (kempe_deg_le_two hloop φ α γ)
    hxy_ne hxu hyu
    (kempe_deg_le_one_of_missing hloop φ α γ x (Or.inl hα))
    (kempe_deg_le_one_of_missing hloop φ α γ y (Or.inr hγ))
    (kempe_deg_le_one_of_missing hloop φ α γ u (Or.inl hu))
    hr_xy (hr_xy.trans hr_yu)

/-- Case 2 of Lemma 2.2(a): `φ(f) = γ ∈ φ̄(y)` and `β ∈ φ̄(u) ∩ φ̄(y)`. -/
private lemma kierstead4_case2 (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) {e₀ : Fin m} (φ : PartCol ends e₀)
    {x y z u : Fin n} (hxu : x ≠ u) (hyu : y ≠ u)
    (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x)
    (e₁ f : {e : Fin m // e ≠ e₀})
    (he₁ : (ends e₁.val).1 = y ∧ (ends e₁.val).2 = z ∨ (ends e₁.val).1 = z ∧ (ends e₁.val).2 = y)
    (hf : (ends f.val).1 = z ∧ (ends f.val).2 = u ∨ (ends f.val).1 = u ∧ (ends f.val).2 = z)
    (hα : Missing φ x (φ.col e₁))
    (hγ : Missing φ y (φ.col f))
    {β : Fin (maxDegree ends)} (hyβ : Missing φ y β) (huβ : Missing φ u β) : False := by
  classical
  let α := φ.col e₁
  let γ := φ.col f
  have hxy_ne : x ≠ y := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hloop e₀
    · rw [← h1, ← h2]; exact (hloop e₀).symm
  have hr_xy : (kempeGraph hloop φ α β).Reachable x y :=
    kempe_connected_ends hloop hcrit φ hxy hα hyβ
  have hnr_yu : ¬ (kempeGraph hloop φ α β).Reachable y u := fun hru =>
    maxDegTwo_not_three_endpoints (kempeGraph hloop φ α β)
      (kempe_deg_le_two hloop φ α β)
      hxy_ne hxu hyu
      (kempe_deg_le_one_of_missing hloop φ α β x (Or.inl hα))
      (kempe_deg_le_one_of_missing hloop φ α β y (Or.inr hyβ))
      (kempe_deg_le_one_of_missing hloop φ α β u (Or.inr huβ))
      hr_xy (hr_xy.trans hru)
  have hnr_ux : ¬ (kempeGraph hloop φ α β).Reachable u x :=
    fun h => hnr_yu (hr_xy.symm.trans h.symm)
  have hnr_uy : ¬ (kempeGraph hloop φ α β).Reachable u y :=
    fun h => hnr_yu h.symm
  have hnr_uz : ¬ (kempeGraph hloop φ α β).Reachable u z := by
    intro h
    have hadj : (kempeGraph hloop φ α β).Adj y z := ⟨e₁, he₁, Or.inl rfl⟩
    exact hnr_uy (h.trans hadj.symm.reachable)
  have hγ_ne_α : γ ≠ α := fun h => by
    have hz1 : Incident ends e₁.val z := by rcases he₁ with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
    have hz2 : Incident ends f.val z := by rcases hf with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
    have hne : e₁ ≠ f := by
      intro heq; subst heq
      rcases he₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hloop e₁.val (h3.trans h2.symm)
      · exact hyu (h1.symm.trans h3)
      · exact hyu (h2.symm.trans h4)
      · exact hloop e₁.val (h1.trans h4.symm)
    exact φ.proper f e₁ z hne.symm hz2 hz1 h
  have hγ_ne_β : γ ≠ β := fun h =>
    huβ ⟨f, by rcases hf with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1, h⟩
  let φ' := swapComp hloop φ α β u
  have he₁_col : φ'.col e₁ = α := by
    dsimp only [φ', swapComp]
    have hnot : ¬ (kempeGraph hloop φ α β).Reachable u (ends e₁.val).1 := by
      rcases he₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · exact hnr_uy
      · exact hnr_uz
    simp [hnot, α]
  have hf_col : φ'.col f = γ := by
    dsimp only [φ', swapComp]
    have h1 : φ.col f ≠ α := hγ_ne_α
    have h2 : φ.col f ≠ β := hγ_ne_β
    simp [h1, h2, γ]
  have hα' : Missing φ' x (φ'.col e₁) := by
    rw [he₁_col, swapComp_missing]; simp [hnr_ux]; exact hα
  have hγ' : Missing φ' y (φ'.col f) := by
    rw [hf_col, swapComp_missing]; simp [hnr_uy]; exact hγ
  have hu' : Missing φ' u (φ'.col e₁) := by
    rw [he₁_col, swapComp_missing]; simp [huβ]
  exact kierstead4_case1 hloop hcrit φ' hxu hyu hxy e₁ f he₁ hf hα' hγ' hu'

/-- Case 3 of Lemma 2.2(a): `φ(f) = γ ∈ φ̄(y)` and `β ∈ φ̄(u) ∩ φ̄(x)` with `∃ δ ∈ φ̄(y), δ ≠ γ`. -/
private lemma kierstead4_case3 (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) {e₀ : Fin m} (φ : PartCol ends e₀)
    {x y z u : Fin n} (hxu : x ≠ u) (hyu : y ≠ u)
    (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x)
    (e₁ f : {e : Fin m // e ≠ e₀})
    (he₁ : (ends e₁.val).1 = y ∧ (ends e₁.val).2 = z ∨ (ends e₁.val).1 = z ∧ (ends e₁.val).2 = y)
    (hf : (ends f.val).1 = z ∧ (ends f.val).2 = u ∨ (ends f.val).1 = u ∧ (ends f.val).2 = z)
    (hα : Missing φ x (φ.col e₁))
    (hγ : Missing φ y (φ.col f))
    {δ : Fin (maxDegree ends)} (hyδ : Missing φ y δ) (hδγ : δ ≠ φ.col f)
    {β : Fin (maxDegree ends)} (hxβ : Missing φ x β) (huβ : Missing φ u β) : False := by
  classical
  by_cases hβα : β = φ.col e₁
  · exact kierstead4_case1 hloop hcrit φ hxu hyu hxy e₁ f he₁ hf hα hγ (hβα ▸ huβ)
  have hxy_ne : x ≠ y := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hloop e₀
    · rw [← h1, ← h2]; exact (hloop e₀).symm
  have hr_xy : (kempeGraph hloop φ β δ).Reachable x y :=
    kempe_connected_ends hloop hcrit φ hxy hxβ hyδ
  have hnr_yu : ¬ (kempeGraph hloop φ β δ).Reachable y u := fun hru =>
    maxDegTwo_not_three_endpoints (kempeGraph hloop φ β δ)
      (kempe_deg_le_two hloop φ β δ)
      hxy_ne hxu hyu
      (kempe_deg_le_one_of_missing hloop φ β δ x (Or.inl hxβ))
      (kempe_deg_le_one_of_missing hloop φ β δ y (Or.inr hyδ))
      (kempe_deg_le_one_of_missing hloop φ β δ u (Or.inl huβ))
      hr_xy (hr_xy.trans hru)
  have hnr_ux : ¬ (kempeGraph hloop φ β δ).Reachable u x :=
    fun h => hnr_yu (hr_xy.symm.trans h.symm)
  have hnr_uy : ¬ (kempeGraph hloop φ β δ).Reachable u y :=
    fun h => hnr_yu h.symm
  have hα_ne_δ : φ.col e₁ ≠ δ := fun h =>
    hyδ ⟨e₁, by rcases he₁ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2, h⟩
  have hγ_ne_β : φ.col f ≠ β := fun h =>
    huβ ⟨f, by rcases hf with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1, h⟩
  let φ' := swapComp hloop φ β δ u
  have he₁_col : φ'.col e₁ = φ.col e₁ := by
    dsimp only [φ', swapComp]; simp [Ne.symm hβα, hα_ne_δ]
  have hf_col : φ'.col f = φ.col f := by
    dsimp only [φ', swapComp]; simp [hγ_ne_β, Ne.symm hδγ]
  have hα' : Missing φ' x (φ'.col e₁) := by
    rw [he₁_col, swapComp_missing]; simp [hnr_ux, hα]
  have hγ' : Missing φ' y (φ'.col f) := by
    rw [hf_col, swapComp_missing]; simp [hnr_uy, hγ]
  have hyδ' : Missing φ' y δ := by
    rw [swapComp_missing]; simp [hnr_uy, hyδ]
  have huδ' : Missing φ' u δ := by
    rw [swapComp_missing]
    have hδβ : δ ≠ β := fun h => by
      subst h
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact not_extendable hcrit φ δ (h1.symm ▸ hxβ) (h2.symm ▸ hyδ)
      · exact not_extendable hcrit φ δ (h1.symm ▸ hyδ) (h2.symm ▸ hxβ)
    simp [hδβ, huβ]
  exact kierstead4_case2 hloop hcrit φ' hxu hyu hxy e₁ f he₁ hf hα' hγ' hyδ' huδ'

/-- Case 4 of Lemma 2.2(a): `φ(f) = γ ∈ φ̄(x)` and `β ∈ φ̄(u) ∩ φ̄(y)` with `∃ δ ∈ φ̄(y), δ ≠ β`. -/
private lemma kierstead4_case4 (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) {e₀ : Fin m} (φ : PartCol ends e₀)
    {x y z u : Fin n} (hxu : x ≠ u) (hyu : y ≠ u)
    (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x)
    (e₁ f : {e : Fin m // e ≠ e₀})
    (he₁ : (ends e₁.val).1 = y ∧ (ends e₁.val).2 = z ∨ (ends e₁.val).1 = z ∧ (ends e₁.val).2 = y)
    (hf : (ends f.val).1 = z ∧ (ends f.val).2 = u ∨ (ends f.val).1 = u ∧ (ends f.val).2 = z)
    (hα : Missing φ x (φ.col e₁))
    (hγ : Missing φ x (φ.col f))
    {β δ : Fin (maxDegree ends)} (hyβ : Missing φ y β) (hyδ : Missing φ y δ) (hδβ : δ ≠ β)
    (huβ : Missing φ u β) : False := by
  classical
  let γ := φ.col f
  have hxy_ne : x ≠ y := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hloop e₀
    · rw [← h1, ← h2]; exact (hloop e₀).symm
  have hr_xy : (kempeGraph hloop φ γ β).Reachable x y :=
    kempe_connected_ends hloop hcrit φ hxy hγ hyβ
  have hnr_yu : ¬ (kempeGraph hloop φ γ β).Reachable y u := fun hru =>
    maxDegTwo_not_three_endpoints (kempeGraph hloop φ γ β)
      (kempe_deg_le_two hloop φ γ β)
      hxy_ne hxu hyu
      (kempe_deg_le_one_of_missing hloop φ γ β x (Or.inl hγ))
      (kempe_deg_le_one_of_missing hloop φ γ β y (Or.inr hyβ))
      (kempe_deg_le_one_of_missing hloop φ γ β u (Or.inr huβ))
      hr_xy (hr_xy.trans hru)
  have hnr_ux : ¬ (kempeGraph hloop φ γ β).Reachable u x :=
    fun h => hnr_yu (hr_xy.symm.trans h.symm)
  have hnr_uy : ¬ (kempeGraph hloop φ γ β).Reachable u y :=
    fun h => hnr_yu h.symm
  have hα_ne_γ : φ.col e₁ ≠ γ := fun h => by
    have hz1 : Incident ends e₁.val z := by rcases he₁ with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
    have hz2 : Incident ends f.val z := by rcases hf with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
    have hne : e₁ ≠ f := by
      intro heq; subst heq
      rcases he₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hloop e₁.val (h3.trans h2.symm)
      · exact hyu (h1.symm.trans h3)
      · exact hyu (h2.symm.trans h4)
      · exact hloop e₁.val (h1.trans h4.symm)
    exact φ.proper e₁ f z hne hz1 hz2 h
  have hα_ne_β : φ.col e₁ ≠ β := fun h =>
    hyβ ⟨e₁, by rcases he₁ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2, h⟩
  let φ' := swapComp hloop φ γ β u
  have he₁_col : φ'.col e₁ = φ.col e₁ := by
    dsimp only [φ', swapComp]; simp [hα_ne_γ, hα_ne_β]
  have hf_col : φ'.col f = β := by
    dsimp only [φ', swapComp]
    have hrf : (kempeGraph hloop φ γ β).Reachable u (ends f.val).1 := by
      rcases hf with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hadj : (kempeGraph hloop φ γ β).Adj u z := ⟨f, Or.inr ⟨h1, h2⟩, Or.inl rfl⟩
        rw [h1]; exact hadj.reachable
      · rw [h1]
    simp [hrf, γ]
  have hα' : Missing φ' x (φ'.col e₁) := by
    rw [he₁_col, swapComp_missing]; simp [hnr_ux, hα]
  have hyf' : Missing φ' y (φ'.col f) := by
    rw [hf_col, swapComp_missing]; simp [hnr_uy, hyβ]
  have hyδ' : Missing φ' y δ := by
    rw [swapComp_missing]; simp [hnr_uy, hyδ]
  have hxγ' : Missing φ' x γ := by
    rw [swapComp_missing]; simp [hnr_ux]; exact hγ
  have huγ' : Missing φ' u γ := by
    rw [swapComp_missing]; simp [huβ]
  exact kierstead4_case3 hloop hcrit φ' hxu hyu hxy e₁ f he₁ hf hα' hyf' hyδ' (hf_col.symm ▸ hδβ) hxγ' huγ'

/-- Full Lemma 2.2(a) when `|φ̄(y)| ≥ 2`: for a 4-vertex Kierstead path `K = (x, e₀, y, e₁, z, f, u)`,
`φ̄(u)` is disjoint from `φ̄(x) ∪ φ̄(y)`. -/
private lemma kierstead4_missing_disjoint (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) {e₀ : Fin m} (φ : PartCol ends e₀)
    {x y z u : Fin n} (hxu : x ≠ u) (hyu : y ≠ u)
    (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x)
    (e₁ f : {e : Fin m // e ≠ e₀})
    (he₁ : (ends e₁.val).1 = y ∧ (ends e₁.val).2 = z ∨ (ends e₁.val).1 = z ∧ (ends e₁.val).2 = y)
    (hf : (ends f.val).1 = z ∧ (ends f.val).2 = u ∨ (ends f.val).1 = u ∧ (ends f.val).2 = z)
    (hα : Missing φ x (φ.col e₁))
    (hγ : Missing φ x (φ.col f) ∨ Missing φ y (φ.col f))
    {δ₁ δ₂ : Fin (maxDegree ends)} (hδ₁ : Missing φ y δ₁) (hδ₂ : Missing φ y δ₂) (hδ12 : δ₁ ≠ δ₂)
    {β : Fin (maxDegree ends)} (huβ : Missing φ u β)
    (hxyβ : Missing φ x β ∨ Missing φ y β) : False := by
  classical
  rcases hγ with hγx | hγy
  · rcases hxyβ with hxβ | hyβ
    · -- Case 5: swap (β, δ₁) on u's component to reduce to Case 4!
      have hxy_ne : x ≠ y := by
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hloop e₀
        · rw [← h1, ← h2]; exact (hloop e₀).symm
      have hr_xy : (kempeGraph hloop φ β δ₁).Reachable x y :=
        kempe_connected_ends hloop hcrit φ hxy hxβ hδ₁
      have hnr_yu : ¬ (kempeGraph hloop φ β δ₁).Reachable y u := fun hru =>
        maxDegTwo_not_three_endpoints (kempeGraph hloop φ β δ₁)
          (kempe_deg_le_two hloop φ β δ₁)
          hxy_ne hxu hyu
          (kempe_deg_le_one_of_missing hloop φ β δ₁ x (Or.inl hxβ))
          (kempe_deg_le_one_of_missing hloop φ β δ₁ y (Or.inr hδ₁))
          (kempe_deg_le_one_of_missing hloop φ β δ₁ u (Or.inl huβ))
          hr_xy (hr_xy.trans hru)
      have hnr_ux : ¬ (kempeGraph hloop φ β δ₁).Reachable u x :=
        fun h => hnr_yu (hr_xy.symm.trans h.symm)
      have hnr_uy : ¬ (kempeGraph hloop φ β δ₁).Reachable u y :=
        fun h => hnr_yu h.symm
      have hf_ne_β : φ.col f ≠ β := fun h =>
        huβ ⟨f, by rcases hf with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1, h⟩
      have hf_ne_δ₁ : φ.col f ≠ δ₁ := fun h => by
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact not_extendable hcrit φ δ₁ (h1.symm ▸ (h ▸ hγx)) (h2.symm ▸ hδ₁)
        · exact not_extendable hcrit φ δ₁ (h1.symm ▸ hδ₁) (h2.symm ▸ (h ▸ hγx))
      let φ' := swapComp hloop φ β δ₁ u
      have he₁_col : φ'.col e₁ = φ.col e₁ := by
        dsimp only [φ', swapComp]
        by_cases hαβ : φ.col e₁ = β
        · have hnr_uz : ¬ (kempeGraph hloop φ β δ₁).Reachable u z := by
            intro h
            have hadj : (kempeGraph hloop φ β δ₁).Adj y z := ⟨e₁, he₁, Or.inl hαβ⟩
            exact hnr_uy (h.trans hadj.symm.reachable)
          have hnot : ¬ (kempeGraph hloop φ β δ₁).Reachable u (ends e₁.val).1 := by
            rcases he₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
            · exact hnr_uy
            · exact hnr_uz
          simp [hnot]
        · have hαδ : φ.col e₁ ≠ δ₁ := fun h =>
            hδ₁ ⟨e₁, by rcases he₁ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2, h⟩
          simp [hαβ, hαδ]
      have hf_col : φ'.col f = φ.col f := by
        dsimp only [φ', swapComp]; simp [hf_ne_β, hf_ne_δ₁]
      have hα' : Missing φ' x (φ'.col e₁) := by
        rw [he₁_col, swapComp_missing]; simp [hnr_ux, hα]
      have hγ' : Missing φ' x (φ'.col f) := by
        rw [hf_col, swapComp_missing]; simp [hnr_ux, hγx]
      have hyδ₁' : Missing φ' y δ₁ := by
        rw [swapComp_missing]; simp [hnr_uy, hδ₁]
      have hyδ₂' : Missing φ' y δ₂ := by
        rw [swapComp_missing]; simp [hnr_uy, hδ₂]
      have huδ₁' : Missing φ' u δ₁ := by
        rw [swapComp_missing]
        have hδβ : δ₁ ≠ β := fun h => by
          subst h
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact not_extendable hcrit φ δ₁ (h1.symm ▸ hxβ) (h2.symm ▸ hδ₁)
          · exact not_extendable hcrit φ δ₁ (h1.symm ▸ hδ₁) (h2.symm ▸ hxβ)
        simp [hδβ, huβ]
      exact kierstead4_case4 hloop hcrit φ' hxu hyu hxy e₁ f he₁ hf hα' hγ' hyδ₁' hyδ₂' hδ12.symm huδ₁'
    · by_cases h1 : δ₁ = β
      · exact kierstead4_case4 hloop hcrit φ hxu hyu hxy e₁ f he₁ hf hα hγx hyβ hδ₂ (h1 ▸ hδ12.symm) huβ
      · exact kierstead4_case4 hloop hcrit φ hxu hyu hxy e₁ f he₁ hf hα hγx hyβ hδ₁ h1 huβ
  · rcases hxyβ with hxβ | hyβ
    · by_cases h1 : δ₁ = φ.col f
      · exact kierstead4_case3 hloop hcrit φ hxu hyu hxy e₁ f he₁ hf hα hγy hδ₂ (h1 ▸ hδ12.symm) hxβ huβ
      · exact kierstead4_case3 hloop hcrit φ hxu hyu hxy e₁ f he₁ hf hα hγy hδ₁ h1 hxβ huβ
    · exact kierstead4_case2 hloop hcrit φ hxu hyu hxy e₁ f he₁ hf hα hγy hyβ huβ

end FanAndKierstead

/-! ### Part 4: Counting missing colors and Corollary 2.4 -/

section Corollary24

variable {n m : ℕ} {ends : Ends n m}

/-- Finset of colors missing at `v` under partial coloring `φ` of `G - e₀`. -/
private noncomputable def missSet {e₀ : Fin m} (φ : PartCol ends e₀) (v : Fin n) :
    Finset (Fin (maxDegree ends)) :=
  Finset.univ.filter fun c => Missing φ v c

private lemma mem_missSet {e₀ : Fin m} (φ : PartCol ends e₀) (v : Fin n) (c : Fin (maxDegree ends)) :
    c ∈ missSet φ v ↔ Missing φ v c := by
  simp [missSet]

private lemma card_missSet (_hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e₀ : Fin m}
    (φ : PartCol ends e₀) (v : Fin n) :
    (missSet φ v).card =
      if Incident ends e₀ v then maxDegree ends + 1 - deg ends v else maxDegree ends - deg ends v := by
  let inc : Finset (Fin m) := Finset.univ.filter fun e => Incident ends e v
  let inc' : Finset (Fin m) := inc.erase e₀
  let pres : Finset (Fin (maxDegree ends)) := Finset.univ.filter fun c => Present φ v c
  have hcomp : (missSet φ v).card + pres.card = maxDegree ends := by
    have hdisj : Disjoint (missSet φ v) pres := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      have h1 : Missing φ v c := (mem_missSet φ v c).mp hc1
      have h2 : Present φ v c := (Finset.mem_filter.mp hc2).2
      exact h1 h2
    have hunion : missSet φ v ∪ pres = Finset.univ := by
      ext c
      simp only [Finset.mem_union, mem_missSet, pres, Finset.mem_filter, Finset.mem_univ, true_and,
        Missing, iff_true]
      exact em' (Present φ v c)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpres_card : pres.card = inc'.card := by
    let f : {e : Fin m // e ∈ inc'} → Fin (maxDegree ends) :=
      fun e => φ.col ⟨e.val, (Finset.mem_erase.mp e.property).1⟩
    have hinj : Function.Injective f := by
      intro e₁ e₂ heq
      by_contra hne
      have hne' : (⟨e₁.val, (Finset.mem_erase.mp e₁.property).1⟩ : {e : Fin m // e ≠ e₀}) ≠
          ⟨e₂.val, (Finset.mem_erase.mp e₂.property).1⟩ :=
        fun h => hne (Subtype.ext (congrArg (fun a : {e : Fin m // e ≠ e₀} => a.val) h))
      have hi1 : Incident ends e₁.val v := (Finset.mem_filter.mp (Finset.mem_erase.mp e₁.property).2).2
      have hi2 : Incident ends e₂.val v := (Finset.mem_filter.mp (Finset.mem_erase.mp e₂.property).2).2
      exact φ.proper _ _ v hne' hi1 hi2 heq
    have himg : Finset.univ.image f = pres := by
      ext c
      rw [Finset.mem_image]
      change (∃ a ∈ Finset.univ, f a = c) ↔ c ∈ Finset.univ.filter (fun c => Present φ v c)
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Present]
      constructor
      · rintro ⟨⟨e, he⟩, rfl⟩
        exact ⟨⟨e, (Finset.mem_erase.mp he).1⟩, (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2, rfl⟩
      · rintro ⟨⟨e, hne⟩, hiv, rfl⟩
        exact ⟨⟨e, Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv⟩⟩⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  have hdeg_le : deg ends v ≤ maxDegree ends := deg_le_maxDegree ends v
  have hinc_card : inc.card = deg ends v := rfl
  split_ifs with hv
  · have hmem : e₀ ∈ inc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hcard : inc'.card + 1 = deg ends v := by
      rw [← hinc_card]; exact Finset.card_erase_add_one hmem
    omega
  · have hnot : e₀ ∉ inc := by simp [inc, hv]
    have hcard : inc'.card = deg ends v := by
      dsimp only [inc']
      rw [← hinc_card, Finset.erase_eq_of_notMem hnot]
    omega

/-- Corollary 2.4 (parts (a) for `d(y) < Δ` and (b)) on `Ends n m`. -/
private theorem corollary_2_4 (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) {x y : Fin n} (e₀ : Fin m)
    (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x) :
    ∃ Z : Finset (Fin n),
      (∀ z ∈ Z, z ≠ x ∧ z ≠ y ∧ 0 < mult ends y z) ∧
      maxDegree ends + 1 - deg ends x ≤ ∑ z ∈ Z, mult ends y z ∧
      (maxDegree ends * Z.card + maxDegree ends + 2 ≤
        (∑ z ∈ Z, deg ends z) + deg ends x + deg ends y) ∧
      (deg ends y < maxDegree ends → ∀ z ∈ Z,
        2 * maxDegree ends + 2 - deg ends x - deg ends y ≤
          (Finset.univ.filter fun f : Fin m =>
            Incident ends f z ∧
              (otherEnd ends f z = x ∨ otherEnd ends f z = y ∨
                2 * maxDegree ends + 2 ≤ deg ends (otherEnd ends f z) + deg ends x + deg ends y)).card) := by
  classical
  obtain ⟨φ⟩ := exists_partCol hcrit e₀
  have hxy_ne : x ≠ y := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hloop e₀
    · rw [← h1, ← h2]; exact (hloop e₀).symm
  have hix : Incident ends e₀ x := by rcases hxy with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
  have hiy : Incident ends e₀ y := by rcases hxy with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
  have hmx : (missSet φ x).card = maxDegree ends + 1 - deg ends x := by
    rw [card_missSet hloop φ x, if_pos hix]
  have hmy : (missSet φ y).card = maxDegree ends + 1 - deg ends y := by
    rw [card_missSet hloop φ y, if_pos hiy]
  have hdx_le : deg ends x ≤ maxDegree ends := deg_le_maxDegree ends x
  have hdy_le : deg ends y ≤ maxDegree ends := deg_le_maxDegree ends y
  have hy_has_miss : ∃ γ, Missing φ y γ := by
    have hpos : 0 < (missSet φ y).card := by omega
    obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hpos
    exact ⟨γ, (mem_missSet φ y γ).mp hγ⟩
  obtain ⟨γ₀, hγ₀⟩ := hy_has_miss
  -- Edges at y with color in missSet φ x
  let Fy : Finset (Fin m) := Finset.univ.filter fun e =>
    ∃ (hne : e ≠ e₀), Incident ends e y ∧ Missing φ x (φ.col ⟨e, hne⟩)
  let Z : Finset (Fin n) := Fy.image (fun e => otherEnd ends e y)
  have hFy_not_x : ∀ e ∈ Fy, otherEnd ends e y ≠ x := by
    intro e he hox
    obtain ⟨hne, hey, hmiss⟩ := (Finset.mem_filter.mp he).2
    have hex : Incident ends e x := hox ▸ otherEnd_incident ends hey
    exact hmiss ⟨⟨e, hne⟩, hex, rfl⟩
  have hFy_card : (missSet φ x).card ≤ Fy.card := by
    -- Every α ∈ missSet φ x is present at y (since missing_disjoint_ends), giving a distinct edge in Fy
    have hpres_y : ∀ α ∈ missSet φ x, Present φ y α := by
      intro α hα
      by_contra hn
      have hαx : Missing φ x α := (mem_missSet φ x α).mp hα
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact not_extendable hcrit φ α (h1.symm ▸ hαx) (h2.symm ▸ hn)
      · exact not_extendable hcrit φ α (h1.symm ▸ hn) (h2.symm ▸ hαx)
    let f : {α // α ∈ missSet φ x} → Fin m := fun α => (Classical.choose (hpres_y α.1 α.2)).val
    have hf_mem : ∀ α : {α // α ∈ missSet φ x}, f α ∈ Fy := by
      intro α
      have hspec := Classical.choose_spec (hpres_y α.1 α.2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose (hpres_y α.1 α.2)).property,
        hspec.1, ?_⟩
      rw [hspec.2]
      exact (mem_missSet φ x α.1).mp α.2
    have hf_inj : Function.Injective f := by
      intro α₁ α₂ heq
      have h1 := Classical.choose_spec (hpres_y α₁.1 α₁.2)
      have h2 := Classical.choose_spec (hpres_y α₂.1 α₂.2)
      have hsub : Classical.choose (hpres_y α₁.1 α₁.2) = Classical.choose (hpres_y α₂.1 α₂.2) :=
        Subtype.ext heq
      exact Subtype.ext (h1.2.symm.trans ((congrArg φ.col hsub).trans h2.2))
    have hsub : Finset.univ.image f ⊆ Fy := by
      intro e he
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp he
      exact hf_mem α
    calc (missSet φ x).card = (Finset.univ : Finset {α // α ∈ missSet φ x}).card := by
          simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ Fy.card := Finset.card_le_card hsub
  have hZ_spec : ∀ z ∈ Z, ∃ (e₁ : {e : Fin m // e ≠ e₀}),
      ((ends e₁.val).1 = y ∧ (ends e₁.val).2 = z ∨ (ends e₁.val).1 = z ∧ (ends e₁.val).2 = y) ∧
      Missing φ x (φ.col e₁) ∧ z ≠ x ∧ z ≠ y := by
    intro z hz
    obtain ⟨e, heFy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hne, hey, hmiss⟩ := (Finset.mem_filter.mp heFy).2
    refine ⟨⟨e, hne⟩, ?_, hmiss, hFy_not_x e heFy, otherEnd_ne ends hloop hey⟩
    unfold otherEnd
    rcases hey with h1 | h2
    · exact Or.inl ⟨h1, by simp [h1]⟩
    · have hne' : (ends e).1 ≠ y := by rw [← h2]; exact hloop e
      exact Or.inr ⟨by simp [hne'], h2⟩
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · -- (1) z ≠ x, z ≠ y, 0 < mult ends y z
    intro z hz
    obtain ⟨e₁, he₁, _, hzx, hzy⟩ := hZ_spec z hz
    refine ⟨hzx, hzy, ?_⟩
    unfold mult
    exact Finset.card_pos.mpr ⟨e₁.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩⟩
  · -- (2) Δ + 1 - deg x ≤ ∑ z ∈ Z, mult y z
    have hFy_le : Fy.card ≤ ∑ z ∈ Z, mult ends y z := by
      have hsub : Fy ⊆ Z.biUnion fun z => Finset.univ.filter fun e =>
          ((ends e).1 = y ∧ (ends e).2 = z) ∨ ((ends e).1 = z ∧ (ends e).2 = y) := by
        intro e he
        obtain ⟨_, hey, _⟩ := (Finset.mem_filter.mp he).2
        refine Finset.mem_biUnion.mpr ⟨otherEnd ends e y, Finset.mem_image_of_mem _ he, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold otherEnd
        rcases hey with h1 | h2
        · exact Or.inl ⟨h1, by simp [h1]⟩
        · have hne' : (ends e).1 ≠ y := by rw [← h2]; exact hloop e
          exact Or.inr ⟨by simp [hne'], h2⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    omega
  · -- (3) Degree sum bound from pairwise disjointness of missSet on Z ∪ {x, y}
    let S : Finset (Fin n) := insert x (insert y Z)
    have hx_not : x ∉ insert y Z := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨hxy_ne, fun hxZ => ?_⟩
      obtain ⟨_, _, _, hzx, _⟩ := hZ_spec x hxZ
      exact hzx rfl
    have hy_not : y ∉ Z := by
      intro hyZ
      obtain ⟨_, _, _, _, hzy⟩ := hZ_spec y hyZ
      exact hzy rfl
    have hpw : (S : Set (Fin n)).PairwiseDisjoint (missSet φ) := by
      intro u hu v hv huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hcu hcv
      have hmu : Missing φ u c := (mem_missSet φ u c).mp hcu
      have hmv : Missing φ v c := (mem_missSet φ v c).mp hcv
      simp only [Finset.mem_coe, S, Finset.mem_insert] at hu hv
      rcases hu with rfl | rfl | huZ <;> rcases hv with rfl | rfl | hvZ
      · exact huv rfl
      · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact not_extendable hcrit φ c (h1.symm ▸ hmu) (h2.symm ▸ hmv)
        · exact not_extendable hcrit φ c (h1.symm ▸ hmv) (h2.symm ▸ hmu)
      · obtain ⟨e₁, he₁, hα, hzx, _⟩ := hZ_spec v hvZ
        exact fan3_missing_disjoint_x hloop hcrit φ hzx.symm hxy e₁ he₁ hα hγ₀ hmu hmv
      · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact not_extendable hcrit φ c (h1.symm ▸ hmv) (h2.symm ▸ hmu)
        · exact not_extendable hcrit φ c (h1.symm ▸ hmu) (h2.symm ▸ hmv)
      · exact huv rfl
      · obtain ⟨e₁, he₁, hα, _, _⟩ := hZ_spec v hvZ
        exact fan3_missing_disjoint_y hcrit φ hxy e₁ he₁ hα hmu hmv
      · obtain ⟨e₁, he₁, hα, hzx, _⟩ := hZ_spec u huZ
        exact fan3_missing_disjoint_x hloop hcrit φ hzx.symm hxy e₁ he₁ hα hγ₀ hmv hmu
      · obtain ⟨e₁, he₁, hα, _, _⟩ := hZ_spec u huZ
        exact fan3_missing_disjoint_y hcrit φ hxy e₁ he₁ hα hmv hmu
      · obtain ⟨e₁, he₁, hα₁, hzx₁, _⟩ := hZ_spec u huZ
        obtain ⟨e₂, he₂, hα₂, hzx₂, _⟩ := hZ_spec v hvZ
        exact fan_missing_disjoint_distinct hloop hcrit φ hzx₁.symm hzx₂.symm huv hxy e₁ e₂ he₁ he₂ hα₁ hα₂ hγ₀ hmu hmv
    have hsum_le : ∑ v ∈ S, (missSet φ v).card ≤ maxDegree ends := by
      rw [← Finset.card_biUnion hpw]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    rw [Finset.sum_insert hx_not, Finset.sum_insert hy_not, hmx, hmy] at hsum_le
    have hZ_miss : ∀ z ∈ Z, (missSet φ z).card = maxDegree ends - deg ends z := by
      intro z hz
      obtain ⟨_, _, _, hzx, hzy⟩ := hZ_spec z hz
      have hni : ¬ Incident ends e₀ z := by
        rintro (h | h) <;> rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hzx (h.symm.trans h1)
        · exact hzy (h.symm.trans h1)
        · exact hzy (h.symm.trans h2)
        · exact hzx (h.symm.trans h2)
      rw [card_missSet hloop φ z, if_neg hni]
    have hsumZ : ∑ z ∈ Z, (missSet φ z).card + ∑ z ∈ Z, deg ends z = maxDegree ends * Z.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ z ∈ Z, ((missSet φ z).card + deg ends z)
          = ∑ z ∈ Z, maxDegree ends := by
            apply Finset.sum_congr rfl; intro z hz
            rw [hZ_miss z hz]
            have := deg_le_maxDegree ends z
            omega
        _ = maxDegree ends * Z.card := by simp [Nat.mul_comm]
    omega
  · -- (4) Part (a) when deg y < Δ: every z ∈ Z has ≥ 2Δ + 2 - deg x - deg y edges to {x, y} ∪ {u | deg u + deg x + deg y ≥ 2Δ + 2}
    intro hdy_lt z hz
    obtain ⟨e₁, he₁, hα, hzx, hzy⟩ := hZ_spec z hz
    have hmy2 : 2 ≤ (missSet φ y).card := by omega
    obtain ⟨δ₁, hδ₁m, δ₂, hδ₂m, hδ12⟩ := Finset.one_lt_card.mp (by omega : 1 < (missSet φ y).card)
    have hδ₁ : Missing φ y δ₁ := (mem_missSet φ y δ₁).mp hδ₁m
    have hδ₂ : Missing φ y δ₂ := (mem_missSet φ y δ₂).mp hδ₂m
    let U : Finset (Fin (maxDegree ends)) := missSet φ x ∪ missSet φ y
    have hdisj_xy : Disjoint (missSet φ x) (missSet φ y) := by
      rw [Finset.disjoint_left]
      intro c hcx hcy
      have hmx' := (mem_missSet φ x c).mp hcx
      have hmy' := (mem_missSet φ y c).mp hcy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact not_extendable hcrit φ c (h1.symm ▸ hmx') (h2.symm ▸ hmy')
      · exact not_extendable hcrit φ c (h1.symm ▸ hmy') (h2.symm ▸ hmx')
    have hU_card : U.card = 2 * maxDegree ends + 2 - deg ends x - deg ends y := by
      rw [Finset.card_union_of_disjoint hdisj_xy, hmx, hmy]
      omega
    -- Every c ∈ U is present at z (since fan3_missing_disjoint_x and fan3_missing_disjoint_y)
    have hpres_z : ∀ c ∈ U, Present φ z c := by
      intro c hc
      by_contra hmz
      rcases Finset.mem_union.mp hc with hcx | hcy
      · exact fan3_missing_disjoint_x hloop hcrit φ hzx.symm hxy e₁ he₁ hα hγ₀
          ((mem_missSet φ x c).mp hcx) hmz
      · exact fan3_missing_disjoint_y hcrit φ hxy e₁ he₁ hα
          ((mem_missSet φ y c).mp hcy) hmz
    let g : {c // c ∈ U} → Fin m := fun c => (Classical.choose (hpres_z c.1 c.2)).val
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ heq
      have h1 := Classical.choose_spec (hpres_z c₁.1 c₁.2)
      have h2 := Classical.choose_spec (hpres_z c₂.1 c₂.2)
      have hsub : Classical.choose (hpres_z c₁.1 c₁.2) = Classical.choose (hpres_z c₂.1 c₂.2) :=
        Subtype.ext heq
      exact Subtype.ext (h1.2.symm.trans ((congrArg φ.col hsub).trans h2.2))
    have hg_mem : ∀ c : {c // c ∈ U}, g c ∈ Finset.univ.filter fun f : Fin m =>
        Incident ends f z ∧
          (otherEnd ends f z = x ∨ otherEnd ends f z = y ∨
            2 * maxDegree ends + 2 ≤ deg ends (otherEnd ends f z) + deg ends x + deg ends y) := by
      intro c
      let f := Classical.choose (hpres_z c.1 c.2)
      have hspec := Classical.choose_spec (hpres_z c.1 c.2)
      have hfz : Incident ends f.val z := hspec.1
      have hfc : φ.col f = c.1 := hspec.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz, ?_⟩
      set u := otherEnd ends f.val z
      by_cases hux : u = x
      · exact Or.inl hux
      · by_cases huy : u = y
        · exact Or.inr (Or.inl huy)
        · right; right
          have hfu : (ends f.val).1 = z ∧ (ends f.val).2 = u ∨ (ends f.val).1 = u ∧ (ends f.val).2 = z := by
            dsimp only [u, otherEnd]
            rcases hfz with h1 | h2
            · exact Or.inl ⟨h1, by simp [h1]⟩
            · have hne' : (ends f.val).1 ≠ z := by rw [← h2]; exact hloop f.val
              exact Or.inr ⟨by simp [hne'], h2⟩
          have hγ : Missing φ x (φ.col f) ∨ Missing φ y (φ.col f) := by
            rw [hfc]
            rcases Finset.mem_union.mp c.2 with hcx | hcy
            · exact Or.inl ((mem_missSet φ x c.1).mp hcx)
            · exact Or.inr ((mem_missSet φ y c.1).mp hcy)
          have hdisj_u : Disjoint (missSet φ u) U := by
            rw [Finset.disjoint_left]
            intro β hβu hβU
            have hxyβ : Missing φ x β ∨ Missing φ y β := by
              rcases Finset.mem_union.mp hβU with hx' | hy'
              · exact Or.inl ((mem_missSet φ x β).mp hx')
              · exact Or.inr ((mem_missSet φ y β).mp hy')
            exact kierstead4_missing_disjoint hloop hcrit φ (Ne.symm hux) (Ne.symm huy)
              hxy e₁ f he₁ hfu hα hγ hδ₁ hδ₂ hδ12 ((mem_missSet φ u β).mp hβu) hxyβ
          have hni_u : ¬ Incident ends e₀ u := by
            rintro (h | h) <;> rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hux (h.symm.trans h1)
            · exact huy (h.symm.trans h1)
            · exact huy (h.symm.trans h2)
            · exact hux (h.symm.trans h2)
          have hmu_card : (missSet φ u).card = maxDegree ends - deg ends u := by
            rw [card_missSet hloop φ u, if_neg hni_u]
          have htot : (missSet φ u).card + U.card ≤ maxDegree ends := by
            rw [← Finset.card_union_of_disjoint hdisj_u]
            exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
          have hdu_le := deg_le_maxDegree ends u
          omega
    calc 2 * maxDegree ends + 2 - deg ends x - deg ends y
        = U.card := hU_card.symm
      _ = (Finset.univ : Finset {c // c ∈ U}).card := by simp
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ _ := Finset.card_le_card (by
          intro f hf; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hf; exact hg_mem c)

end Corollary24

/-! ### Part 5: Test case Δ = 3 (complete discharging proof) -/

section DeltaThree

variable {n m : ℕ} {ends : Ends n m}

/-- At Δ = 3, every 3-vertex has at most one 2-neighbor (and multiplicity 1 to it). -/
private lemma delta3_three_at_most_one_two (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) (h3 : maxDegree ends = 3)
    {y : Fin n} (hdy : deg ends y = 3)
    {x : Fin n} (hdx : deg ends x = 2) (e₀ : Fin m)
    (hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x) :
    (Finset.univ.filter fun e : Fin m => Incident ends e y ∧ deg ends (otherEnd ends e y) < 3).card = 1 := by
  classical
  obtain ⟨Z, hZne, hZedges, hZsum, _⟩ := corollary_2_4 hloop hcrit e₀ hxy
  -- Every z ∈ Z has deg z = 3 (since 3*|Z| + 3 + 2 ≤ ∑ deg + 2 + 3 => 3*|Z| ≤ ∑ deg)
  have hZdeg : ∀ z ∈ Z, deg ends z = 3 := by
    intro z hz
    have hle : ∀ w ∈ Z, deg ends w ≤ 3 := fun w _ => h3 ▸ deg_le_maxDegree ends w
    have hsum_le : ∑ w ∈ Z, deg ends w ≤ 3 * Z.card := by
      calc ∑ w ∈ Z, deg ends w ≤ ∑ _w ∈ Z, 3 := Finset.sum_le_sum hle
        _ = 3 * Z.card := by simp [Nat.mul_comm]
    have hsum_ge : 3 * Z.card ≤ ∑ w ∈ Z, deg ends w := by
      rw [h3] at hZsum
      omega
    by_contra hne
    have hlt : deg ends z < 3 := by have := hle z hz; omega
    have hstrict : ∑ w ∈ Z, deg ends w < ∑ _w ∈ Z, 3 :=
      Finset.sum_lt_sum hle ⟨z, hz, hlt⟩
    simp only [Finset.sum_const, smul_eq_mul] at hstrict
    omega
  -- Edges from y to Z are disjoint from edges from y to deg < 3 vertices, and there are ≥ 2 of them!
  let Ez : Finset (Fin m) := Finset.univ.filter fun e => Incident ends e y ∧ otherEnd ends e y ∈ Z
  let Elow : Finset (Fin m) := Finset.univ.filter fun e => Incident ends e y ∧ deg ends (otherEnd ends e y) < 3
  have hEz_ge : 2 ≤ Ez.card := by
    have hsum_eq : ∑ z ∈ Z, mult ends y z = Ez.card := by
      have hbi : Ez = Z.biUnion fun z => Finset.univ.filter fun e =>
          ((ends e).1 = y ∧ (ends e).2 = z) ∨ ((ends e).1 = z ∧ (ends e).2 = y) := by
        ext e
        simp only [Ez, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨hey, hoz⟩
          refine ⟨otherEnd ends e y, hoz, ?_⟩
          unfold otherEnd
          rcases hey with h1 | h2
          · exact Or.inl ⟨h1, by simp [h1]⟩
          · have hne' : (ends e).1 ≠ y := by rw [← h2]; exact hloop e
            exact Or.inr ⟨by simp [hne'], h2⟩
        · rintro ⟨z, hz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨Or.inl h1, by simp [otherEnd, h1, h2, hz]⟩
          · have hne' : z ≠ y := by rw [← h1, ← h2]; exact hloop e
            exact ⟨Or.inr h2, by simp [otherEnd, h1, hne', hz]⟩
      have hpw : (Z : Set (Fin n)).PairwiseDisjoint fun z => Finset.univ.filter fun e =>
          ((ends e).1 = y ∧ (ends e).2 = z) ∨ ((ends e).1 = z ∧ (ends e).2 = y) := by
        intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact hne (a2.symm.trans b2)
        · exact hloop e (a1.trans b2.symm)
        · exact hloop e (b1.trans a2.symm)
        · exact hne (a1.symm.trans b1)
      rw [hbi, Finset.card_biUnion hpw]
      rfl
    omega
  have hdisj : Disjoint Ez Elow := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (Finset.mem_filter.mp he1).2
    have h2 := (Finset.mem_filter.mp he2).2
    have := hZdeg _ h1.2
    omega
  have hsub : Ez ∪ Elow ⊆ Finset.univ.filter fun e => Incident ends e y := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
  have htot : Ez.card + Elow.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans (by exact le_of_eq hdy)
  have hpos : 1 ≤ Elow.card := by
    refine Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rcases hxy with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
    · have hox : otherEnd ends e₀ y = x := by
        unfold otherEnd
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hne' : x ≠ y := by rw [← h1, ← h2]; exact hloop e₀
          simp [h1, hne']
        · simp [h1, h2]
      rw [hox]; omega
  change Elow.card = 1
  omega

/-- Complete proof of H1 for Δ = 3: `8 * n ≤ 6 * m`. -/
theorem delta_three_bound (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) (h3 : maxDegree ends = 3) :
    (2 * maxDegree ends + 2) * n ≤ 6 * m := by
  classical
  -- Count edges between degree-2 vertices and degree-3 vertices:
  -- Each deg-2 vertex has 2 edges to deg-3 vertices; each deg-3 vertex has ≤ 1 edge to deg-2 vertices!
  let V2 : Finset (Fin n) := Finset.univ.filter fun v => deg ends v = 2
  let V3 : Finset (Fin n) := Finset.univ.filter fun v => deg ends v = 3
  have hpart : V2.card + V3.card = n := by
    have hdisj : Disjoint V2 V3 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [V2, V3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hunion : V2 ∪ V3 = Finset.univ := by
      ext v
      simp only [Finset.mem_union, V2, V3, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hmin := min_deg ends hloop hcrit v
      have hmax := h3 ▸ deg_le_maxDegree ends v
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum : 2 * V2.card + 3 * V3.card = 2 * m := by
    rw [← sum_deg ends hloop]
    have hdisj : Disjoint V2 V3 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [V2, V3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hunion : V2 ∪ V3 = Finset.univ := by
      ext v
      simp only [Finset.mem_union, V2, V3, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hmin := min_deg ends hloop hcrit v
      have hmax := h3 ▸ deg_le_maxDegree ends v
      omega
    rw [← hunion, Finset.sum_union hdisj]
    have h2 : ∑ v ∈ V2, deg ends v = 2 * V2.card := by
      calc ∑ v ∈ V2, deg ends v = ∑ _v ∈ V2, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = 2 * V2.card := by simp [Nat.mul_comm]
    have h3s : ∑ v ∈ V3, deg ends v = 3 * V3.card := by
      calc ∑ v ∈ V3, deg ends v = ∑ _v ∈ V3, 3 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = 3 * V3.card := by simp [Nat.mul_comm]
    rw [h2, h3s]
  -- Double count cross edges E23 between V2 and V3: 2 * V2.card ≤ V3.card!
  let E23 : Finset (Fin m) := Finset.univ.filter fun e =>
    (deg ends (ends e).1 = 2 ∧ deg ends (ends e).2 = 3) ∨
    (deg ends (ends e).1 = 3 ∧ deg ends (ends e).2 = 2)
  have hE23_from2 : 2 * V2.card = E23.card := by
    have hbi : E23 = V2.biUnion fun v => Finset.univ.filter fun e => Incident ends e v := by
      ext e
      dsimp only [E23, V2]
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact ⟨(ends e).1, h1, Or.inl rfl⟩
        · exact ⟨(ends e).2, h2, Or.inr rfl⟩
      · rintro ⟨v, hv2, hinc⟩
        rcases hinc with rfl | rfl
        · have hb := edge_deg_bound ends hloop hcrit e
          have hm1 : 1 ≤ mult ends (ends e).1 (ends e).2 :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩⟩
          have hd2 := h3 ▸ deg_le_maxDegree ends (ends e).2
          exact Or.inl ⟨hv2, by omega⟩
        · have hb := edge_deg_bound ends hloop hcrit e
          have hm1 : 1 ≤ mult ends (ends e).1 (ends e).2 :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩⟩
          have hd1 := h3 ▸ deg_le_maxDegree ends (ends e).1
          exact Or.inr ⟨by omega, hv2⟩
    have hpw : (V2 : Set (Fin n)).PairwiseDisjoint fun v => Finset.univ.filter fun e => Incident ends e v := by
      intro u hu v hv huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e heu hev
      have hu2 : deg ends u = 2 := (Finset.mem_filter.mp hu).2
      have hv2 : deg ends v = 2 := (Finset.mem_filter.mp hv).2
      have hiu : Incident ends e u := (Finset.mem_filter.mp heu).2
      have hiv : Incident ends e v := (Finset.mem_filter.mp hev).2
      have hb := edge_deg_bound ends hloop hcrit e
      have hm1 : 1 ≤ mult ends (ends e).1 (ends e).2 :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩⟩
      rcases hiu with h1 | h1 <;> rcases hiv with h2 | h2
      · exact huv (h1.symm.trans h2)
      · rw [h1, h2] at hm1 hb; rw [hu2, hv2, h3] at hb; omega
      · rw [h1, h2] at hm1 hb; rw [hu2, hv2, h3] at hb; omega
      · exact huv (h1.symm.trans h2)
    rw [hbi, Finset.card_biUnion hpw]
    calc 2 * V2.card = ∑ _v ∈ V2, 2 := by simp [Nat.mul_comm]
      _ = ∑ v ∈ V2, (Finset.univ.filter fun e => Incident ends e v).card := by
        apply Finset.sum_congr rfl; intro v hv
        exact ((Finset.mem_filter.mp hv).2).symm
  have hE23_from3 : E23.card ≤ V3.card := by
    have hsub : E23 ⊆ V3.biUnion fun y => Finset.univ.filter fun e =>
        Incident ends e y ∧ deg ends (otherEnd ends e y) < 3 := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Finset.mem_biUnion.mpr ⟨(ends e).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl, ?_⟩
        have hne' : (ends e).1 ≠ (ends e).2 := hloop e
        simp [otherEnd, hne', h1]
      · refine Finset.mem_biUnion.mpr ⟨(ends e).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, ?_⟩
        simp [otherEnd, h2]
    calc E23.card ≤ ∑ y ∈ V3, (Finset.univ.filter fun e =>
            Incident ends e y ∧ deg ends (otherEnd ends e y) < 3).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ V3, 1 := by
          apply Finset.sum_le_sum; intro y hy
          have hdy : deg ends y = 3 := (Finset.mem_filter.mp hy).2
          by_cases hne : (Finset.univ.filter fun e : Fin m =>
              Incident ends e y ∧ deg ends (otherEnd ends e y) < 3).Nonempty
          · obtain ⟨e₀, he₀⟩ := hne
            have h1 := (Finset.mem_filter.mp he₀).2
            set x := otherEnd ends e₀ y
            have hdx : deg ends x = 2 := by
              have hmin := min_deg ends hloop hcrit x
              omega
            have hxy : (ends e₀).1 = x ∧ (ends e₀).2 = y ∨ (ends e₀).1 = y ∧ (ends e₀).2 = x := by
              dsimp only [x, otherEnd]
              rcases h1.1 with ha | hb
              · exact Or.inr ⟨ha, by simp [ha]⟩
              · have hne' : (ends e₀).1 ≠ y := by rw [← hb]; exact hloop e₀
                exact Or.inl ⟨by simp [hne'], hb⟩
            exact le_of_eq (delta3_three_at_most_one_two hloop hcrit h3 hdy hdx e₀ hxy)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = V3.card := by simp
  rw [h3]
  omega

end DeltaThree

/-! ### Part 6: Discharging helpers and Section 4 cases `Δ ∈ {4, 5, 6, 7, 8}` -/

section Discharging

variable {n m : ℕ} {ends : Ends n m}

private lemma mult_symm (u v : Fin n) : mult ends u v = mult ends v u := by
  unfold mult
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact or_comm

private lemma mult_self_eq_zero (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (v : Fin n) :
    mult ends v v = 0 := by
  unfold mult
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hloop e (h1.trans h2.symm)

private lemma exists_edge_of_mult_pos {u v : Fin n} (h : 0 < mult ends u v) :
    ∃ e : Fin m, (ends e).1 = u ∧ (ends e).2 = v ∨ (ends e).1 = v ∧ (ends e).2 = u := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp h
  exact ⟨e, (Finset.mem_filter.mp he).2⟩

private lemma edge_deg_bound_of_mult_pos (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) {u v : Fin n} (h : 0 < mult ends u v) :
    maxDegree ends + mult ends u v + 1 ≤ deg ends u + deg ends v := by
  obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_edge_of_mult_pos h
  · have hb := edge_deg_bound ends hloop hcrit e
    rw [h1, h2] at hb; exact hb
  · have hb := edge_deg_bound ends hloop hcrit e
    rw [h1, h2, mult_symm v u, Nat.add_comm (deg ends v)] at hb; exact hb

private lemma sum_mult_eq_card_filter (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (y : Fin n) (S : Finset (Fin n)) :
    ∑ z ∈ S, mult ends y z =
      (Finset.univ.filter fun e : Fin m => Incident ends e y ∧ otherEnd ends e y ∈ S).card := by
  have hbi : (Finset.univ.filter fun e : Fin m => Incident ends e y ∧ otherEnd ends e y ∈ S) =
      S.biUnion fun z => Finset.univ.filter fun e : Fin m =>
        ((ends e).1 = y ∧ (ends e).2 = z) ∨ ((ends e).1 = z ∧ (ends e).2 = y) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hey, hoz⟩
      refine ⟨otherEnd ends e y, hoz, ?_⟩
      unfold otherEnd
      rcases hey with h1 | h2
      · exact Or.inl ⟨h1, by simp [h1]⟩
      · have hne' : (ends e).1 ≠ y := by rw [← h2]; exact hloop e
        exact Or.inr ⟨by simp [hne'], h2⟩
    · rintro ⟨z, hz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨Or.inl h1, by simp [otherEnd, h1, h2, hz]⟩
      · have hne' : z ≠ y := by rw [← h1, ← h2]; exact hloop e
        exact ⟨Or.inr h2, by simp [otherEnd, h1, hne', hz]⟩
  have hpw : (S : Set (Fin n)).PairwiseDisjoint fun z => Finset.univ.filter fun e : Fin m =>
      ((ends e).1 = y ∧ (ends e).2 = z) ∨ ((ends e).1 = z ∧ (ends e).2 = y) := by
    intro z₁ _ z₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact hne (a2.symm.trans b2)
    · exact hloop e (a1.trans b2.symm)
    · exact hloop e (b1.trans a2.symm)
    · exact hne (a1.symm.trans b1)
  rw [hbi, Finset.card_biUnion hpw]
  rfl

private lemma sum_mult_univ (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (y : Fin n) :
    ∑ z : Fin n, mult ends y z = deg ends y := by
  rw [sum_mult_eq_card_filter hloop y Finset.univ]
  unfold deg; congr 1; ext e; simp

private lemma cor24_mem_deg_ge {Z : Finset (Fin n)} {x y : Fin n}
    (hZsum : maxDegree ends * Z.card + maxDegree ends + 2 ≤
      (∑ w ∈ Z, deg ends w) + deg ends x + deg ends y)
    {z : Fin n} (hz : z ∈ Z) :
    2 * maxDegree ends + 2 ≤ deg ends z + deg ends x + deg ends y := by
  have hsplit := Finset.add_sum_erase Z (fun w => deg ends w) hz
  have hrest : ∑ w ∈ Z.erase z, deg ends w ≤ maxDegree ends * (Z.card - 1) := by
    calc ∑ w ∈ Z.erase z, deg ends w
        ≤ ∑ _w ∈ Z.erase z, maxDegree ends := Finset.sum_le_sum fun w _ => deg_le_maxDegree ends w
      _ = maxDegree ends * (Z.erase z).card := by simp [Nat.mul_comm]
      _ = maxDegree ends * (Z.card - 1) := by rw [Finset.card_erase_of_mem hz]
  have hpos : 1 ≤ Z.card := Finset.card_pos.mpr ⟨z, hz⟩
  have hmul : maxDegree ends * (Z.card - 1) + maxDegree ends = maxDegree ends * Z.card := by
    cases hzc : Z.card with
    | zero => omega
    | succ k => simp [Nat.mul_succ]
  omega

private lemma cor24_edge_card_le (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    {y : Fin n} {Z : Finset (Fin n)} {E : Finset (Fin m)}
    (hinc : ∀ e ∈ E, Incident ends e y)
    (hdisjZ : ∀ e ∈ E, otherEnd ends e y ∉ Z) :
    E.card + (∑ z ∈ Z, mult ends y z) ≤ deg ends y := by
  rw [sum_mult_eq_card_filter hloop y Z]
  let B := Finset.univ.filter fun e : Fin m => Incident ends e y ∧ otherEnd ends e y ∈ Z
  have hdisj : Disjoint E B := by
    rw [Finset.disjoint_left]
    intro e hE hB
    exact hdisjZ e hE (Finset.mem_filter.mp hB).2.2
  have hsub : E ∪ B ⊆ Finset.univ.filter fun e : Fin m => Incident ends e y := by
    intro e he
    rcases Finset.mem_union.mp he with hE | hB
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc e hE⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2.1⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

private lemma discharging_conservation (M : Fin n → ℚ) (w : Fin n → Fin n → ℚ) :
    ∑ v : Fin n, (M v + (∑ u : Fin n, w u v) - (∑ u : Fin n, w v u)) = ∑ v : Fin n, M v := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := w)]
  ring

private lemma discharging_conclude (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (M' : Fin n → ℚ)
    (hsum : ∑ v : Fin n, M' v = ∑ v : Fin n, (deg ends v : ℚ))
    (hge : ∀ v : Fin n, ((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3 ≤ M' v) :
    (2 * maxDegree ends + 2) * n ≤ 6 * m := by
  have h1 : (n : ℚ) * (((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3) ≤ ∑ v : Fin n, (deg ends v : ℚ) := by
    rw [← hsum]
    calc (n : ℚ) * (((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3)
        = ∑ _v : Fin n, (((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3) := by simp
      _ ≤ ∑ v : Fin n, M' v := Finset.sum_le_sum fun v _ => hge v
  have h2 : ∑ v : Fin n, (deg ends v : ℚ) = (2 * m : ℚ) := by
    have hs := sum_deg ends hloop
    exact_mod_cast hs
  rw [h2] at h1
  have h3 : ((2 * maxDegree ends + 2) * n : ℚ) ≤ (6 * m : ℚ) := by
    push_cast at h1 ⊢
    linarith
  exact_mod_cast h3

/-! #### Standard 1-rule discharging for `Δ ∈ {4, 5, 6, 8}` -/

section StdRule

private noncomputable def stdMcnt (ends : Ends n m) (q : ℚ) (y : Fin n) : ℕ :=
  (Finset.univ.filter fun e : Fin m => Incident ends e y ∧ (deg ends (otherEnd ends e y) : ℚ) < q).card

private noncomputable def stdW (ends : Ends n m) (q : ℚ) (y x : Fin n) : ℚ :=
  if q < (deg ends y : ℚ) ∧ (deg ends x : ℚ) < q ∧ 0 < stdMcnt ends q y then
    (mult ends y x : ℚ) * ((deg ends y : ℚ) - q) / (stdMcnt ends q y : ℚ)
  else 0

private noncomputable def stdM (ends : Ends n m) (q : ℚ) (v : Fin n) : ℚ :=
  (deg ends v : ℚ) + (∑ u : Fin n, stdW ends q u v) - (∑ u : Fin n, stdW ends q v u)

private lemma stdW_nonneg (q : ℚ) (y x : Fin n) : 0 ≤ stdW ends q y x := by
  unfold stdW
  split_ifs with h
  · have : 0 < (deg ends y : ℚ) - q := by linarith [h.1]
    positivity
  · exact le_rfl

private lemma stdMcnt_add_sum_le (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (q : ℚ)
    {y : Fin n} {Z : Finset (Fin n)} (hdisj : ∀ z ∈ Z, ¬ (deg ends z : ℚ) < q) :
    stdMcnt ends q y + (∑ z ∈ Z, mult ends y z) ≤ deg ends y :=
  cor24_edge_card_le hloop
    (fun _ he => (Finset.mem_filter.mp he).2.1)
    (fun _ he hz => hdisj _ hz (Finset.mem_filter.mp he).2.2)

private lemma stdMcnt_eq_sum_mult (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (q : ℚ) (y : Fin n) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n => (deg ends x : ℚ) < q), mult ends y x =
      stdMcnt ends q y := by
  rw [sum_mult_eq_card_filter hloop y]
  unfold stdMcnt; congr 1; ext e; simp

private lemma stdMcnt_le_deg (q : ℚ) (y : Fin n) : stdMcnt ends q y ≤ deg ends y := by
  unfold stdMcnt deg
  exact Finset.card_le_card fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩

private lemma mult_le_stdMcnt (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (q : ℚ) {y x : Fin n}
    (hx : (deg ends x : ℚ) < q) : mult ends y x ≤ stdMcnt ends q y := by
  rw [← stdMcnt_eq_sum_mult hloop q y]
  exact Finset.single_le_sum (f := fun z => mult ends y z) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

private lemma stdM_ge_of_ge (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (q : ℚ) {v : Fin n}
    (hv : q ≤ (deg ends v : ℚ)) : q ≤ stdM ends q v := by
  unfold stdM
  have hin : 0 ≤ ∑ u : Fin n, stdW ends q u v := Finset.sum_nonneg fun u _ => stdW_nonneg q u v
  have hout : ∑ u : Fin n, stdW ends q v u ≤ (deg ends v : ℚ) - q := by
    by_cases hcond : q < (deg ends v : ℚ) ∧ 0 < stdMcnt ends q v
    · let R := Finset.univ.filter (fun x : Fin n => (deg ends x : ℚ) < q)
      have hsum : ∑ u : Fin n, stdW ends q v u =
          ∑ u ∈ R, (mult ends v u : ℚ) * ((deg ends v : ℚ) - q) / (stdMcnt ends q v : ℚ) := by
        rw [← Finset.sum_subset (Finset.subset_univ R)]
        · apply Finset.sum_congr rfl; intro u hu
          have huR : (deg ends u : ℚ) < q := (Finset.mem_filter.mp hu).2
          simp [stdW, hcond.1, huR, hcond.2]
        · intro u _ huR
          have hnot : ¬ (deg ends u : ℚ) < q := by simpa [R] using huR
          simp [stdW, hnot]
      rw [hsum, ← Finset.sum_div, ← Finset.sum_mul]
      have hmc : (∑ u ∈ R, (mult ends v u : ℚ)) = (stdMcnt ends q v : ℚ) := by
        exact_mod_cast stdMcnt_eq_sum_mult hloop q v
      rw [hmc]
      have hpos : (stdMcnt ends q v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcond.2)
      rw [mul_div_cancel_left₀ _ hpos]
    · have hzero : ∑ u : Fin n, stdW ends q v u = 0 := by
        apply Finset.sum_eq_zero; intro u _
        unfold stdW
        split_ifs with h
        · exact absurd ⟨h.1, h.2.2⟩ hcond
        · rfl
      rw [hzero]; linarith
  linarith

private lemma stdM_eq_of_lt (q : ℚ) {x : Fin n} (hx : (deg ends x : ℚ) < q) :
    stdM ends q x = (deg ends x : ℚ) + ∑ y : Fin n, stdW ends q y x := by
  unfold stdM
  have hout : ∑ u : Fin n, stdW ends q x u = 0 := by
    apply Finset.sum_eq_zero; intro u _
    unfold stdW; split_ifs with h
    · linarith [h.1]
    · rfl
  rw [hout, sub_zero]

private lemma stdW_ge_of_rate (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (q : ℚ) {y x : Fin n}
    (hx : (deg ends x : ℚ) < q) (hy : q < (deg ends y : ℚ)) (hpos : 0 < mult ends y x)
    {k : ℕ} (hk : 0 < k) (hmk : stdMcnt ends q y ≤ k) {r : ℚ}
    (hr : r * (k : ℚ) ≤ (deg ends y : ℚ) - q) :
    (mult ends y x : ℚ) * r ≤ stdW ends q y x := by
  have hmpos : 0 < stdMcnt ends q y := lt_of_lt_of_le hpos (mult_le_stdMcnt hloop q hx)
  unfold stdW
  rw [if_pos ⟨hy, hx, hmpos⟩]
  have hmposq : (0 : ℚ) < (stdMcnt ends q y : ℚ) := Nat.cast_pos.mpr hmpos
  have hkposq : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hmkq : (stdMcnt ends q y : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hmk
  rw [le_div_iff₀ hmposq]
  have hr' : r ≤ ((deg ends y : ℚ) - q) / (k : ℚ) := (le_div_iff₀ hkposq).mpr hr
  have h1 : r * (stdMcnt ends q y : ℚ) ≤ (deg ends y : ℚ) - q := by
    calc r * (stdMcnt ends q y : ℚ)
        ≤ (((deg ends y : ℚ) - q) / (k : ℚ)) * (stdMcnt ends q y : ℚ) :=
          mul_le_mul_of_nonneg_right hr' (le_of_lt hmposq)
      _ ≤ (((deg ends y : ℚ) - q) / (k : ℚ)) * (k : ℚ) :=
          mul_le_mul_of_nonneg_left hmkq (div_nonneg (by linarith) (le_of_lt hkposq))
      _ = (deg ends y : ℚ) - q := div_mul_cancel₀ _ (ne_of_gt hkposq)
  calc (mult ends y x : ℚ) * r * (stdMcnt ends q y : ℚ)
      = (mult ends y x : ℚ) * (r * (stdMcnt ends q y : ℚ)) := by ring
    _ ≤ (mult ends y x : ℚ) * ((deg ends y : ℚ) - q) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-- Claim 4.1 (multigraph-valid): if `deg x + deg y = Δ + 2`, `deg x < q ≤ deg y`, and `4 ≤ Δ`,
then `stdM ends q x ≥ q` (using just ONE `z ∈ Z_x` plus `y`). -/
private lemma std_claim_4_1 (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) (h4 : 4 ≤ maxDegree ends)
    {x y : Fin n} (hxy_pos : 0 < mult ends x y)
    (hsum_xy : deg ends x + deg ends y = maxDegree ends + 2)
    (hx_lt : (deg ends x : ℚ) < ((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3)
    (hy_ge : ((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3 ≤ (deg ends y : ℚ)) :
    ((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3 ≤
      stdM ends (((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3) x := by
  set q : ℚ := ((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3
  have hq_lt_D : q < (maxDegree ends : ℚ) := by
    dsimp only [q]; push_cast
    have h4q : (4 : ℚ) ≤ (maxDegree ends : ℚ) := Nat.cast_le.mpr h4
    linarith
  have hdx_lt_D : deg ends x < maxDegree ends := by
    have : (deg ends x : ℚ) < (maxDegree ends : ℚ) := lt_trans hx_lt hq_lt_D
    exact_mod_cast this
  obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hxy_pos
  have he₀_yx : (ends e₀).1 = y ∧ (ends e₀).2 = x ∨ (ends e₀).1 = x ∧ (ends e₀).2 = y :=
    he₀.symm
  -- Apply Corollary 2.4 at (y, x) to get Z_x
  obtain ⟨Zx, hZx_ne, hZx_edges, hZx_sum, hZx_a⟩ := corollary_2_4 hloop hcrit e₀ he₀_yx
  have hdx_min : 2 ≤ deg ends x := min_deg ends hloop hcrit x
  have hZx_pos : 0 < ∑ z ∈ Zx, mult ends x z := by omega
  have hZx_nonempty : Zx.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hZx_pos
    simp at hZx_pos
  obtain ⟨z, hzZx⟩ := hZx_nonempty
  obtain ⟨hzy, hzx, hxz_pos⟩ := hZx_ne z hzZx
  have hdz : deg ends z = maxDegree ends := by
    have hge := cor24_mem_deg_ge hZx_sum hzZx
    have hle := deg_le_maxDegree ends z
    omega
  -- By part (a), z has ≥ Δ edges to {y, x} ∪ {u | deg u ≥ Δ}; hence every R-edge at z goes to x
  have hza := hZx_a hdx_lt_D z hzZx
  have hmc_z : stdMcnt ends q z ≤ mult ends z x := by
    let Good := Finset.univ.filter fun f : Fin m =>
      Incident ends f z ∧
        (otherEnd ends f z = y ∨ otherEnd ends f z = x ∨
          2 * maxDegree ends + 2 ≤ deg ends (otherEnd ends f z) + deg ends y + deg ends x)
    have hGood_ge : maxDegree ends ≤ Good.card := by
      change 2 * maxDegree ends + 2 - deg ends y - deg ends x ≤ Good.card at hza
      omega
    have hGood_sub : Good ⊆ Finset.univ.filter fun f : Fin m => Incident ends f z := by
      intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩
    have hGood_eq : Good = Finset.univ.filter fun f : Fin m => Incident ends f z :=
      Finset.eq_of_subset_of_card_le hGood_sub (by change deg ends z ≤ Good.card; omega)
    have hsub : (Finset.univ.filter fun f : Fin m =>
        Incident ends f z ∧ (deg ends (otherEnd ends f z) : ℚ) < q) ⊆
        Finset.univ.filter fun f : Fin m =>
          ((ends f).1 = z ∧ (ends f).2 = x) ∨ ((ends f).1 = x ∧ (ends f).2 = z) := by
      intro f hf
      have ⟨hfz, hlt⟩ := (Finset.mem_filter.mp hf).2
      have hfG : f ∈ Good := by rw [hGood_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩
      have hcases := (Finset.mem_filter.mp hfG).2.2
      have hox : otherEnd ends f z = x := by
        rcases hcases with hoy | hox | hbig
        · rw [hoy] at hlt; linarith
        · exact hox
        · have hbig' : maxDegree ends ≤ deg ends (otherEnd ends f z) := by omega
          have hbigq : (maxDegree ends : ℚ) ≤ (deg ends (otherEnd ends f z) : ℚ) := Nat.cast_le.mpr hbig'
          linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold otherEnd at hox
      rcases hfz with h1 | h2
      · rw [if_pos h1] at hox; exact Or.inl ⟨h1, hox⟩
      · have hne' : (ends f).1 ≠ z := by rw [← h2]; exact hloop f
        rw [if_neg hne'] at hox; exact Or.inr ⟨hox, h2⟩
    exact Finset.card_le_card hsub
  have hwz : (maxDegree ends : ℚ) - q ≤ stdW ends q z x := by
    have hzx_pos : 0 < mult ends z x := by rw [mult_symm]; exact hxz_pos
    have hmpos : 0 < stdMcnt ends q z := lt_of_lt_of_le hzx_pos (mult_le_stdMcnt hloop q hx_lt)
    have hmeq : stdMcnt ends q z = mult ends z x := le_antisymm hmc_z (mult_le_stdMcnt hloop q hx_lt)
    unfold stdW
    rw [if_pos ⟨by rw [hdz]; exact hq_lt_D, hx_lt, hmpos⟩, hdz, hmeq]
    have hne : (mult ends z x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hzx_pos)
    rw [mul_div_cancel_left₀ _ hne]
  have hwy : (deg ends y : ℚ) - q ≤ stdW ends q y x := by
    by_cases hyeq : q = (deg ends y : ℚ)
    · rw [← hyeq, sub_self]; exact stdW_nonneg q y x
    · have hy_gt : q < (deg ends y : ℚ) := lt_of_le_of_ne hy_ge hyeq
      obtain ⟨Zy, _, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
      have hZy_notR : ∀ w ∈ Zy, ¬ (deg ends w : ℚ) < q := by
        intro w hw hlt
        have hdw := cor24_mem_deg_ge hZy_sum hw
        have : (maxDegree ends : ℚ) ≤ (deg ends w : ℚ) := Nat.cast_le.mpr (by omega)
        linarith
      have hmc_y : stdMcnt ends q y ≤ 1 := by
        have hle := stdMcnt_add_sum_le hloop q (y := y) hZy_notR
        omega
      have hyx_pos : 0 < mult ends y x := by rw [mult_symm]; exact hxy_pos
      have hmpos : 0 < stdMcnt ends q y := lt_of_lt_of_le hyx_pos (mult_le_stdMcnt hloop q hx_lt)
      have hmeq : stdMcnt ends q y = 1 := by omega
      have hmult_ge : 1 ≤ (mult ends y x : ℚ) := Nat.one_le_cast.mpr hyx_pos
      unfold stdW
      rw [if_pos ⟨hy_gt, hx_lt, hmpos⟩, hmeq]
      simp only [Nat.cast_one, div_one]
      nlinarith
  rw [stdM_eq_of_lt q hx_lt]
  have hpair : stdW ends q y x + stdW ends q z x ≤ ∑ u : Fin n, stdW ends q u x := by
    have hsub : ({y, z} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    calc stdW ends q y x + stdW ends q z x
        = ∑ u ∈ ({y, z} : Finset (Fin n)), stdW ends q u x := by
          rw [Finset.sum_pair hzy.symm]
      _ ≤ ∑ u : Fin n, stdW ends q u x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => stdW_nonneg q u x
  have hsum_q : (deg ends x : ℚ) + (deg ends y : ℚ) = (maxDegree ends : ℚ) + 2 := by
    exact_mod_cast hsum_xy
  have hq3 : 3 * q = 2 * (maxDegree ends : ℚ) + 2 := by
    dsimp only [q]; push_cast; ring
  linarith

/-- Helper: lower-bound `∑ y, stdW ends q y x` by `r * deg ends x` when every neighbor `y` of `x`
sends at least `r * mult ends y x`. -/
private lemma stdM_ge_of_all_neighbors_rate (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (q : ℚ) {x : Fin n} (hx : (deg ends x : ℚ) < q) (r : ℚ)
    (hnb : ∀ y : Fin n, 0 < mult ends x y → (mult ends y x : ℚ) * r ≤ stdW ends q y x) :
    (deg ends x : ℚ) + (deg ends x : ℚ) * r ≤ stdM ends q x := by
  rw [stdM_eq_of_lt q hx]
  have hsum : ∑ y : Fin n, (mult ends y x : ℚ) * r ≤ ∑ y : Fin n, stdW ends q y x := by
    apply Finset.sum_le_sum; intro y _
    by_cases hp : 0 < mult ends x y
    · exact hnb y hp
    · have h0 : mult ends y x = 0 := by rw [mult_symm]; omega
      rw [h0]; simp [stdW_nonneg]
  have hdeg : (∑ y : Fin n, (mult ends y x : ℚ)) = (deg ends x : ℚ) := by
    have h1 : ∑ y : Fin n, mult ends y x = deg ends x := by
      calc ∑ y : Fin n, mult ends y x = ∑ y : Fin n, mult ends x y :=
            Finset.sum_congr rfl fun y _ => mult_symm y x
        _ = deg ends x := sum_mult_univ hloop x
    exact_mod_cast h1
  rw [← Finset.sum_mul, hdeg] at hsum
  linarith

/-- Complete proof of H1 for `Δ ∈ {4, 5, 6, 8}`. -/
private theorem delta_std_bound (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends)
    (hD : maxDegree ends = 4 ∨ maxDegree ends = 5 ∨ maxDegree ends = 6 ∨ maxDegree ends = 8) :
    (2 * maxDegree ends + 2) * n ≤ 6 * m := by
  set q : ℚ := ((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3
  apply discharging_conclude hloop (stdM ends q)
    (discharging_conservation (fun v => (deg ends v : ℚ)) (stdW ends q))
  intro x
  change q ≤ stdM ends q x
  by_cases hx_lt : (deg ends x : ℚ) < q
  · have hD4 : 4 ≤ maxDegree ends := by omega
    have hdx_min : 2 ≤ deg ends x := min_deg ends hloop hcrit x
    -- Deg 2 is handled uniformly for all Δ ∈ {4, 5, 6, 8} by Claim 4.1
    by_cases hdx2 : deg ends x = 2
    · have hex : ∃ y : Fin n, 0 < mult ends x y := by
        by_contra hall; push Not at hall
        have h0 : ∑ y : Fin n, mult ends x y = 0 :=
          Finset.sum_eq_zero fun y _ => Nat.eq_zero_of_le_zero (hall y)
        rw [sum_mult_univ hloop x] at h0; omega
      obtain ⟨y, hypos⟩ := hex
      have hb := edge_deg_bound_of_mult_pos hloop hcrit hypos
      have hdy_le := deg_le_maxDegree ends y
      have hdy_eq : deg ends y = maxDegree ends := by omega
      have hy_ge : q ≤ (deg ends y : ℚ) := by
        rw [hdy_eq]; dsimp only [q]; push_cast
        have h4q : (4 : ℚ) ≤ (maxDegree ends : ℚ) := Nat.cast_le.mpr hD4; linarith
      exact std_claim_4_1 hloop hcrit hD4 hypos (by omega) hx_lt hy_ge
    · -- Now deg x ≥ 3
      rcases hD with h4 | h5 | h6 | h8
      · -- Δ = 4, q = 10/3, deg x = 3
        have hq4 : q = 10 / 3 := by dsimp only [q]; rw [h4]; norm_num
        have hdx3 : deg ends x = 3 := by
          have : (deg ends x : ℚ) < 10 / 3 := hq4 ▸ hx_lt
          have hlt4 : deg ends x < 4 := by
            by_contra hge; push Not at hge
            have : (4 : ℚ) ≤ (deg ends x : ℚ) := Nat.cast_le.mpr hge; linarith
          omega
        by_cases hhas3 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 3
        · obtain ⟨y, hxy_pos, hdy3⟩ := hhas3
          obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hxy_pos
          obtain ⟨Zx, _, hZx_edges, hZx_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀.symm
          have hZdeg : ∀ z ∈ Zx, deg ends z = 4 := by
            intro z hz
            have hge := cor24_mem_deg_ge hZx_sum hz
            have hle := deg_le_maxDegree ends z
            omega
          have hsum_w : (∑ z ∈ Zx, (mult ends z x : ℚ)) * (1 / 6) ≤ ∑ z : Fin n, stdW ends q z x := by
            rw [Finset.sum_mul]
            calc ∑ z ∈ Zx, (mult ends z x : ℚ) * (1 / 6)
                ≤ ∑ z ∈ Zx, stdW ends q z x := by
                  apply Finset.sum_le_sum; intro z hz
                  by_cases hpos : 0 < mult ends z x
                  · apply stdW_ge_of_rate hloop q hx_lt
                    · rw [hZdeg z hz, hq4]; norm_num
                    · exact hpos
                    · exact show 0 < 4 by omega
                    · calc stdMcnt ends q z ≤ deg ends z := stdMcnt_le_deg q z
                        _ = 4 := hZdeg z hz
                    · rw [hZdeg z hz, hq4]; norm_num
                  · have h0 : mult ends z x = 0 := by omega
                    rw [h0]; simp [stdW_nonneg]
              _ ≤ ∑ z : Fin n, stdW ends q z x :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => stdW_nonneg q _ _
          have hZx_ge : (2 : ℚ) ≤ ∑ z ∈ Zx, (mult ends z x : ℚ) := by
            have h1 : 2 ≤ ∑ z ∈ Zx, mult ends z x := by
              have heq : ∑ z ∈ Zx, mult ends z x = ∑ z ∈ Zx, mult ends x z :=
                Finset.sum_congr rfl fun z _ => mult_symm z x
              rw [heq]; omega
            exact_mod_cast h1
          rw [stdM_eq_of_lt q hx_lt, hdx3]; rw [hq4] at hsum_w ⊢; norm_num at *; linarith
        · push Not at hhas3
          have hrate := stdM_ge_of_all_neighbors_rate hloop q hx_lt (1 / 6) (by
            intro y hpos
            have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
            have hle := deg_le_maxDegree ends y
            have hne3 := hhas3 y hpos
            have hdy4 : deg ends y = 4 := by omega
            apply stdW_ge_of_rate hloop q hx_lt (by rw [hdy4, hq4]; norm_num) (by rw [mult_symm]; exact hpos)
              (show 0 < 4 by omega) (le_trans (stdMcnt_le_deg q y) (le_of_eq hdy4))
              (by rw [hdy4, hq4]; norm_num))
          rw [hdx3] at hrate; rw [hq4] at hrate ⊢; norm_num at hrate ⊢; linarith
      · -- Δ = 5, q = 4, deg x = 3
        have hq5 : q = 4 := by dsimp only [q]; rw [h5]; norm_num
        have hdx3 : deg ends x = 3 := by
          have : (deg ends x : ℚ) < 4 := hq5 ▸ hx_lt
          have : deg ends x < 4 := by exact_mod_cast this
          omega
        by_cases hhas4 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 4
        · obtain ⟨y, hxy_pos, hdy4⟩ := hhas4
          exact std_claim_4_1 hloop hcrit hD4 hxy_pos (by omega) hx_lt (by rw [h5, hdy4]; norm_num)
        · push Not at hhas4
          have hrate := stdM_ge_of_all_neighbors_rate hloop q hx_lt (1 / 2) (by
            intro y hpos
            have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
            have hle := deg_le_maxDegree ends y
            have hne4 := hhas4 y hpos
            have hdy5 : deg ends y = 5 := by omega
            obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hpos
            obtain ⟨Zy, _, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
            have hmc : stdMcnt ends q y ≤ 2 := by
              have hdisj : ∀ w ∈ Zy, ¬ (deg ends w : ℚ) < q := by
                intro w hw hlt
                have hge := cor24_mem_deg_ge hZy_sum hw
                have hw4 : 4 ≤ deg ends w := by omega
                have : (4 : ℚ) ≤ (deg ends w : ℚ) := by exact_mod_cast hw4
                linarith [hq5]
              have hle' := stdMcnt_add_sum_le hloop q (y := y) hdisj
              omega
            exact stdW_ge_of_rate hloop q hx_lt (by rw [hdy5, hq5]; norm_num) (by rw [mult_symm]; exact hpos)
              (show 0 < 2 by omega) hmc (by rw [hdy5, hq5]; norm_num))
          rw [hdx3] at hrate; rw [hq5] at hrate ⊢; norm_num at hrate ⊢; linarith
      · -- Δ = 6, q = 14/3, deg x ∈ {3, 4}
        have hq6 : q = 14 / 3 := by dsimp only [q]; rw [h6]; norm_num
        have hdx_le4 : deg ends x ≤ 4 := by
          have : (deg ends x : ℚ) < 14 / 3 := hq6 ▸ hx_lt
          by_contra hgt; push Not at hgt
          have : (5 : ℚ) ≤ (deg ends x : ℚ) := Nat.cast_le.mpr hgt; linarith
        by_cases hdx3 : deg ends x = 3
        · by_cases hhas5 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 5
          · obtain ⟨y, hxy_pos, hdy5⟩ := hhas5
            exact std_claim_4_1 hloop hcrit hD4 hxy_pos (by omega) hx_lt (by rw [h6, hdy5]; norm_num)
          · push Not at hhas5
            have hrate := stdM_ge_of_all_neighbors_rate hloop q hx_lt (2 / 3) (by
              intro y hpos
              have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
              have hle := deg_le_maxDegree ends y
              have hne5 := hhas5 y hpos
              have hdy6 : deg ends y = 6 := by omega
              obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hpos
              obtain ⟨Zy, _, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
              have hmc : stdMcnt ends q y ≤ 2 := by
                have hdisj : ∀ w ∈ Zy, ¬ (deg ends w : ℚ) < q := by
                  intro w hw hlt
                  have hge := cor24_mem_deg_ge hZy_sum hw
                  have hw5 : 5 ≤ deg ends w := by omega
                  have : (5 : ℚ) ≤ (deg ends w : ℚ) := by exact_mod_cast hw5
                  linarith [hq6]
                have hle' := stdMcnt_add_sum_le hloop q (y := y) hdisj
                omega
              exact stdW_ge_of_rate hloop q hx_lt (by rw [hdy6, hq6]; norm_num) (by rw [mult_symm]; exact hpos)
                (show 0 < 2 by omega) hmc (by rw [hdy6, hq6]; norm_num))
            rw [hdx3] at hrate; rw [hq6] at hrate ⊢; norm_num at hrate ⊢; linarith
        · have hdx4 : deg ends x = 4 := by omega
          by_cases hhas4 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 4
          · obtain ⟨y, hxy_pos, hdy4⟩ := hhas4
            obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hxy_pos
            obtain ⟨Zx, _, hZx_edges, hZx_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀.symm
            have hZdeg : ∀ z ∈ Zx, deg ends z = 6 := by
              intro z hz
              have hge := cor24_mem_deg_ge hZx_sum hz
              have hle := deg_le_maxDegree ends z
              omega
            have hsum_w : (∑ z ∈ Zx, (mult ends z x : ℚ)) * (2 / 9) ≤ ∑ z : Fin n, stdW ends q z x := by
              rw [Finset.sum_mul]
              calc ∑ z ∈ Zx, (mult ends z x : ℚ) * (2 / 9)
                  ≤ ∑ z ∈ Zx, stdW ends q z x := by
                    apply Finset.sum_le_sum; intro z hz
                    by_cases hpos : 0 < mult ends z x
                    · exact stdW_ge_of_rate hloop q hx_lt (by rw [hZdeg z hz, hq6]; norm_num) hpos
                        (show 0 < 6 by omega)
                        (le_trans (stdMcnt_le_deg q z) (le_of_eq (hZdeg z hz)))
                        (by rw [hZdeg z hz, hq6]; norm_num)
                    · have h0 : mult ends z x = 0 := by omega
                      rw [h0]; simp [stdW_nonneg]
                _ ≤ ∑ z : Fin n, stdW ends q z x :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => stdW_nonneg q _ _
            have hZx_ge : (3 : ℚ) ≤ ∑ z ∈ Zx, (mult ends z x : ℚ) := by
              have h1 : 3 ≤ ∑ z ∈ Zx, mult ends z x := by
                have heq : ∑ z ∈ Zx, mult ends z x = ∑ z ∈ Zx, mult ends x z :=
                  Finset.sum_congr rfl fun z _ => mult_symm z x
                rw [heq]; omega
              exact_mod_cast h1
            rw [stdM_eq_of_lt q hx_lt, hdx4]; rw [hq6] at hsum_w ⊢; norm_num at *; linarith
          · push Not at hhas4
            have hrate := stdM_ge_of_all_neighbors_rate hloop q hx_lt (1 / 6) (by
              intro y hpos
              have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
              have hle := deg_le_maxDegree ends y
              have hne4 := hhas4 y hpos
              by_cases hdy5 : deg ends y = 5
              · obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hpos
                obtain ⟨Zy, _, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
                have hmc : stdMcnt ends q y ≤ 2 := by
                  have hdisj : ∀ w ∈ Zy, ¬ (deg ends w : ℚ) < q := by
                    intro w hw hlt
                    have hge := cor24_mem_deg_ge hZy_sum hw
                    have hw5 : 5 ≤ deg ends w := by omega
                    have : (5 : ℚ) ≤ (deg ends w : ℚ) := by exact_mod_cast hw5
                    linarith [hq6]
                  have hle' := stdMcnt_add_sum_le hloop q (y := y) hdisj
                  omega
                exact stdW_ge_of_rate hloop q hx_lt (by rw [hdy5, hq6]; norm_num) (by rw [mult_symm]; exact hpos)
                  (show 0 < 2 by omega) hmc (by rw [hdy5, hq6]; norm_num)
              · have hdy6 : deg ends y = 6 := by omega
                exact stdW_ge_of_rate hloop q hx_lt (by rw [hdy6, hq6]; norm_num) (by rw [mult_symm]; exact hpos)
                  (show 0 < 6 by omega)
                  (le_trans (stdMcnt_le_deg q y) (le_of_eq hdy6))
                  (by rw [hdy6, hq6]; norm_num))
            rw [hdx4] at hrate; rw [hq6] at hrate ⊢; norm_num at hrate ⊢; linarith
      · -- Δ = 8, q = 6, deg x ∈ {3, 4, 5}
        have hq8 : q = 6 := by dsimp only [q]; rw [h8]; norm_num
        have hdx_le5 : deg ends x ≤ 5 := by
          have : (deg ends x : ℚ) < 6 := hq8 ▸ hx_lt
          have : deg ends x < 6 := by exact_mod_cast this
          omega
        by_cases hdx3 : deg ends x = 3
        · by_cases hhas7 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 7
          · obtain ⟨y, hxy_pos, hdy7⟩ := hhas7
            exact std_claim_4_1 hloop hcrit hD4 hxy_pos (by omega) hx_lt (by rw [h8, hdy7]; norm_num)
          · push Not at hhas7
            have hrate := stdM_ge_of_all_neighbors_rate hloop q hx_lt 1 (by
              intro y hpos
              have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
              have hle := deg_le_maxDegree ends y
              have hne7 := hhas7 y hpos
              have hdy8 : deg ends y = 8 := by omega
              obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hpos
              obtain ⟨Zy, _, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
              have hmc : stdMcnt ends q y ≤ 2 := by
                have hdisj : ∀ w ∈ Zy, ¬ (deg ends w : ℚ) < q := by
                  intro w hw hlt
                  have hge := cor24_mem_deg_ge hZy_sum hw
                  have hw7 : 7 ≤ deg ends w := by omega
                  have : (7 : ℚ) ≤ (deg ends w : ℚ) := by exact_mod_cast hw7
                  linarith [hq8]
                have hle' := stdMcnt_add_sum_le hloop q (y := y) hdisj
                omega
              exact stdW_ge_of_rate hloop q hx_lt (by rw [hdy8, hq8]; norm_num) (by rw [mult_symm]; exact hpos)
                (show 0 < 2 by omega) hmc (by rw [hdy8, hq8]; norm_num))
            rw [hdx3] at hrate; rw [hq8] at hrate ⊢; norm_num at hrate ⊢; linarith
        · by_cases hdx4 : deg ends x = 4
          · by_cases hhas6 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 6
            · obtain ⟨y, hxy_pos, hdy6⟩ := hhas6
              exact std_claim_4_1 hloop hcrit hD4 hxy_pos (by omega) hx_lt (by rw [h8, hdy6]; norm_num)
            · push Not at hhas6
              have hrate := stdM_ge_of_all_neighbors_rate hloop q hx_lt (1 / 2) (by
                intro y hpos
                have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
                have hle := deg_le_maxDegree ends y
                have hne6 := hhas6 y hpos
                obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hpos
                obtain ⟨Zy, _, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
                by_cases hdy7 : deg ends y = 7
                · have hmc : stdMcnt ends q y ≤ 2 := by
                    have hdisj : ∀ w ∈ Zy, ¬ (deg ends w : ℚ) < q := by
                      intro w hw hlt
                      have hge := cor24_mem_deg_ge hZy_sum hw
                      have hw7 : 7 ≤ deg ends w := by omega
                      have : (7 : ℚ) ≤ (deg ends w : ℚ) := by exact_mod_cast hw7
                      linarith [hq8]
                    have hle' := stdMcnt_add_sum_le hloop q (y := y) hdisj
                    omega
                  exact stdW_ge_of_rate hloop q hx_lt (by rw [hdy7, hq8]; norm_num) (by rw [mult_symm]; exact hpos)
                    (show 0 < 2 by omega) hmc (by rw [hdy7, hq8]; norm_num)
                · have hdy8 : deg ends y = 8 := by omega
                  have hmc : stdMcnt ends q y ≤ 3 := by
                    have hdisj : ∀ w ∈ Zy, ¬ (deg ends w : ℚ) < q := by
                      intro w hw hlt
                      have hge := cor24_mem_deg_ge hZy_sum hw
                      have hw6 : 6 ≤ deg ends w := by omega
                      have : (6 : ℚ) ≤ (deg ends w : ℚ) := by exact_mod_cast hw6
                      linarith [hq8]
                    have hle' := stdMcnt_add_sum_le hloop q (y := y) hdisj
                    omega
                  exact stdW_ge_of_rate hloop q hx_lt (by rw [hdy8, hq8]; norm_num) (by rw [mult_symm]; exact hpos)
                    (show 0 < 3 by omega) hmc (by rw [hdy8, hq8]; norm_num))
              rw [hdx4] at hrate; rw [hq8] at hrate ⊢; norm_num at hrate ⊢; linarith
          · have hdx5 : deg ends x = 5 := by omega
            by_cases hhas5 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 5
            · obtain ⟨y, hxy_pos, hdy5⟩ := hhas5
              obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hxy_pos
              obtain ⟨Zx, _, hZx_edges, hZx_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀.symm
              have hZdeg : ∀ z ∈ Zx, deg ends z = 8 := by
                intro z hz
                have hge := cor24_mem_deg_ge hZx_sum hz
                have hle := deg_le_maxDegree ends z
                omega
              have hsum_w : (∑ z ∈ Zx, (mult ends z x : ℚ)) * (1 / 4) ≤ ∑ z : Fin n, stdW ends q z x := by
                rw [Finset.sum_mul]
                calc ∑ z ∈ Zx, (mult ends z x : ℚ) * (1 / 4)
                    ≤ ∑ z ∈ Zx, stdW ends q z x := by
                      apply Finset.sum_le_sum; intro z hz
                      by_cases hpos : 0 < mult ends z x
                      · exact stdW_ge_of_rate hloop q hx_lt (by rw [hZdeg z hz, hq8]; norm_num) hpos
                          (show 0 < 8 by omega)
                          (le_trans (stdMcnt_le_deg q z) (le_of_eq (hZdeg z hz)))
                          (by rw [hZdeg z hz, hq8]; norm_num)
                      · have h0 : mult ends z x = 0 := by omega
                        rw [h0]; simp [stdW_nonneg]
                  _ ≤ ∑ z : Fin n, stdW ends q z x :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => stdW_nonneg q _ _
              have hZx_ge : (4 : ℚ) ≤ ∑ z ∈ Zx, (mult ends z x : ℚ) := by
                have h1 : 4 ≤ ∑ z ∈ Zx, mult ends z x := by
                  have heq : ∑ z ∈ Zx, mult ends z x = ∑ z ∈ Zx, mult ends x z :=
                    Finset.sum_congr rfl fun z _ => mult_symm z x
                  rw [heq]; omega
                exact_mod_cast h1
              rw [stdM_eq_of_lt q hx_lt, hdx5]; rw [hq8] at hsum_w ⊢; norm_num at *; linarith
            · by_cases hhas6 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 6
              · obtain ⟨y, hxy_pos, hdy6⟩ := hhas6
                obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hxy_pos
                obtain ⟨Zx, hZx_ne, hZx_edges, hZx_sum, hZx_a⟩ := corollary_2_4 hloop hcrit e₀ he₀.symm
                have hZx_pos : 0 < ∑ z ∈ Zx, mult ends x z := by omega
                have hZx_nonempty : Zx.Nonempty := by
                  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hZx_pos; simp at hZx_pos
                obtain ⟨z, hzZx⟩ := hZx_nonempty
                obtain ⟨_, _, hxz_pos⟩ := hZx_ne z hzZx
                have hzx_pos : 0 < mult ends z x := by rw [mult_symm]; exact hxz_pos
                have hdz_ge : 7 ≤ deg ends z := by
                  have hge := cor24_mem_deg_ge hZx_sum hzZx; omega
                have hdz_le : deg ends z ≤ 8 := h8 ▸ deg_le_maxDegree ends z
                -- By part (a), z has ≥ 7 edges to {y, x} ∪ {u | deg u ≥ 7}; every such edge not to x goes to deg ≥ 6!
                have hza := hZx_a (by omega) z hzZx
                let Good := Finset.univ.filter fun f : Fin m =>
                  Incident ends f z ∧
                    (otherEnd ends f z = y ∨ otherEnd ends f z = x ∨
                      2 * maxDegree ends + 2 ≤ deg ends (otherEnd ends f z) + deg ends y + deg ends x)
                let GoodNotX := Good.filter fun f => otherEnd ends f z ≠ x
                let GoodX := Good.filter fun f => otherEnd ends f z = x
                have hGpart : GoodNotX.card + GoodX.card = Good.card := by
                  rw [← Finset.card_union_of_disjoint]
                  · congr 1; ext f; simp only [Finset.mem_union, GoodNotX, GoodX, Finset.mem_filter]
                    tauto
                  · rw [Finset.disjoint_left]; intro f h1 h2
                    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
                have hGX_le : GoodX.card ≤ mult ends z x := by
                  have hsub : GoodX ⊆ Finset.univ.filter fun f : Fin m =>
                      ((ends f).1 = z ∧ (ends f).2 = x) ∨ ((ends f).1 = x ∧ (ends f).2 = z) := by
                    intro f hf
                    have hfG := (Finset.mem_filter.mp hf).1
                    have hox := (Finset.mem_filter.mp hf).2
                    have hfz := (Finset.mem_filter.mp hfG).2.1
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    unfold otherEnd at hox
                    rcases hfz with h1 | h2
                    · rw [if_pos h1] at hox; exact Or.inl ⟨h1, hox⟩
                    · have hne' : (ends f).1 ≠ z := by rw [← h2]; exact hloop f
                      rw [if_neg hne'] at hox; exact Or.inr ⟨hox, h2⟩
                  exact Finset.card_le_card hsub
                have hGNX_disj : Disjoint GoodNotX
                    (Finset.univ.filter fun f : Fin m => Incident ends f z ∧ (deg ends (otherEnd ends f z) : ℚ) < q) := by
                  rw [Finset.disjoint_left]; intro f h1 h2
                  have hne_x := (Finset.mem_filter.mp h1).2
                  have hcases := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
                  have hlt := (Finset.mem_filter.mp h2).2.2
                  rcases hcases with hoy | hox | hbig
                  · rw [hoy, hdy6, hq8] at hlt; norm_num at hlt
                  · exact hne_x hox
                  · have h7' : 7 ≤ deg ends (otherEnd ends f z) := by omega
                    have : (7 : ℚ) ≤ (deg ends (otherEnd ends f z) : ℚ) := by exact_mod_cast h7'
                    linarith [hq8]
                have hGNX_sub : GoodNotX ∪ (Finset.univ.filter fun f : Fin m =>
                    Incident ends f z ∧ (deg ends (otherEnd ends f z) : ℚ) < q) ⊆
                    Finset.univ.filter fun f : Fin m => Incident ends f z := by
                  intro f hf
                  rcases Finset.mem_union.mp hf with h1 | h2
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.1⟩
                have hmc_z : stdMcnt ends q z + GoodNotX.card ≤ deg ends z := by
                  have hle := Finset.card_le_card hGNX_sub
                  rw [Finset.card_union_of_disjoint hGNX_disj] at hle
                  have heq : (Finset.univ.filter fun f : Fin m =>
                      Incident ends f z ∧ (deg ends (otherEnd ends f z) : ℚ) < q).card = stdMcnt ends q z := by
                    unfold stdMcnt; congr 1
                  have hdegz : (Finset.univ.filter fun f : Fin m => Incident ends f z).card = deg ends z := rfl
                  rw [heq, hdegz] at hle
                  omega
                have hGood_ge : 7 ≤ Good.card := by
                  change 2 * maxDegree ends + 2 - deg ends y - deg ends x ≤ Good.card at hza
                  omega
                have hmc_bound : stdMcnt ends q z ≤ deg ends z - 7 + mult ends z x := by omega
                have hwz : (1 : ℚ) ≤ stdW ends q z x := by
                  have hmpos : 0 < stdMcnt ends q z := lt_of_lt_of_le hzx_pos (mult_le_stdMcnt hloop q hx_lt)
                  unfold stdW
                  rw [if_pos ⟨by rw [hq8]; exact_mod_cast (by omega : 6 < deg ends z), hx_lt, hmpos⟩]
                  rw [le_div_iff₀ (Nat.cast_pos.mpr hmpos), one_mul]
                  by_cases hdz7 : deg ends z = 7
                  · have h1 : stdMcnt ends q z ≤ mult ends z x := by omega
                    have h1q : (stdMcnt ends q z : ℚ) ≤ (mult ends z x : ℚ) := Nat.cast_le.mpr h1
                    have hdiff : (deg ends z : ℚ) - q = 1 := by rw [hdz7, hq8]; norm_num
                    rw [hdiff]; linarith
                  · have hdz8 : deg ends z = 8 := by omega
                    have h1 : stdMcnt ends q z ≤ mult ends z x + 1 := by omega
                    have h1q : (stdMcnt ends q z : ℚ) ≤ (mult ends z x : ℚ) + 1 := by exact_mod_cast h1
                    have h2q : (1 : ℚ) ≤ (mult ends z x : ℚ) := Nat.one_le_cast.mpr hzx_pos
                    have hdiff : (deg ends z : ℚ) - q = 2 := by rw [hdz8, hq8]; norm_num
                    rw [hdiff]; linarith
                rw [stdM_eq_of_lt q hx_lt, hdx5]
                have hsingle : stdW ends q z x ≤ ∑ u : Fin n, stdW ends q u x :=
                  Finset.single_le_sum (fun u _ => stdW_nonneg q u x) (Finset.mem_univ z)
                rw [hq8] at hwz hsingle ⊢; norm_num; linarith
              · push Not at hhas5 hhas6
                have hrate := stdM_ge_of_all_neighbors_rate hloop q hx_lt (1 / 4) (by
                  intro y hpos
                  have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
                  have hle := deg_le_maxDegree ends y
                  have hne5 := hhas5 y hpos
                  have hne6 := hhas6 y hpos
                  by_cases hdy7 : deg ends y = 7
                  · obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hpos
                    obtain ⟨Zy, _, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
                    have hmc : stdMcnt ends q y ≤ 3 := by
                      have hdisj : ∀ w ∈ Zy, ¬ (deg ends w : ℚ) < q := by
                        intro w hw hlt
                        have hge := cor24_mem_deg_ge hZy_sum hw
                        have hw6 : 6 ≤ deg ends w := by omega
                        have : (6 : ℚ) ≤ (deg ends w : ℚ) := by exact_mod_cast hw6
                        linarith [hq8]
                      have hle' := stdMcnt_add_sum_le hloop q (y := y) hdisj
                      omega
                    exact stdW_ge_of_rate hloop q hx_lt (by rw [hdy7, hq8]; norm_num) (by rw [mult_symm]; exact hpos)
                      (show 0 < 3 by omega) hmc (by rw [hdy7, hq8]; norm_num)
                  · have hdy8 : deg ends y = 8 := by omega
                    exact stdW_ge_of_rate hloop q hx_lt (by rw [hdy8, hq8]; norm_num) (by rw [mult_symm]; exact hpos)
                      (show 0 < 8 by omega)
                      (le_trans (stdMcnt_le_deg q y) (le_of_eq hdy8))
                      (by rw [hdy8, hq8]; norm_num))
                rw [hdx5] at hrate; rw [hq8] at hrate ⊢; norm_num at hrate ⊢; linarith
  · push Not at hx_lt
    exact stdM_ge_of_ge hloop q hx_lt

end StdRule

/-! #### Two-rule discharging for `Δ = 7` (`q = 16/3`) -/

section DeltaSeven

private noncomputable def nb5 (ends : Ends n m) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n => deg ends u = 5 ∧ 0 < mult ends v u

private noncomputable def d7W1 (ends : Ends n m) (y x : Fin n) : ℚ :=
  if deg ends y = 7 ∧ deg ends x = 5 ∧ 0 < mult ends y x then 1 / 3 else 0

private noncomputable def d7M1 (ends : Ends n m) (v : Fin n) : ℚ :=
  (deg ends v : ℚ) + (∑ u : Fin n, d7W1 ends u v) - (∑ u : Fin n, d7W1 ends v u)

private noncomputable def d7Mcnt (ends : Ends n m) (y : Fin n) : ℕ :=
  (Finset.univ.filter fun e : Fin m => Incident ends e y ∧ d7M1 ends (otherEnd ends e y) < 16 / 3).card

private noncomputable def d7W2 (ends : Ends n m) (y x : Fin n) : ℚ :=
  if 6 ≤ deg ends y ∧ 16 / 3 < d7M1 ends y ∧ d7M1 ends x < 16 / 3 ∧ 0 < d7Mcnt ends y then
    (mult ends y x : ℚ) * (d7M1 ends y - 16 / 3) / (d7Mcnt ends y : ℚ)
  else 0

private noncomputable def d7M2 (ends : Ends n m) (v : Fin n) : ℚ :=
  d7M1 ends v + (∑ u : Fin n, d7W2 ends u v) - (∑ u : Fin n, d7W2 ends v u)

private lemma d7W2_nonneg (y x : Fin n) : 0 ≤ d7W2 ends y x := by
  unfold d7W2
  split_ifs with h
  · have : 0 < d7M1 ends y - 16 / 3 := by linarith [h.2.1]
    positivity
  · exact le_rfl

private lemma d7M1_of_deg7 (v : Fin n) (hv : deg ends v = 7) :
    d7M1 ends v = 7 - ((nb5 ends v).card : ℚ) / 3 := by
  unfold d7M1
  have hin : ∑ u : Fin n, d7W1 ends u v = 0 := by
    apply Finset.sum_eq_zero; intro u _
    unfold d7W1; split_ifs with h
    · omega
    · rfl
  have hout : ∑ u : Fin n, d7W1 ends v u = ((nb5 ends v).card : ℚ) / 3 := by
    rw [← Finset.sum_subset (Finset.subset_univ (nb5 ends v))]
    · calc ∑ u ∈ nb5 ends v, d7W1 ends v u
          = ∑ _u ∈ nb5 ends v, (1 / 3 : ℚ) := by
            apply Finset.sum_congr rfl; intro u hu
            have h1 := (Finset.mem_filter.mp hu).2
            simp [d7W1, hv, h1.1, h1.2]
        _ = ((nb5 ends v).card : ℚ) / 3 := by simp [div_eq_mul_inv]
    · intro u _ hu
      have hnot : ¬ (deg ends u = 5 ∧ 0 < mult ends v u) := by simpa [nb5] using hu
      unfold d7W1; split_ifs with h
      · exact absurd ⟨h.2.1, h.2.2⟩ hnot
      · rfl
  rw [hv, hin, hout]; norm_num

private lemma d7M1_of_deg6 (v : Fin n) (hv : deg ends v = 6) : d7M1 ends v = 6 := by
  unfold d7M1
  have hin : ∑ u : Fin n, d7W1 ends u v = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold d7W1; split_ifs <;> [omega; rfl]
  have hout : ∑ u : Fin n, d7W1 ends v u = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold d7W1; split_ifs <;> [omega; rfl]
  rw [hv, hin, hout]; norm_num

private lemma d7M1_of_deg_le4 (v : Fin n) (hv : deg ends v ≤ 4) : d7M1 ends v = (deg ends v : ℚ) := by
  unfold d7M1
  have hin : ∑ u : Fin n, d7W1 ends u v = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold d7W1; split_ifs <;> [omega; rfl]
  have hout : ∑ u : Fin n, d7W1 ends v u = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold d7W1; split_ifs <;> [omega; rfl]
  rw [hin, hout]; ring

private lemma d7M1_of_deg5_has7 {v y : Fin n} (hv : deg ends v = 5) (hy : deg ends y = 7)
    (hpos : 0 < mult ends y v) : 16 / 3 ≤ d7M1 ends v := by
  unfold d7M1
  have hout : ∑ u : Fin n, d7W1 ends v u = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold d7W1; split_ifs <;> [omega; rfl]
  have hin : (1 / 3 : ℚ) ≤ ∑ u : Fin n, d7W1 ends u v := by
    have h1 : d7W1 ends y v = 1 / 3 := by simp [d7W1, hy, hv, hpos]
    rw [← h1]
    exact Finset.single_le_sum (f := fun u => d7W1 ends u v)
      (fun u _ => by unfold d7W1; split_ifs <;> norm_num) (Finset.mem_univ y)
  rw [hv, hout]; norm_num; linarith

private lemma d7Mcnt_add_sum_le (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    {y : Fin n} {Z : Finset (Fin n)} (hdisj : ∀ z ∈ Z, ¬ d7M1 ends z < 16 / 3) :
    d7Mcnt ends y + (∑ z ∈ Z, mult ends y z) ≤ deg ends y :=
  cor24_edge_card_le hloop
    (fun _ he => (Finset.mem_filter.mp he).2.1)
    (fun _ he hz => hdisj _ hz (Finset.mem_filter.mp he).2.2)

private lemma d7M1_of_deg5_no7 {v : Fin n} (hv : deg ends v = 5)
    (hno7 : ∀ y : Fin n, 0 < mult ends v y → deg ends y ≠ 7) : d7M1 ends v = 5 := by
  unfold d7M1
  have hout : ∑ u : Fin n, d7W1 ends v u = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold d7W1; split_ifs <;> [omega; rfl]
  have hin : ∑ u : Fin n, d7W1 ends u v = 0 := by
    apply Finset.sum_eq_zero; intro u _; unfold d7W1; split_ifs with h
    · exact absurd h.1 (hno7 u (by rw [mult_symm]; exact h.2.2))
    · rfl
  rw [hv, hin, hout]; norm_num

private lemma d7_nb5_le_5 (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) (h7 : maxDegree ends = 7)
    {v : Fin n} (hv : deg ends v = 7) : (nb5 ends v).card ≤ 5 := by
  by_contra hgt; push Not at hgt
  have hne : (nb5 ends v).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have ⟨hdx5, hvx_pos⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hvx_pos
  obtain ⟨Z, _, hZ_edges, hZ_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀.symm
  -- At most 1 vertex in Z ∩ nb5 v since each contributes 2 to ∑ (7 - deg w) ≤ 3
  have hZ5_le1 : (Z ∩ nb5 ends v).card ≤ 1 := by
    have hsum_def : ∑ w ∈ Z, (7 - deg ends w) ≤ 3 := by
      have h1 : ∑ w ∈ Z, (7 - deg ends w) + ∑ w ∈ Z, deg ends w = 7 * Z.card := by
        rw [← Finset.sum_add_distrib]
        calc ∑ w ∈ Z, ((7 - deg ends w) + deg ends w) = ∑ _w ∈ Z, 7 := by
              apply Finset.sum_congr rfl; intro w _
              have := h7 ▸ deg_le_maxDegree ends w; omega
          _ = 7 * Z.card := by simp [Nat.mul_comm]
      rw [h7, hdx5, hv] at hZ_sum; omega
    have h2 : 2 * (Z ∩ nb5 ends v).card ≤ ∑ w ∈ Z, (7 - deg ends w) := by
      calc 2 * (Z ∩ nb5 ends v).card
          = ∑ _w ∈ Z ∩ nb5 ends v, 2 := by simp [Nat.mul_comm]
        _ = ∑ w ∈ Z ∩ nb5 ends v, (7 - deg ends w) := by
            apply Finset.sum_congr rfl; intro w hw
            have hdw := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2.1
            omega
        _ ≤ ∑ w ∈ Z, (7 - deg ends w) :=
            Finset.sum_le_sum_of_subset (Finset.inter_subset_left)
    omega
  -- Count edges from v to Z and to nb5 v \ Z: ≥ 3 + (6 - 1) = 8 > 7!
  have hdisj : Disjoint Z (nb5 ends v \ Z) := disjoint_sdiff_self_right
  have hsub : Z ∪ (nb5 ends v \ Z) ⊆ Finset.univ := Finset.subset_univ _
  have htot : (∑ w ∈ Z, mult ends v w) + (∑ w ∈ nb5 ends v \ Z, mult ends v w) ≤ deg ends v := by
    rw [← Finset.sum_union hdisj, ← sum_mult_univ hloop v]
    exact Finset.sum_le_sum_of_subset hsub
  have hout_ge : (nb5 ends v \ Z).card ≤ ∑ w ∈ nb5 ends v \ Z, mult ends v w := by
    calc (nb5 ends v \ Z).card = ∑ _w ∈ nb5 ends v \ Z, 1 := by simp
      _ ≤ ∑ w ∈ nb5 ends v \ Z, mult ends v w := Finset.sum_le_sum fun w hw =>
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2.2
  have hcard_sdiff : (nb5 ends v \ Z).card + (Z ∩ nb5 ends v).card = (nb5 ends v).card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter (nb5 ends v) Z
  rw [h7, hdx5] at hZ_edges
  omega

private lemma d7Mcnt_eq_sum_mult (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (y : Fin n) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n => d7M1 ends x < 16 / 3), mult ends y x =
      d7Mcnt ends y := by
  rw [sum_mult_eq_card_filter hloop y]
  unfold d7Mcnt; congr 1; ext e; simp

private lemma mult_le_d7Mcnt (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {y x : Fin n}
    (hx : d7M1 ends x < 16 / 3) : mult ends y x ≤ d7Mcnt ends y := by
  rw [← d7Mcnt_eq_sum_mult hloop y]
  exact Finset.single_le_sum (f := fun z => mult ends y z) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

private lemma d7M2_ge_of_ge (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {v : Fin n}
    (hv : 16 / 3 ≤ d7M1 ends v) : 16 / 3 ≤ d7M2 ends v := by
  unfold d7M2
  have hin : 0 ≤ ∑ u : Fin n, d7W2 ends u v := Finset.sum_nonneg fun u _ => d7W2_nonneg u v
  have hout : ∑ u : Fin n, d7W2 ends v u ≤ d7M1 ends v - 16 / 3 := by
    by_cases hcond : 6 ≤ deg ends v ∧ 16 / 3 < d7M1 ends v ∧ 0 < d7Mcnt ends v
    · let R := Finset.univ.filter (fun x : Fin n => d7M1 ends x < 16 / 3)
      have hsum : ∑ u : Fin n, d7W2 ends v u =
          ∑ u ∈ R, (mult ends v u : ℚ) * (d7M1 ends v - 16 / 3) / (d7Mcnt ends v : ℚ) := by
        rw [← Finset.sum_subset (Finset.subset_univ R)]
        · apply Finset.sum_congr rfl; intro u hu
          have huR : d7M1 ends u < 16 / 3 := (Finset.mem_filter.mp hu).2
          simp [d7W2, hcond.1, hcond.2.1, huR, hcond.2.2]
        · intro u _ huR
          have hnot : ¬ d7M1 ends u < 16 / 3 := by simpa [R] using huR
          simp [d7W2, hnot]
      rw [hsum, ← Finset.sum_div, ← Finset.sum_mul]
      have hmc : (∑ u ∈ R, (mult ends v u : ℚ)) = (d7Mcnt ends v : ℚ) := by
        exact_mod_cast d7Mcnt_eq_sum_mult hloop v
      rw [hmc]
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcond.2.2))]
    · have hzero : ∑ u : Fin n, d7W2 ends v u = 0 := by
        apply Finset.sum_eq_zero; intro u _
        unfold d7W2; split_ifs with h
        · exact absurd ⟨h.1, h.2.1, h.2.2.2⟩ hcond
        · rfl
      rw [hzero]; linarith
  linarith

private lemma d7M2_eq_of_lt {x : Fin n} (hx : d7M1 ends x < 16 / 3) :
    d7M2 ends x = d7M1 ends x + ∑ y : Fin n, d7W2 ends y x := by
  unfold d7M2
  have hout : ∑ u : Fin n, d7W2 ends x u = 0 := by
    apply Finset.sum_eq_zero; intro u _
    unfold d7W2; split_ifs with h
    · linarith [h.2.1]
    · rfl
  rw [hout, sub_zero]

private lemma d7W2_ge_of_rate (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {y x : Fin n}
    (hx : d7M1 ends x < 16 / 3) (hdy : 6 ≤ deg ends y) (hpos : 0 < mult ends y x)
    {k : ℕ} (hk : 0 < k) (hmk : d7Mcnt ends y ≤ k) {r : ℚ} (hrpos : 0 < r)
    (hr : r * (k : ℚ) ≤ d7M1 ends y - 16 / 3) :
    (mult ends y x : ℚ) * r ≤ d7W2 ends y x := by
  have hmpos : 0 < d7Mcnt ends y := lt_of_lt_of_le hpos (mult_le_d7Mcnt hloop hx)
  have hkposq : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hmposq : (0 : ℚ) < (d7Mcnt ends y : ℚ) := Nat.cast_pos.mpr hmpos
  have hmkq : (d7Mcnt ends y : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hmk
  have hy_gt : 16 / 3 < d7M1 ends y := by nlinarith
  unfold d7W2
  rw [if_pos ⟨hdy, hy_gt, hx, hmpos⟩, le_div_iff₀ hmposq]
  have h1 : r * (d7Mcnt ends y : ℚ) ≤ d7M1 ends y - 16 / 3 := by nlinarith
  calc (mult ends y x : ℚ) * r * (d7Mcnt ends y : ℚ)
      = (mult ends y x : ℚ) * (r * (d7Mcnt ends y : ℚ)) := by ring
    _ ≤ (mult ends y x : ℚ) * (d7M1 ends y - 16 / 3) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

private lemma d7M2_ge_of_all_neighbors_rate (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    {x : Fin n} (hx : d7M1 ends x < 16 / 3) (r : ℚ)
    (hnb : ∀ y : Fin n, 0 < mult ends x y → (mult ends y x : ℚ) * r ≤ d7W2 ends y x) :
    d7M1 ends x + (deg ends x : ℚ) * r ≤ d7M2 ends x := by
  rw [d7M2_eq_of_lt hx]
  have hsum : ∑ y : Fin n, (mult ends y x : ℚ) * r ≤ ∑ y : Fin n, d7W2 ends y x := by
    apply Finset.sum_le_sum; intro y _
    by_cases hp : 0 < mult ends x y
    · exact hnb y hp
    · have h0 : mult ends y x = 0 := by rw [mult_symm]; omega
      rw [h0]; simp [d7W2_nonneg]
  have hdeg : (∑ y : Fin n, (mult ends y x : ℚ)) = (deg ends x : ℚ) := by
    have h1 : ∑ y : Fin n, mult ends y x = deg ends x := by
      calc ∑ y : Fin n, mult ends y x = ∑ y : Fin n, mult ends x y :=
            Finset.sum_congr rfl fun y _ => mult_symm y x
        _ = deg ends x := sum_mult_univ hloop x
    exact_mod_cast h1
  rw [← Finset.sum_mul, hdeg] at hsum
  linarith

/-- Complete proof of H1 for `Δ = 7`: `16 * n ≤ 6 * m`. -/
private theorem delta_seven_bound (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends) (h7 : maxDegree ends = 7) :
    (2 * maxDegree ends + 2) * n ≤ 6 * m := by
  have hcons : ∑ v : Fin n, d7M2 ends v = ∑ v : Fin n, (deg ends v : ℚ) := by
    calc ∑ v : Fin n, d7M2 ends v = ∑ v : Fin n, d7M1 ends v :=
          discharging_conservation (d7M1 ends) (d7W2 ends)
      _ = ∑ v : Fin n, (deg ends v : ℚ) :=
          discharging_conservation (fun v => (deg ends v : ℚ)) (d7W1 ends)
  apply discharging_conclude hloop (d7M2 ends) hcons
  intro x
  have hq7 : ((2 * maxDegree ends + 2 : ℕ) : ℚ) / 3 = 16 / 3 := by rw [h7]; norm_num
  rw [hq7]
  by_cases hx_lt : d7M1 ends x < 16 / 3
  · have hdx_min : 2 ≤ deg ends x := min_deg ends hloop hcrit x
    have hdx_le5 : deg ends x ≤ 5 := by
      have hmax := h7 ▸ deg_le_maxDegree ends x
      by_contra hgt; push Not at hgt
      by_cases h6 : deg ends x = 6
      · rw [d7M1_of_deg6 x h6] at hx_lt; norm_num at hx_lt
      · have h7x : deg ends x = 7 := by omega
        have hnb := d7_nb5_le_5 hloop hcrit h7 h7x
        have hnbq : ((nb5 ends x).card : ℚ) ≤ 5 := Nat.cast_le.mpr hnb
        rw [d7M1_of_deg7 x h7x] at hx_lt; linarith
    -- Helper: any vertex with deg ≥ 6 has d7M1 ≥ 16/3
    have hge6_M1 : ∀ u : Fin n, 6 ≤ deg ends u → 16 / 3 ≤ d7M1 ends u := by
      intro u hu
      have hmax := h7 ▸ deg_le_maxDegree ends u
      by_cases h6 : deg ends u = 6
      · rw [d7M1_of_deg6 u h6]; norm_num
      · have h7u : deg ends u = 7 := by omega
        have hnb := d7_nb5_le_5 hloop hcrit h7 h7u
        have hnbq : ((nb5 ends u).card : ℚ) ≤ 5 := Nat.cast_le.mpr hnb
        rw [d7M1_of_deg7 u h7u]; linarith
    by_cases hdx2 : deg ends x = 2
    · -- deg x = 2: both neighbors have deg 7, nb5 = 0, d7Mcnt = 1 -> each sends 5/3
      have hrate := d7M2_ge_of_all_neighbors_rate hloop hx_lt (5 / 3) (by
        intro y hpos
        have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
        have hle := h7 ▸ deg_le_maxDegree ends y
        have hdy7 : deg ends y = 7 := by omega
        obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hpos
        obtain ⟨Zy, _, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
        have hZy_deg7 : ∀ w ∈ Zy, deg ends w = 7 := by
          intro w hw; have hge := cor24_mem_deg_ge hZy_sum hw
          have hle' := h7 ▸ deg_le_maxDegree ends w; omega
        have hmc : d7Mcnt ends y ≤ 1 := by
          have hle' := d7Mcnt_add_sum_le hloop (y := y) (Z := Zy)
            (fun w hw hlt => by linarith [hge6_M1 w (by rw [hZy_deg7 w hw]; omega)])
          omega
        have hnb0 : (nb5 ends y).card = 0 := by
          let P : Fin n → Prop := fun u => deg ends u = 5 ∨ u = x
          let Ep : Finset (Fin m) := Finset.univ.filter fun e : Fin m => Incident ends e y ∧ P (otherEnd ends e y)
          have hle' : Ep.card + ∑ z ∈ Zy, mult ends y z ≤ deg ends y :=
            cor24_edge_card_le hloop
              (fun _ he => (Finset.mem_filter.mp he).2.1)
              (fun _ he hz => by
                rcases (Finset.mem_filter.mp he).2.2 with h5 | hwx
                · have := hZy_deg7 _ hz; omega
                · have := hZy_deg7 _ hz; rw [hwx] at this; omega)
          have h5_disj : ∀ u ∈ nb5 ends y, u ≠ x := fun u hu hux => by
            have := (Finset.mem_filter.mp hu).2.1; rw [hux] at this; omega
          have h5_le : (nb5 ends y).card + 1 ≤ Ep.card := by
            have hsub : insert x (nb5 ends y) ⊆ Finset.univ.filter P := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | h5
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp h5).2.1⟩
            have hsum_ge : (insert x (nb5 ends y)).card ≤ ∑ u ∈ insert x (nb5 ends y), mult ends y u := by
              calc (insert x (nb5 ends y)).card = ∑ _u ∈ insert x (nb5 ends y), 1 := by simp
                _ ≤ ∑ u ∈ insert x (nb5 ends y), mult ends y u := by
                    apply Finset.sum_le_sum; intro u hu
                    rcases Finset.mem_insert.mp hu with rfl | h5
                    · rw [mult_symm]; exact hpos
                    · exact (Finset.mem_filter.mp h5).2.2
            have hxnot : x ∉ nb5 ends y := fun h => h5_disj x h rfl
            rw [Finset.card_insert_of_notMem hxnot] at hsum_ge
            have hsum_le : ∑ u ∈ insert x (nb5 ends y), mult ends y u ≤
                ∑ u ∈ Finset.univ.filter P, mult ends y u :=
              Finset.sum_le_sum_of_subset hsub
            have hsum_rhs : ∑ u ∈ Finset.univ.filter P, mult ends y u = Ep.card := by
              rw [sum_mult_eq_card_filter hloop y]; unfold Ep; congr 1; ext e; simp
            rw [hsum_rhs] at hsum_le
            omega
          omega
        exact d7W2_ge_of_rate hloop hx_lt (by omega) (by rw [mult_symm]; exact hpos)
          (show 0 < 1 by omega) hmc (by norm_num) (by rw [d7M1_of_deg7 y hdy7, hnb0]; norm_num))
      rw [d7M1_of_deg_le4 x (by omega), hdx2] at hrate; norm_num at hrate; linarith
    · by_cases hdx3 : deg ends x = 3
      · -- deg x = 3
        by_cases hhas6 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 6
        · obtain ⟨y, hxy_pos, hdy6⟩ := hhas6
          obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hxy_pos
          obtain ⟨Zy, _, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
          have hmc_y : d7Mcnt ends y ≤ 1 := by
            have hle' := d7Mcnt_add_sum_le hloop (y := y) (Z := Zy)
              (fun w hw hlt => by
                have hge := cor24_mem_deg_ge hZy_sum hw
                linarith [hge6_M1 w (by omega)])
            omega
          have hwy : (2 / 3 : ℚ) ≤ d7W2 ends y x := by
            have hyx_pos : 0 < mult ends y x := by rw [mult_symm]; exact hxy_pos
            have h1 := d7W2_ge_of_rate hloop hx_lt (by omega) hyx_pos
              (show 0 < 1 by omega) hmc_y (by norm_num : (0 : ℚ) < 2 / 3)
              (by rw [d7M1_of_deg6 y hdy6]; norm_num)
            have hge1 : (1 : ℚ) ≤ (mult ends y x : ℚ) := Nat.one_le_cast.mpr hyx_pos
            linarith
          obtain ⟨Zx, hZx_ne, hZx_edges, hZx_sum, hZx_a⟩ := corollary_2_4 hloop hcrit e₀ he₀.symm
          have hZx_pos : 0 < ∑ z ∈ Zx, mult ends x z := by omega
          have hZx_nonempty : Zx.Nonempty := by
            by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hZx_pos; simp at hZx_pos
          obtain ⟨z, hzZx⟩ := hZx_nonempty
          obtain ⟨hzy, _, hxz_pos⟩ := hZx_ne z hzZx
          have hzx_pos : 0 < mult ends z x := by rw [mult_symm]; exact hxz_pos
          have hdz7 : deg ends z = 7 := by
            have hge := cor24_mem_deg_ge hZx_sum hzZx
            have hle := h7 ▸ deg_le_maxDegree ends z; omega
          have hza := hZx_a (by omega) z hzZx
          let Good := Finset.univ.filter fun f : Fin m =>
            Incident ends f z ∧
              (otherEnd ends f z = y ∨ otherEnd ends f z = x ∨
                2 * maxDegree ends + 2 ≤ deg ends (otherEnd ends f z) + deg ends y + deg ends x)
          have hGood_eq : Good = Finset.univ.filter fun f : Fin m => Incident ends f z := by
            apply Finset.eq_of_subset_of_card_le
            · intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩
            · change deg ends z ≤ Good.card
              change 2 * maxDegree ends + 2 - deg ends y - deg ends x ≤ Good.card at hza; omega
          -- Every incident edge at z goes to {y, x} ∪ {deg 7}: so nb5 z = ∅ and d7Mcnt z ≤ mult z x!
          have hnb0 : (nb5 ends z).card = 0 := by
            unfold nb5
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u _ ⟨hdu5, hzu_pos⟩
            obtain ⟨f, hf⟩ := exists_edge_of_mult_pos hzu_pos
            have hfz : Incident ends f z := by rcases hf with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
            have hfu : otherEnd ends f z = u := by
              unfold otherEnd; rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [h1, h2]
              · have hne' : u ≠ z := by rw [← h1, ← h2]; exact hloop f
                simp [h1, hne']
            have hfG : f ∈ Good := by rw [hGood_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩
            rcases (Finset.mem_filter.mp hfG).2.2 with h1 | h2 | h3 <;> rw [hfu] at *
            · rw [h1] at hdu5; omega
            · rw [h2] at hdu5; omega
            · omega
          have hmc_z : d7Mcnt ends z ≤ mult ends z x := by
            have hsub : (Finset.univ.filter fun f : Fin m =>
                Incident ends f z ∧ d7M1 ends (otherEnd ends f z) < 16 / 3) ⊆
                Finset.univ.filter fun f : Fin m =>
                  ((ends f).1 = z ∧ (ends f).2 = x) ∨ ((ends f).1 = x ∧ (ends f).2 = z) := by
              intro f hf
              have ⟨hfz, hlt⟩ := (Finset.mem_filter.mp hf).2
              have hfG : f ∈ Good := by rw [hGood_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩
              have hox : otherEnd ends f z = x := by
                rcases (Finset.mem_filter.mp hfG).2.2 with hoy | hox | hbig
                · rw [hoy, d7M1_of_deg6 y hdy6] at hlt; norm_num at hlt
                · exact hox
                · linarith [hge6_M1 (otherEnd ends f z) (by omega)]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              unfold otherEnd at hox
              rcases hfz with h1 | h2
              · rw [if_pos h1] at hox; exact Or.inl ⟨h1, hox⟩
              · have hne' : (ends f).1 ≠ z := by rw [← h2]; exact hloop f
                rw [if_neg hne'] at hox; exact Or.inr ⟨hox, h2⟩
            exact Finset.card_le_card hsub
          have hwz : (5 / 3 : ℚ) ≤ d7W2 ends z x := by
            have hmpos : 0 < d7Mcnt ends z := lt_of_lt_of_le hzx_pos (mult_le_d7Mcnt hloop hx_lt)
            have hmeq : d7Mcnt ends z = mult ends z x := le_antisymm hmc_z (mult_le_d7Mcnt hloop hx_lt)
            unfold d7W2
            rw [if_pos ⟨by omega, by rw [d7M1_of_deg7 z hdz7, hnb0]; norm_num, hx_lt, hmpos⟩,
                d7M1_of_deg7 z hdz7, hnb0, hmeq]
            rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hzx_pos))]
            norm_num
          rw [d7M2_eq_of_lt hx_lt, d7M1_of_deg_le4 x (by omega), hdx3]
          have hpair : d7W2 ends y x + d7W2 ends z x ≤ ∑ u : Fin n, d7W2 ends u x := by
            calc d7W2 ends y x + d7W2 ends z x = ∑ u ∈ ({y, z} : Finset (Fin n)), d7W2 ends u x := by
                  rw [Finset.sum_pair hzy.symm]
              _ ≤ ∑ u : Fin n, d7W2 ends u x :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => d7W2_nonneg _ _
          norm_num; linarith
        · -- deg x = 3, all neighbors have deg 7
          push Not at hhas6
          have hrate := d7M2_ge_of_all_neighbors_rate hloop hx_lt (5 / 6) (by
            intro y hpos
            have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
            have hle := h7 ▸ deg_le_maxDegree ends y
            have hne6 := hhas6 y hpos
            have hdy7 : deg ends y = 7 := by omega
            obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hpos
            obtain ⟨Zy, _, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
            -- Every w ∈ Zy has deg w ≥ 6, so disjoint from BOTH d7Mcnt y and nb5 y; also nb5 y is disjoint from d7Mcnt y!
            have hZy_ge6 : ∀ w ∈ Zy, 6 ≤ deg ends w := fun w hw => by
              have := cor24_mem_deg_ge hZy_sum hw; omega
            have hsum_mc_nb : d7Mcnt ends y + (nb5 ends y).card ≤ 2 := by
              let A := Finset.univ.filter fun e : Fin m => Incident ends e y ∧ d7M1 ends (otherEnd ends e y) < 16 / 3
              let B := Finset.univ.filter fun e : Fin m => Incident ends e y ∧ otherEnd ends e y ∈ nb5 ends y
              have hAB_disj : Disjoint A B := by
                rw [Finset.disjoint_left]; intro e hA hB
                have hlt := (Finset.mem_filter.mp hA).2.2
                have h5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).2.2).2
                linarith [d7M1_of_deg5_has7 h5.1 hdy7 h5.2]
              have hle' : (A ∪ B).card + ∑ z ∈ Zy, mult ends y z ≤ deg ends y :=
                cor24_edge_card_le hloop
                  (fun e he => by
                    rcases Finset.mem_union.mp he with hA | hB
                    · exact (Finset.mem_filter.mp hA).2.1
                    · exact (Finset.mem_filter.mp hB).2.1)
                  (fun e he hw => by
                    rcases Finset.mem_union.mp he with hA | hB
                    · linarith [hge6_M1 _ (hZy_ge6 _ hw), (Finset.mem_filter.mp hA).2.2]
                    · have h5w := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).2.2).2.1
                      have := hZy_ge6 _ hw; omega)
              have hB_ge : (nb5 ends y).card ≤ B.card := by
                rw [← sum_mult_eq_card_filter hloop y (nb5 ends y)]
                calc (nb5 ends y).card = ∑ _u ∈ nb5 ends y, 1 := by simp
                  _ ≤ ∑ u ∈ nb5 ends y, mult ends y u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2.2
              rw [Finset.card_union_of_disjoint hAB_disj] at hle'
              have hA_eq : A.card = d7Mcnt ends y := rfl
              omega
            have hmpos : 0 < d7Mcnt ends y :=
              lt_of_lt_of_le (by rw [mult_symm]; exact hpos) (mult_le_d7Mcnt hloop hx_lt)
            by_cases hnb0 : (nb5 ends y).card = 0
            · exact d7W2_ge_of_rate hloop hx_lt (by omega) (by rw [mult_symm]; exact hpos)
                (show 0 < 2 by omega) (by omega) (by norm_num) (by rw [d7M1_of_deg7 y hdy7, hnb0]; norm_num)
            · have hmc1 : d7Mcnt ends y ≤ 1 := by omega
              have hnb1 : (nb5 ends y).card ≤ 1 := by omega
              have hnb1q : ((nb5 ends y).card : ℚ) ≤ 1 := Nat.cast_le.mpr hnb1
              exact d7W2_ge_of_rate hloop hx_lt (by omega) (by rw [mult_symm]; exact hpos)
                (show 0 < 1 by omega) hmc1 (by norm_num) (by rw [d7M1_of_deg7 y hdy7]; linarith))
          rw [d7M1_of_deg_le4 x (by omega), hdx3] at hrate; norm_num at hrate; linarith
      · by_cases hdx4 : deg ends x = 4
        · -- deg x = 4
          by_cases hhas5 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 5
          · -- (4, 5) edge: ONE z ∈ Zx has deg 7, nb5 z ≤ 1, d7Mcnt z = mult z x -> sends ≥ 4/3!
            obtain ⟨y, hxy_pos, hdy5⟩ := hhas5
            obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hxy_pos
            obtain ⟨Zx, hZx_ne, hZx_edges, hZx_sum, hZx_a⟩ := corollary_2_4 hloop hcrit e₀ he₀.symm
            have hZx_pos : 0 < ∑ z ∈ Zx, mult ends x z := by omega
            have hZx_nonempty : Zx.Nonempty := by
              by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hZx_pos; simp at hZx_pos
            obtain ⟨z, hzZx⟩ := hZx_nonempty
            obtain ⟨_, _, hxz_pos⟩ := hZx_ne z hzZx
            have hzx_pos : 0 < mult ends z x := by rw [mult_symm]; exact hxz_pos
            have hdz7 : deg ends z = 7 := by
              have hge := cor24_mem_deg_ge hZx_sum hzZx
              have hle := h7 ▸ deg_le_maxDegree ends z; omega
            have hza := hZx_a (by omega) z hzZx
            let Good := Finset.univ.filter fun f : Fin m =>
              Incident ends f z ∧
                (otherEnd ends f z = y ∨ otherEnd ends f z = x ∨
                  2 * maxDegree ends + 2 ≤ deg ends (otherEnd ends f z) + deg ends y + deg ends x)
            have hGood_eq : Good = Finset.univ.filter fun f : Fin m => Incident ends f z := by
              apply Finset.eq_of_subset_of_card_le
              · intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩
              · change deg ends z ≤ Good.card
                change 2 * maxDegree ends + 2 - deg ends y - deg ends x ≤ Good.card at hza; omega
            have hnb1 : (nb5 ends z).card ≤ 1 := by
              have hsub : nb5 ends z ⊆ {y} := by
                intro u hu
                have ⟨hdu5, hzu_pos⟩ := (Finset.mem_filter.mp hu).2
                obtain ⟨f, hf⟩ := exists_edge_of_mult_pos hzu_pos
                have hfz : Incident ends f z := by rcases hf with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
                have hfu : otherEnd ends f z = u := by
                  unfold otherEnd; rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · simp [h1, h2]
                  · have hne' : u ≠ z := by rw [← h1, ← h2]; exact hloop f
                    simp [h1, hne']
                have hfG : f ∈ Good := by rw [hGood_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩
                rw [Finset.mem_singleton]
                rcases (Finset.mem_filter.mp hfG).2.2 with h1 | h2 | h3 <;> rw [hfu] at *
                · exact h1
                · rw [h2] at hdu5; omega
                · omega
              exact (Finset.card_le_card hsub).trans (by simp)
            have hmc_z : d7Mcnt ends z ≤ mult ends z x := by
              have hsub : (Finset.univ.filter fun f : Fin m =>
                  Incident ends f z ∧ d7M1 ends (otherEnd ends f z) < 16 / 3) ⊆
                  Finset.univ.filter fun f : Fin m =>
                    ((ends f).1 = z ∧ (ends f).2 = x) ∨ ((ends f).1 = x ∧ (ends f).2 = z) := by
                intro f hf
                have ⟨hfz, hlt⟩ := (Finset.mem_filter.mp hf).2
                have hfG : f ∈ Good := by rw [hGood_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩
                have hox : otherEnd ends f z = x := by
                  rcases (Finset.mem_filter.mp hfG).2.2 with hoy | hox | hbig
                  · have hzy_pos : 0 < mult ends z y := by
                      refine Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                      unfold otherEnd at hoy
                      rcases hfz with h1 | h2
                      · rw [if_pos h1] at hoy; exact Or.inl ⟨h1, hoy⟩
                      · have hne' : (ends f).1 ≠ z := by rw [← h2]; exact hloop f
                        rw [if_neg hne'] at hoy; exact Or.inr ⟨hoy, h2⟩
                    rw [hoy] at hlt
                    linarith [d7M1_of_deg5_has7 hdy5 hdz7 hzy_pos]
                  · exact hox
                  · linarith [hge6_M1 (otherEnd ends f z) (by omega)]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                unfold otherEnd at hox
                rcases hfz with h1 | h2
                · rw [if_pos h1] at hox; exact Or.inl ⟨h1, hox⟩
                · have hne' : (ends f).1 ≠ z := by rw [← h2]; exact hloop f
                  rw [if_neg hne'] at hox; exact Or.inr ⟨hox, h2⟩
              exact Finset.card_le_card hsub
            have hwz : (4 / 3 : ℚ) ≤ d7W2 ends z x := by
              have hmpos : 0 < d7Mcnt ends z := lt_of_lt_of_le hzx_pos (mult_le_d7Mcnt hloop hx_lt)
              have hmeq : d7Mcnt ends z = mult ends z x := le_antisymm hmc_z (mult_le_d7Mcnt hloop hx_lt)
              have hnb1q : ((nb5 ends z).card : ℚ) ≤ 1 := Nat.cast_le.mpr hnb1
              have hgt : 16 / 3 < d7M1 ends z := by rw [d7M1_of_deg7 z hdz7]; linarith
              unfold d7W2
              rw [if_pos ⟨by omega, hgt, hx_lt, hmpos⟩, hmeq]
              rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hzx_pos)), d7M1_of_deg7 z hdz7]
              linarith
            rw [d7M2_eq_of_lt hx_lt, d7M1_of_deg_le4 x (by omega), hdx4]
            have hsingle : d7W2 ends z x ≤ ∑ u : Fin n, d7W2 ends u x :=
              Finset.single_le_sum (fun u _ => d7W2_nonneg u x) (Finset.mem_univ z)
            norm_num; linarith
          · -- deg x = 4, all neighbors have deg 6 or 7: every edge sends ≥ 1/3!
            push Not at hhas5
            have hrate := d7M2_ge_of_all_neighbors_rate hloop hx_lt (1 / 3) (by
              intro y hpos
              have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
              have hle := h7 ▸ deg_le_maxDegree ends y
              have hne5 := hhas5 y hpos
              obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hpos
              obtain ⟨Zy, hZy_ne, hZy_edges, hZy_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀
              by_cases hdy6 : deg ends y = 6
              · have hmc : d7Mcnt ends y ≤ 2 := by
                  have hle' := d7Mcnt_add_sum_le hloop (y := y) (Z := Zy)
                    (fun w hw hlt => by
                      have hge := cor24_mem_deg_ge hZy_sum hw
                      linarith [hge6_M1 w (by omega)])
                  omega
                exact d7W2_ge_of_rate hloop hx_lt (by omega) (by rw [mult_symm]; exact hpos)
                  (show 0 < 2 by omega) hmc (by norm_num) (by rw [d7M1_of_deg6 y hdy6]; norm_num)
              · -- deg y = 7: Table 1 unified algebraic bound!
                have hdy7 : deg ends y = 7 := by omega
                have hZ5_le1 : (Zy ∩ nb5 ends y).card ≤ 1 := by
                  have hsum_def : ∑ w ∈ Zy, (7 - deg ends w) ≤ 2 := by
                    have h1 : ∑ w ∈ Zy, (7 - deg ends w) + ∑ w ∈ Zy, deg ends w = 7 * Zy.card := by
                      rw [← Finset.sum_add_distrib]
                      calc ∑ w ∈ Zy, ((7 - deg ends w) + deg ends w) = ∑ _w ∈ Zy, 7 := by
                            apply Finset.sum_congr rfl; intro w _
                            have := h7 ▸ deg_le_maxDegree ends w; omega
                        _ = 7 * Zy.card := by simp [Nat.mul_comm]
                    rw [h7, hdx4, hdy7] at hZy_sum; omega
                  have h2 : 2 * (Zy ∩ nb5 ends y).card ≤ ∑ w ∈ Zy, (7 - deg ends w) := by
                    calc 2 * (Zy ∩ nb5 ends y).card
                        = ∑ _w ∈ Zy ∩ nb5 ends y, 2 := by simp [Nat.mul_comm]
                      _ = ∑ w ∈ Zy ∩ nb5 ends y, (7 - deg ends w) := by
                          apply Finset.sum_congr rfl; intro w hw
                          have hdw := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2.1; omega
                      _ ≤ ∑ w ∈ Zy, (7 - deg ends w) := Finset.sum_le_sum_of_subset Finset.inter_subset_left
                  omega
                -- d7Mcnt y + (nb5 y \ Zy).card ≤ 3!
                have hmc_kout : d7Mcnt ends y + (nb5 ends y \ Zy).card ≤ 3 := by
                  let A := Finset.univ.filter fun e : Fin m => Incident ends e y ∧ d7M1 ends (otherEnd ends e y) < 16 / 3
                  let B := Finset.univ.filter fun e : Fin m => Incident ends e y ∧ otherEnd ends e y ∈ nb5 ends y \ Zy
                  have hAB_disj : Disjoint A B := by
                    rw [Finset.disjoint_left]; intro e hA hB
                    have hlt := (Finset.mem_filter.mp hA).2.2
                    have h5 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB).2.2).1).2
                    linarith [d7M1_of_deg5_has7 h5.1 hdy7 h5.2]
                  have hle' : (A ∪ B).card + ∑ z ∈ Zy, mult ends y z ≤ deg ends y :=
                    cor24_edge_card_le hloop
                      (fun e he => by
                        rcases Finset.mem_union.mp he with hA | hB
                        · exact (Finset.mem_filter.mp hA).2.1
                        · exact (Finset.mem_filter.mp hB).2.1)
                      (fun e he hw => by
                        rcases Finset.mem_union.mp he with hA | hB
                        · have hge := cor24_mem_deg_ge hZy_sum hw
                          have hposw := (hZy_ne _ hw).2.2
                          have hlt := (Finset.mem_filter.mp hA).2.2
                          by_cases h5 : deg ends (otherEnd ends e y) = 5
                          · linarith [d7M1_of_deg5_has7 h5 hdy7 hposw]
                          · linarith [hge6_M1 (otherEnd ends e y) (by omega)]
                        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB).2.2).2 hw)
                  have hB_ge : (nb5 ends y \ Zy).card ≤ B.card := by
                    rw [← sum_mult_eq_card_filter hloop y (nb5 ends y \ Zy)]
                    calc (nb5 ends y \ Zy).card = ∑ _u ∈ nb5 ends y \ Zy, 1 := by simp
                      _ ≤ ∑ u ∈ nb5 ends y \ Zy, mult ends y u :=
                          Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2.2
                  rw [Finset.card_union_of_disjoint hAB_disj] at hle'
                  have hA_eq : A.card = d7Mcnt ends y := rfl
                  rw [h7, hdx4] at hZy_edges
                  omega
                have hcard_sdiff : (nb5 ends y \ Zy).card + (Zy ∩ nb5 ends y).card = (nb5 ends y).card := by
                  rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter (nb5 ends y) Zy
                have hnb_le : (nb5 ends y).card + d7Mcnt ends y ≤ 4 := by omega
                have hmpos : 0 < d7Mcnt ends y :=
                  lt_of_lt_of_le (by rw [mult_symm]; exact hpos) (mult_le_d7Mcnt hloop hx_lt)
                have hnb_q : ((nb5 ends y).card : ℚ) + (d7Mcnt ends y : ℚ) ≤ 4 := by exact_mod_cast hnb_le
                exact d7W2_ge_of_rate hloop hx_lt (by omega) (by rw [mult_symm]; exact hpos)
                  hmpos le_rfl (by norm_num) (by rw [d7M1_of_deg7 y hdy7]; linarith))
            rw [d7M1_of_deg_le4 x (by omega), hdx4] at hrate; norm_num at hrate; linarith
        · -- deg x = 5 with d7M1 x < 16/3 (so x has NO 7-neighbor!)
          have hdx5 : deg ends x = 5 := by omega
          have hno7 : ∀ y : Fin n, 0 < mult ends x y → deg ends y ≠ 7 := by
            intro y hpos hdy7
            linarith [d7M1_of_deg5_has7 hdx5 hdy7 (by rw [mult_symm]; exact hpos)]
          have hM1x : d7M1 ends x = 5 := d7M1_of_deg5_no7 hdx5 hno7
          -- x has NO 4-neighbor (else Zx gives a 7-neighbor!)
          have hno4 : ∀ y : Fin n, 0 < mult ends x y → deg ends y ≠ 4 := by
            intro y hpos hdy4
            obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hpos
            obtain ⟨Zx, hZx_ne, hZx_edges, hZx_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀.symm
            have hZx_pos : 0 < ∑ z ∈ Zx, mult ends x z := by omega
            have hZx_nonempty : Zx.Nonempty := by
              by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hZx_pos; simp at hZx_pos
            obtain ⟨z, hzZx⟩ := hZx_nonempty
            have hdz7 : deg ends z = 7 := by
              have hge := cor24_mem_deg_ge hZx_sum hzZx
              have hle := h7 ▸ deg_le_maxDegree ends z; omega
            exact hno7 z (hZx_ne z hzZx).2.2 hdz7
          by_cases hhas5 : ∃ y : Fin n, 0 < mult ends x y ∧ deg ends y = 5
          · obtain ⟨y, hxy_pos, hdy5⟩ := hhas5
            obtain ⟨e₀, he₀⟩ := exists_edge_of_mult_pos hxy_pos
            obtain ⟨Zx, hZx_ne, hZx_edges, hZx_sum, _⟩ := corollary_2_4 hloop hcrit e₀ he₀.symm
            have hZdeg6 : ∀ z ∈ Zx, deg ends z = 6 := by
              intro z hz
              have hge := cor24_mem_deg_ge hZx_sum hz
              have hle := h7 ▸ deg_le_maxDegree ends z
              have hne7 := hno7 z (hZx_ne z hz).2.2
              omega
            have hsum_w : (∑ z ∈ Zx, (mult ends z x : ℚ)) * (1 / 9) ≤ ∑ z : Fin n, d7W2 ends z x := by
              rw [Finset.sum_mul]
              calc ∑ z ∈ Zx, (mult ends z x : ℚ) * (1 / 9)
                  ≤ ∑ z ∈ Zx, d7W2 ends z x := by
                    apply Finset.sum_le_sum; intro z hz
                    by_cases hpos : 0 < mult ends z x
                    · have hmc6 : d7Mcnt ends z ≤ 6 := by
                        calc d7Mcnt ends z ≤ deg ends z := Finset.card_le_card fun e he =>
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
                          _ = 6 := hZdeg6 z hz
                      exact d7W2_ge_of_rate hloop hx_lt (by rw [hZdeg6 z hz]) hpos
                        (show 0 < 6 by omega) hmc6 (by norm_num) (by rw [d7M1_of_deg6 z (hZdeg6 z hz)]; norm_num)
                    · have h0 : mult ends z x = 0 := by omega
                      rw [h0]; simp [d7W2_nonneg]
                _ ≤ ∑ z : Fin n, d7W2 ends z x :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => d7W2_nonneg _ _
            have hZx_ge : (3 : ℚ) ≤ ∑ z ∈ Zx, (mult ends z x : ℚ) := by
              have h1 : 3 ≤ ∑ z ∈ Zx, mult ends z x := by
                have heq : ∑ z ∈ Zx, mult ends z x = ∑ z ∈ Zx, mult ends x z :=
                  Finset.sum_congr rfl fun z _ => mult_symm z x
                rw [heq]; omega
              exact_mod_cast h1
            rw [d7M2_eq_of_lt hx_lt, hM1x]; norm_num at *; linarith
          · push Not at hhas5
            have hrate := d7M2_ge_of_all_neighbors_rate hloop hx_lt (1 / 9) (by
              intro y hpos
              have hb := edge_deg_bound_of_mult_pos hloop hcrit hpos
              have hle := h7 ▸ deg_le_maxDegree ends y
              have hdy6 : deg ends y = 6 := by
                have := hno7 y hpos; have := hno4 y hpos; have := hhas5 y hpos; omega
              have hmc6 : d7Mcnt ends y ≤ 6 := by
                calc d7Mcnt ends y ≤ deg ends y := Finset.card_le_card fun e he =>
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
                  _ = 6 := hdy6
              exact d7W2_ge_of_rate hloop hx_lt (by omega) (by rw [mult_symm]; exact hpos)
                (show 0 < 6 by omega) hmc6 (by norm_num) (by rw [d7M1_of_deg6 y hdy6]; norm_num))
            rw [hM1x, hdx5] at hrate; norm_num at hrate; linarith
  · push Not at hx_lt
    exact d7M2_ge_of_ge hloop hx_lt

end DeltaSeven

end Discharging

theorem main : OMA.R_arxiv_2606_12271_R1.H1 := by
  intro n m ends hloop hge3 hle8 hcrit _hodd
  have hcases : maxDegree ends = 3 ∨ maxDegree ends = 7 ∨
      (maxDegree ends = 4 ∨ maxDegree ends = 5 ∨ maxDegree ends = 6 ∨ maxDegree ends = 8) := by
    omega
  rcases hcases with h3 | h7 | hstd
  · exact delta_three_bound hloop hcrit h3
  · exact delta_seven_bound hloop hcrit h7
  · exact delta_std_bound hloop hcrit hstd

end OMA.P_arxiv_2606_12271_R1_H1

theorem OMA.solution : OMA.R_arxiv_2606_12271_R1.H1 :=
  OMA.P_arxiv_2606_12271_R1_H1.main
