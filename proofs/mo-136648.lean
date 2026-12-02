import OMAStatements.S_mo_136648

/-!
# Proof of MO-136648: Counting trees and graphs with specified root-distance counts

Credit: @bdolan02 (Antigravity / Gemini 4 Neon)

Unified orbit-stabilizer / double-counting proof for all `(rooted, trees, cap)`:
For any isomorphism class `O = isoClass d rooted G₀` of eligible graphs, let `Γ` be the
group of permutations of `Vertex d` (fixing `root d` when `rooted = true`), and consider
`P(O) = {p ∈ Γ | fixedLayers d (permGraph p G₀)}`.
* Counting `P(O)` by fibers of `p ↦ permGraph p G₀` yields
  `|P(O)| = |O ∩ Fixed| * automorphisms d rooted G₀`.
* Counting `P(O)` by fibers of `p ↦ p.symm (root d)` over eligible roots `R(G₀)` yields
  `|P(O)| = |R(G₀)| * ∏ i : Fin k, (d i)!`, because fixing a root `r ∈ R(G₀)` forces `p`
  to map each distance layer `{w | G₀.dist r w = i + 1}` bijectively onto layer `i + 1`.
Equating the two counts shows that each isomorphism class contributes `1` to `labeledSum`.
-/

namespace MO136648Proof

open OMA.S_mo_136648

section Core

open scoped Classical

variable {k : ℕ} {d : Fin k → ℕ}

/-! ### 1. Group action of `Equiv.Perm (Vertex d)` on `Graph d` -/

def permGraph (p : Equiv.Perm (Vertex d)) (G : Graph d) : Graph d where
  Adj u v := G.Adj (p.symm u) (p.symm v)
  symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
  loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩

def permIso (p : Equiv.Perm (Vertex d)) (G : Graph d) : G ≃g permGraph p G where
  toEquiv := p
  map_rel_iff' := by intro a b; simp [permGraph]

lemma permGraph_one (G : Graph d) : permGraph (1 : Equiv.Perm (Vertex d)) G = G := by
  ext u v; rfl

lemma permGraph_mul (p q : Equiv.Perm (Vertex d)) (G : Graph d) :
    permGraph (p * q) G = permGraph p (permGraph q G) := by
  ext u v; rfl

lemma permGraph_symm_self (p : Equiv.Perm (Vertex d)) (G : Graph d) :
    permGraph p.symm (permGraph p G) = G := by
  rw [← permGraph_mul]
  have h1 : p.symm * p = 1 := by ext x; simp
  rw [h1, permGraph_one]

lemma permGraph_eq_iff_adj (p : Equiv.Perm (Vertex d)) (G J : Graph d) :
    permGraph p G = J ↔ ∀ u v, J.Adj (p u) (p v) ↔ G.Adj u v := by
  constructor
  · rintro rfl u v
    simp [permGraph]
  · intro h
    ext u v
    have h1 := h (p.symm u) (p.symm v)
    simp only [Equiv.apply_symm_apply] at h1
    exact h1.symm

lemma isoClass_iff_exists_perm (rooted : Bool) (G J : Graph d) :
    J ∈ isoClass d rooted G ↔
      ∃ p : Equiv.Perm (Vertex d), (rooted = true → p (root d) = root d) ∧ permGraph p G = J := by
  constructor
  · rintro ⟨e, hr⟩
    refine ⟨e.toEquiv, hr, ?_⟩
    rw [permGraph_eq_iff_adj]
    intro u v
    exact e.map_rel_iff
  · rintro ⟨p, hr, rfl⟩
    exact ⟨permIso p G, hr⟩

lemma self_mem_isoClass (rooted : Bool) (G : Graph d) : G ∈ isoClass d rooted G := by
  rw [isoClass_iff_exists_perm]
  exact ⟨1, fun _ => rfl, permGraph_one G⟩

lemma isoClass_eq_of_mem {rooted : Bool} {G J : Graph d} (h : J ∈ isoClass d rooted G) :
    isoClass d rooted J = isoClass d rooted G := by
  rw [isoClass_iff_exists_perm] at h
  rcases h with ⟨p, hp, rfl⟩
  ext K
  rw [isoClass_iff_exists_perm, isoClass_iff_exists_perm]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q * p, fun hr => ?_, permGraph_mul q p G⟩
    simp [hp hr, hq hr]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q * p.symm, fun hr => ?_, ?_⟩
    · have hp' : p.symm (root d) = root d := by
        have := congrArg p.symm (hp hr)
        simpa using this.symm
      simp [hp', hq hr]
    · rw [← permGraph_mul]
      have h1 : q * p.symm * p = q := by ext x; simp
      rw [h1]

/-! ### 2. Isomorphism invariance of distances, `profile`, `graphConditions`, `automorphisms` -/

lemma iso_walk_iff {G J : Graph d} (e : G ≃g J) (u v : Vertex d) (n : ℕ) :
    (∃ w : G.Walk u v, w.length = n) ↔ (∃ w : J.Walk (e u) (e v), w.length = n) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.map e.toHom, by simp⟩
  · rintro ⟨w, rfl⟩
    refine ⟨(w.map e.symm.toHom).copy (by simp) (by simp), by simp⟩

lemma iso_reachable_iff {G J : Graph d} (e : G ≃g J) (u v : Vertex d) :
    G.Reachable u v ↔ J.Reachable (e u) (e v) := by
  constructor
  · rintro ⟨w⟩; exact ⟨w.map e.toHom⟩
  · rintro ⟨w⟩; exact ⟨(w.map e.symm.toHom).copy (by simp) (by simp)⟩

lemma iso_edist_eq {G J : Graph d} (e : G ≃g J) (u v : Vertex d) :
    J.edist (e u) (e v) = G.edist u v := by
  apply le_antisymm
  · conv_rhs => rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    simpa using SimpleGraph.edist_le (w.map e.toHom)
  · conv_rhs => rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    have h1 := SimpleGraph.edist_le ((w.map e.symm.toHom).copy (u' := u) (v' := v) (by simp) (by simp))
    simpa using h1

lemma iso_dist_eq {G J : Graph d} (e : G ≃g J) (u v : Vertex d) :
    J.dist (e u) (e v) = G.dist u v := by
  unfold SimpleGraph.dist
  rw [iso_edist_eq e u v]

lemma iso_connected_iff {G J : Graph d} (e : G ≃g J) : G.Connected ↔ J.Connected := by
  constructor
  · intro hG
    refine ⟨fun u v => ?_⟩
    have hr := (iso_reachable_iff e (e.symm u) (e.symm v)).mp (hG (e.symm u) (e.symm v))
    simpa using hr
  · intro hJ
    refine ⟨fun u v => (iso_reachable_iff e u v).mpr (hJ (e u) (e v))⟩

lemma iso_ediam_eq {G J : Graph d} (e : G ≃g J) : J.ediam = G.ediam := by
  unfold SimpleGraph.ediam
  calc ⨆ u, ⨆ v, J.edist u v
      = ⨆ u, ⨆ v, J.edist (e u) v := (Equiv.iSup_comp e.toEquiv).symm
    _ = ⨆ u, ⨆ v, J.edist (e u) (e v) := by
        congr 1; ext u; exact (Equiv.iSup_comp e.toEquiv).symm
    _ = ⨆ u, ⨆ v, G.edist u v := by
        congr 1; ext u; congr 1; ext v; exact iso_edist_eq e u v

lemma iso_diam_eq {G J : Graph d} (e : G ≃g J) : J.diam = G.diam := by
  unfold SimpleGraph.diam
  rw [iso_ediam_eq e]

lemma iso_isAcyclic_iff {G J : Graph d} (e : G ≃g J) : G.IsAcyclic ↔ J.IsAcyclic := by
  constructor
  · intro hG v c hc
    have hc' : (c.map e.symm.toHom).IsCycle :=
      SimpleGraph.Walk.IsCycle.map (f := e.symm.toHom) e.symm.injective hc
    exact hG (c.map e.symm.toHom) hc'
  · intro hJ v c hc
    have hc' : (c.map e.toHom).IsCycle :=
      SimpleGraph.Walk.IsCycle.map (f := e.toHom) e.injective hc
    exact hJ (c.map e.toHom) hc'

lemma iso_isTree_iff {G J : Graph d} (e : G ≃g J) : G.IsTree ↔ J.IsTree := by
  constructor
  · intro h
    exact ⟨(iso_connected_iff e).mp h.connected, (iso_isAcyclic_iff e).mp h.isAcyclic⟩
  · intro h
    exact ⟨(iso_connected_iff e).mpr h.connected, (iso_isAcyclic_iff e).mpr h.isAcyclic⟩

lemma iso_neighborSet_ncard {G J : Graph d} (e : G ≃g J) (v : Vertex d) :
    (J.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  have himg : e '' G.neighborSet v = J.neighborSet (e v) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact e.map_rel_iff.mpr hu
    · intro hw
      refine ⟨e.symm w, ?_, by simp⟩
      have : J.Adj (e v) (e (e.symm w)) := by simpa using hw
      exact e.map_rel_iff.mp this
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

lemma iso_graphConditions_iff {G J : Graph d} (e : G ≃g J) (trees : Bool) (cap : Option ℕ) :
    graphConditions trees cap G ↔ graphConditions trees cap J := by
  unfold graphConditions
  refine ⟨fun ⟨hc, hd, ht, hcap⟩ => ?_, fun ⟨hc, hd, ht, hcap⟩ => ?_⟩
  · refine ⟨(iso_connected_iff e).mp hc, by rw [iso_diam_eq e, hd],
      fun h => (iso_isTree_iff e).mp (ht h), fun c hc' v => ?_⟩
    have := hcap c hc' (e.symm v)
    rw [← iso_neighborSet_ncard e (e.symm v)] at this
    simpa using this
  · refine ⟨(iso_connected_iff e).mpr hc, by rw [← iso_diam_eq e, hd],
      fun h => (iso_isTree_iff e).mpr (ht h), fun c hc' v => ?_⟩
    have := hcap c hc' (e v)
    rwa [iso_neighborSet_ncard e v] at this

lemma iso_profile_iff {G J : Graph d} (e : G ≃g J) (r : Vertex d) :
    profile d G r ↔ profile d J (e r) := by
  unfold profile
  refine forall_congr' fun i => ?_
  have himg : e '' {v : Vertex d | G.dist r v = i.val + 1} =
      {w : Vertex d | J.dist (e r) w = i.val + 1} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [iso_dist_eq e r v, hv]
    · intro hw
      refine ⟨e.symm w, ?_, by simp⟩
      have h1 : J.dist (e r) (e (e.symm w)) = i.val + 1 := by simpa using hw
      rwa [iso_dist_eq e r (e.symm w)] at h1
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

lemma iso_profile_roots_ncard {G J : Graph d} (e : G ≃g J) :
    {w : Vertex d | profile d J w}.ncard = {v : Vertex d | profile d G v}.ncard := by
  have himg : e '' {v : Vertex d | profile d G v} = {w : Vertex d | profile d J w} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (iso_profile_iff e v).mp hv
    · intro hw
      refine ⟨e.symm w, ?_, by simp⟩
      have h1 : profile d J (e (e.symm w)) := by simpa using hw
      exact (iso_profile_iff e (e.symm w)).mpr h1
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

lemma automorphisms_eq_card_stab (rooted : Bool) (G : Graph d) :
    automorphisms d rooted G =
      (Finset.univ.filter fun p : Equiv.Perm (Vertex d) =>
        (rooted = true → p (root d) = root d) ∧ permGraph p G = G).card := by
  unfold automorphisms
  have hset : {p : Equiv.Perm (Vertex d) | (rooted = true → p (root d) = root d) ∧
      ∀ u v, G.Adj (p u) (p v) ↔ G.Adj u v} =
      ↑(Finset.univ.filter fun p : Equiv.Perm (Vertex d) =>
        (rooted = true → p (root d) = root d) ∧ permGraph p G = G) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and,
      permGraph_eq_iff_adj]
  rw [hset, Set.ncard_coe_finset]

lemma automorphisms_eq_of_mem_isoClass {rooted : Bool} {G J : Graph d}
    (h : J ∈ isoClass d rooted G) :
    automorphisms d rooted J = automorphisms d rooted G := by
  rw [isoClass_iff_exists_perm] at h
  rcases h with ⟨q, hq, rfl⟩
  rw [automorphisms_eq_card_stab, automorphisms_eq_card_stab]
  have hq_symm : rooted = true → q.symm (root d) = root d := fun hr => by
    have := congrArg q.symm (hq hr)
    simpa using this.symm
  refine Finset.card_bij (fun p _ => q.symm * p * q) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨fun hr => ?_, ?_⟩
    · simp [hq hr, hp.1 hr, hq_symm hr]
    · rw [permGraph_mul, permGraph_mul, hp.2, permGraph_symm_self]
  · intro p₁ _ p₂ _ heq
    ext x
    have h1 := Equiv.congr_fun heq (q.symm x)
    have h2 := congrArg q h1
    simpa using h2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨q * p * q.symm, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hr => ?_, ?_⟩
    · simp [hq_symm hr, hp.1 hr, hq hr]
    · rw [permGraph_mul, permGraph_mul, permGraph_symm_self, hp.2]

/-! ### 3. Exact characterization of `fixedLayers d G` via distances from `root d` -/

lemma level_eq_zero_iff (v : Vertex d) : level (d := d) v = 0 ↔ v = root d := by
  cases v with
  | inl u => cases u; simp [level, root]
  | inr p => simp [level, root]

lemma fixedLayers_connected_and_dist {G : Graph d} (hfl : fixedLayers d G) :
    G.Connected ∧ ∀ v : Vertex d, G.dist (root d) v = level (d := d) v := by
  have hwalk_ex : ∀ m : ℕ, ∀ v : Vertex d, level (d := d) v = m →
      ∃ w : G.Walk (root d) v, w.length = m := by
    intro m
    induction m with
    | zero =>
      intro v hv
      have hvr : v = root d := (level_eq_zero_iff v).mp hv
      subst hvr
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ m ih =>
      intro v hv
      have hne : v ≠ root d := fun h => by
        have := (level_eq_zero_iff v).mpr h
        omega
      rcases hfl.2 v hne with ⟨u, hadj, hlu⟩
      have hum : level (d := d) u = m := by omega
      rcases ih u hum with ⟨w, hw⟩
      exact ⟨w.concat ((G.adj_comm _ _).mp hadj), by simp [hw]⟩
  have hconn : G.Connected := by
    refine ⟨fun u v => ?_⟩
    rcases hwalk_ex (level (d := d) u) u rfl with ⟨wu, _⟩
    rcases hwalk_ex (level (d := d) v) v rfl with ⟨wv, _⟩
    exact (SimpleGraph.Reachable.symm ⟨wu⟩).trans ⟨wv⟩
  have hwalk_lb : ∀ {u v : Vertex d} (w : G.Walk u v),
      level (d := d) v ≤ level (d := d) u + w.length := by
    intro u v w
    induction w with
    | nil => simp
    | @cons a b c hadj q ih =>
      have hstep : level (d := d) b ≤ level (d := d) a + 1 := hfl.1 b a ((G.adj_comm _ _).mp hadj)
      simp only [SimpleGraph.Walk.length_cons]
      omega
  refine ⟨hconn, fun v => ?_⟩
  rcases hwalk_ex (level (d := d) v) v rfl with ⟨w, hw⟩
  have hle : G.dist (root d) v ≤ level (d := d) v := by
    rw [← hw]
    exact SimpleGraph.dist_le w
  rcases hconn.exists_walk_length_eq_dist (root d) v with ⟨w₀, hw₀⟩
  have hge : level (d := d) v ≤ G.dist (root d) v := by
    have h1 := hwalk_lb w₀
    have hr0 : level (d := d) (root d) = 0 := rfl
    omega
  omega

lemma fixedLayers_of_connected_dist {G : Graph d} (hconn : G.Connected)
    (hdist : ∀ v : Vertex d, G.dist (root d) v = level (d := d) v) :
    fixedLayers d G := by
  refine ⟨fun u v hadj => ?_, fun v hv => ?_⟩
  · rcases hconn.exists_walk_length_eq_dist (root d) v with ⟨w, hw⟩
    have h1 : G.dist (root d) u ≤ (w.concat ((G.adj_comm _ _).mp hadj)).length := SimpleGraph.dist_le _
    simp only [SimpleGraph.Walk.length_concat, hw, hdist] at h1
    exact h1
  · rcases hconn.exists_walk_length_eq_dist (root d) v with ⟨w, hw⟩
    cases hrev : w.reverse with
    | nil =>
      exact (hv rfl).elim
    | @cons _ u _ hadj q =>
      refine ⟨u, hadj, ?_⟩
      have hlen_rev : w.reverse.length = w.length := SimpleGraph.Walk.length_reverse w
      rw [hrev, SimpleGraph.Walk.length_cons] at hlen_rev
      have hqu : G.dist (root d) u ≤ q.length := by
        have hq := SimpleGraph.dist_le q.reverse
        rwa [SimpleGraph.Walk.length_reverse] at hq
      have htri : G.dist (root d) v ≤ G.dist (root d) u + 1 := by
        rcases hconn.exists_walk_length_eq_dist (root d) u with ⟨wu, hwu⟩
        have h1 := SimpleGraph.dist_le (wu.concat ((G.adj_comm _ _).mp hadj))
        simpa [hwu] using h1
      rw [← hdist u, ← hdist v]
      omega

lemma layer_ncard (i : Fin k) :
    {v : Vertex d | level (d := d) v = i.val + 1}.ncard = d i := by
  have hset : {v : Vertex d | level (d := d) v = i.val + 1} =
      Set.range (fun j : Fin (d i) => (Sum.inr ⟨i, j⟩ : Vertex d)) := by
    ext v
    cases v with
    | inl u => simp [level]
    | inr p =>
      rcases p with ⟨i', j'⟩
      simp only [Set.mem_ofPred_eq, level, Set.mem_range, Sum.inr.injEq]
      constructor
      · intro h
        have hi : i' = i := Fin.ext (by omega)
        subst hi
        exact ⟨j', rfl⟩
      · rintro ⟨j, hj⟩
        have hi : i = i' := by cases hj; rfl
        rw [hi]
  rw [hset]
  have hinj : Function.Injective (fun j : Fin (d i) => (Sum.inr ⟨i, j⟩ : Vertex d)) := by
    intro j₁ j₂ h
    have h1 := Sum.inr.inj h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma profile_root_of_fixedLayers {G : Graph d} (hfl : fixedLayers d G) :
    profile d G (root d) := by
  have hdist := (fixedLayers_connected_and_dist hfl).2
  intro i
  have hset : {v : Vertex d | G.dist (root d) v = i.val + 1} =
      {v : Vertex d | level (d := d) v = i.val + 1} := by
    ext v; simp [hdist v]
  rw [hset]
  exact layer_ncard i

/-! ### 4. Counting layer-preserving permutations and double-counting each orbit -/

lemma card_vertex : Fintype.card (Vertex d) = 1 + ∑ i : Fin k, d i := by
  simp [Vertex]

lemma dist_le_k_of_profile {G : Graph d} (hconn : G.Connected) {r : Vertex d}
    (hprof : profile d G r) (w : Vertex d) :
    G.dist r w ≤ k := by
  classical
  let S : Finset (Vertex d) := Finset.univ.filter fun v => G.dist r v ≤ k
  have hS_part : S = insert r (Finset.univ.biUnion fun i : Fin k =>
      Finset.univ.filter fun v => G.dist r v = i.val + 1) := by
    ext v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion]
    constructor
    · intro hle
      by_cases h0 : G.dist r v = 0
      · left
        have hreach : G.Reachable r v := hconn r v
        exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp h0).resolve_right
          (not_not.mpr hreach) |>.symm
      · right
        have hpos : 0 < G.dist r v := Nat.pos_of_ne_zero h0
        refine ⟨⟨G.dist r v - 1, by omega⟩, ?_⟩
        dsimp only
        omega
    · rintro (rfl | ⟨i, hi⟩)
      · simp
      · omega
  have hr_not_mem : r ∉ Finset.univ.biUnion (fun i : Fin k =>
      Finset.univ.filter fun v => G.dist r v = i.val + 1) := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, not_exists]
    intro i hi
    simp at hi
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
      (fun i : Fin k => Finset.univ.filter fun v => G.dist r v = i.val + 1) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (Fin.ext (by omega))
  have hcard_S : S.card = Fintype.card (Vertex d) := by
    rw [hS_part, Finset.card_insert_of_notMem hr_not_mem, Finset.card_biUnion hdisj, card_vertex,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hprof i
    have h2 : {v : Vertex d | G.dist r v = i.val + 1} =
        ↑(Finset.univ.filter fun v => G.dist r v = i.val + 1) := by
      ext v; simp
    rw [h2, Set.ncard_coe_finset] at h1
    exact h1
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S hcard_S
  have hw : w ∈ S := by rw [hS_univ]; exact Finset.mem_univ w
  exact (Finset.mem_filter.mp hw).2

lemma exists_layer_equiv_of_profile {G : Graph d} (hconn : G.Connected) {r : Vertex d}
    (hprof : profile d G r) :
    ∃ e : Equiv.Perm (Vertex d),
      e r = root d ∧ ∀ w : Vertex d, level (d := d) (e w) = G.dist r w := by
  classical
  have hcard_i : ∀ i : Fin k, Fintype.card {w : Vertex d // G.dist r w = i.val + 1} = d i := by
    intro i
    have h1 := hprof i
    rw [Set.ncard_eq_toFinset_card'] at h1
    rw [← h1]
    rw [Fintype.card_subtype]
    congr 1
    ext w
    simp
  let α := fun i : Fin k => Fintype.equivFinOfCardEq (hcard_i i)
  have hdist_pos : ∀ w : Vertex d, w ≠ r → 0 < G.dist r w := by
    intro w hw
    by_contra h0
    have hzero : G.dist r w = 0 := by omega
    have hrw := ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp hzero).resolve_right
      (not_not.mpr (hconn r w))
    exact hw hrw.symm
  let toF : Vertex d → Vertex d := fun w =>
    if hw : w = r then root d
    else Sum.inr ⟨⟨G.dist r w - 1, by
      have := dist_le_k_of_profile hconn hprof w
      have := hdist_pos w hw
      omega⟩, α ⟨G.dist r w - 1, by
      have := dist_le_k_of_profile hconn hprof w
      have := hdist_pos w hw
      omega⟩ ⟨w, by
      have := hdist_pos w hw
      dsimp only
      omega⟩⟩
  let invF : Vertex d → Vertex d := fun v =>
    match v with
    | Sum.inl _ => r
    | Sum.inr ⟨i, j⟩ => ((α i).symm j).val
  have hleft : Function.LeftInverse invF toF := by
    intro w
    dsimp only [toF]
    by_cases hw : w = r
    · rw [dif_pos hw]; exact hw.symm
    · rw [dif_neg hw]
      dsimp only [invF]
      simp
  have hright : Function.RightInverse invF toF := by
    intro v
    cases v with
    | inl u =>
      cases u
      dsimp only [invF, toF]
      rw [dif_pos rfl]
      rfl
    | inr p =>
      rcases p with ⟨i, j⟩
      dsimp only [invF, toF]
      set w := ((α i).symm j).val
      have hw_dist : G.dist r w = i.val + 1 := ((α i).symm j).property
      have hne : w ≠ r := by
        intro hwr
        rw [hwr, SimpleGraph.dist_self] at hw_dist
        omega
      rw [dif_neg hne]
      apply congrArg Sum.inr
      have hgen : ∀ (i' : Fin k) (hp2 : G.dist r w = i'.val + 1), i' = i →
          (⟨i', α i' ⟨w, hp2⟩⟩ : Σ a : Fin k, Fin (d a)) = ⟨i, j⟩ := by
        rintro i' hp2 rfl
        congr 1
        have hsub : (⟨w, hp2⟩ : {x : Vertex d // G.dist r x = i'.val + 1}) = (α i').symm j :=
          Subtype.ext rfl
        rw [hsub, Equiv.apply_symm_apply]
      exact hgen ⟨G.dist r w - 1, _⟩ _ (Fin.ext (by dsimp only; omega))
  refine ⟨⟨toF, invF, hleft, hright⟩, ?_, ?_⟩
  · show toF r = root d
    dsimp only [toF]
    rw [dif_pos rfl]
  · intro w
    show level (d := d) (toF w) = G.dist r w
    dsimp only [toF]
    by_cases hw : w = r
    · rw [dif_pos hw, hw]; simp [level, root]
    · rw [dif_neg hw]
      dsimp only [level]
      have := hdist_pos w hw
      omega

lemma card_level_preserving_perms :
    (Finset.univ.filter fun q : Equiv.Perm (Vertex d) =>
      ∀ v : Vertex d, level (d := d) (q v) = level (d := d) v).card =
    ∏ i : Fin k, (d i).factorial := by
  classical
  let LPerm := {q : Equiv.Perm (Vertex d) // ∀ v : Vertex d, level (d := d) (q v) = level (d := d) v}
  have hcard1 : (Finset.univ.filter fun q : Equiv.Perm (Vertex d) =>
      ∀ v : Vertex d, level (d := d) (q v) = level (d := d) v).card = Fintype.card LPerm := by
    rw [Fintype.card_subtype]
  rw [hcard1]
  let fromPi : (∀ i : Fin k, Equiv.Perm (Fin (d i))) → LPerm := fun π =>
    ⟨Equiv.sumCongr (Equiv.refl Unit) (Equiv.sigmaCongrRight π), fun v => by
      cases v with
      | inl u => rfl
      | inr p => rfl⟩
  have hfrom_inj : Function.Injective fromPi := by
    intro π₁ π₂ h
    have hval := congrArg Subtype.val h
    funext i
    refine Equiv.ext fun j => ?_
    have hv := Equiv.congr_fun hval (Sum.inr ⟨i, j⟩)
    simp only [fromPi, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sigmaCongrRight_apply,
      Sum.inr.injEq] at hv
    exact eq_of_heq (Sigma.mk.inj_iff.mp hv).2
  have hfrom_surj : Function.Surjective fromPi := by
    rintro ⟨q, hq⟩
    have hq_inv : ∀ v : Vertex d, level (d := d) (q.symm v) = level (d := d) v := fun v => by
      have := hq (q.symm v)
      simpa using this.symm
    have hq_inr : ∀ (i : Fin k) (j : Fin (d i)),
        ∃ j' : Fin (d i), q (Sum.inr ⟨i, j⟩) = Sum.inr ⟨i, j'⟩ := by
      intro i j
      have hl := hq (Sum.inr ⟨i, j⟩)
      cases hval : q (Sum.inr ⟨i, j⟩) with
      | inl u => rw [hval] at hl; simp [level] at hl
      | inr p =>
        rcases p with ⟨i', j'⟩
        rw [hval] at hl
        simp only [level] at hl
        have hi : i' = i := Fin.ext (by omega)
        subst hi
        exact ⟨j', rfl⟩
    have hqi_inr : ∀ (i : Fin k) (j : Fin (d i)),
        ∃ j' : Fin (d i), q.symm (Sum.inr ⟨i, j⟩) = Sum.inr ⟨i, j'⟩ := by
      intro i j
      have hl := hq_inv (Sum.inr ⟨i, j⟩)
      cases hval : q.symm (Sum.inr ⟨i, j⟩) with
      | inl u => rw [hval] at hl; simp [level] at hl
      | inr p =>
        rcases p with ⟨i', j'⟩
        rw [hval] at hl
        simp only [level] at hl
        have hi : i' = i := Fin.ext (by omega)
        subst hi
        exact ⟨j', rfl⟩
    choose f hf using hq_inr
    choose g hg using hqi_inr
    let π : ∀ i : Fin k, Equiv.Perm (Fin (d i)) := fun i =>
      { toFun := f i
        invFun := g i
        left_inv := fun j => by
          have h1 : q.symm (q (Sum.inr ⟨i, j⟩)) = Sum.inr ⟨i, j⟩ := q.symm_apply_apply _
          rw [hf i j, hg i (f i j)] at h1
          exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2
        right_inv := fun j => by
          have h1 : q (q.symm (Sum.inr ⟨i, j⟩)) = Sum.inr ⟨i, j⟩ := q.apply_symm_apply _
          rw [hg i j, hf i (g i j)] at h1
          exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2 }
    refine ⟨π, Subtype.ext ?_⟩
    ext v
    cases v with
    | inl u =>
      cases u
      have hl := hq (Sum.inl ())
      have h0 : q (Sum.inl ()) = Sum.inl () := (level_eq_zero_iff _).mp hl
      simp [fromPi, h0]
    | inr p =>
      rcases p with ⟨i, j⟩
      simp [fromPi, π, hf i j]
  have heq : Fintype.card (∀ i : Fin k, Equiv.Perm (Fin (d i))) = Fintype.card LPerm :=
    Fintype.card_of_bijective ⟨hfrom_inj, hfrom_surj⟩
  rw [← heq, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_perm, Fintype.card_fin]

lemma orbit_double_count (rooted trees : Bool) (cap : Option ℕ) {G₀ : Graph d}
    (hcond₀ : graphConditions trees cap G₀)
    (_hroot₀ : ∃ r : Vertex d, (rooted = true → r = root d) ∧ profile d G₀ r) :
    let F_O := Finset.univ.filter fun G : Graph d => G ∈ isoClass d rooted G₀ ∧ fixedLayers d G
    let R₀ := Finset.univ.filter fun r : Vertex d =>
      (rooted = true → r = root d) ∧ profile d G₀ r
    F_O.card * automorphisms d rooted G₀ = R₀.card * ∏ i : Fin k, (d i).factorial := by
  classical
  intro F_O R₀
  let P : Finset (Equiv.Perm (Vertex d)) := Finset.univ.filter fun p =>
    (rooted = true → p (root d) = root d) ∧ fixedLayers d (permGraph p G₀)
  -- Way 1: fiber over `G = permGraph p G₀ ∈ F_O`
  have hway1 : P.card = F_O.card * automorphisms d rooted G₀ := by
    have hmaps : ∀ p ∈ P, permGraph p G₀ ∈ F_O := by
      intro p hp
      simp only [P, F_O, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(isoClass_iff_exists_perm rooted G₀ _).mpr ⟨p, hp.1, rfl⟩, hp.2⟩
    have hfib : ∀ G ∈ F_O,
        (P.filter fun p => permGraph p G₀ = G).card = automorphisms d rooted G₀ := by
      intro G hG
      simp only [F_O, Finset.mem_filter, Finset.mem_univ, true_and] at hG
      rcases (isoClass_iff_exists_perm rooted G₀ G).mp hG.1 with ⟨p₀, hp₀, rfl⟩
      rw [automorphisms_eq_card_stab]
      have hp₀_symm : rooted = true → p₀.symm (root d) = root d := fun hr => by
        have := congrArg p₀.symm (hp₀ hr)
        simpa using this.symm
      refine Finset.card_bij (fun p _ => p₀.symm * p) ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨fun hr => ?_, ?_⟩
        · simp [hp.1.1 hr, hp₀_symm hr]
        · rw [permGraph_mul, hp.2, permGraph_symm_self]
      · intro p₁ _ p₂ _ heq
        ext x
        have h1 := Equiv.congr_fun heq x
        have h2 := congrArg p₀ h1
        simpa using h2
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨p₀ * s, ?_, by ext x; simp⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨fun hr => ?_, ?_⟩, ?_⟩
        · simp [hs.1 hr, hp₀ hr]
        · rw [permGraph_mul, hs.2]; exact hG.2
        · rw [permGraph_mul, hs.2]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  -- Way 2: fiber over `r = p.symm (root d) ∈ R₀`
  have hway2 : P.card = R₀.card * ∏ i : Fin k, (d i).factorial := by
    have hmaps : ∀ p ∈ P, p.symm (root d) ∈ R₀ := by
      intro p hp
      simp only [P, R₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨fun hr => ?_, ?_⟩
      · rw [Equiv.symm_apply_eq]; exact (hp.1 hr).symm
      · have hprof_root : profile d (permGraph p G₀) (root d) :=
          profile_root_of_fixedLayers hp.2
        have hprof_p : profile d (permGraph p G₀) ((permIso p G₀) (p.symm (root d))) := by
          simpa [permIso] using hprof_root
        exact (iso_profile_iff (permIso p G₀) (p.symm (root d))).mpr hprof_p
    have hfib : ∀ r ∈ R₀,
        (P.filter fun p => p.symm (root d) = r).card = ∏ i : Fin k, (d i).factorial := by
      intro r hr
      simp only [R₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases exists_layer_equiv_of_profile hcond₀.1 hr.2 with ⟨e, he_root, he_level⟩
      rw [← card_level_preserving_perms (d := d)]
      refine Finset.card_bij (fun p _ => p * e.symm) ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro v
        have hdist_p := (fixedLayers_connected_and_dist hp.1.2).2
        have h1 : level (d := d) (p (e.symm v)) = (permGraph p G₀).dist (root d) (p (e.symm v)) :=
          (hdist_p (p (e.symm v))).symm
        have hpr : p r = root d := by
          rw [← hp.2, Equiv.apply_symm_apply]
        rw [← hpr] at h1
        have h2 : (permGraph p G₀).dist (p r) (p (e.symm v)) = G₀.dist r (e.symm v) :=
          iso_dist_eq (permIso p G₀) r (e.symm v)
        have h3 : level (d := d) (e (e.symm v)) = G₀.dist r (e.symm v) := he_level (e.symm v)
        simpa [h2, ← h3] using h1
      · intro p₁ _ p₂ _ heq
        ext x
        have h1 := Equiv.congr_fun heq (e x)
        simpa using h1
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq_root : q (root d) = root d := (level_eq_zero_iff _).mp (hq (root d))
        refine ⟨q * e, ?_, by ext x; simp⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        have hqe_r : (q * e) r = root d := by simp [he_root, hq_root]
        refine ⟨⟨fun hr' => ?_, ?_⟩, ?_⟩
        · rw [hr.1 hr'] at hqe_r; exact hqe_r
        · refine fixedLayers_of_connected_dist
            ((iso_connected_iff (permIso (q * e) G₀)).mp hcond₀.1) fun v => ?_
          have h1 : (permGraph (q * e) G₀).dist (root d) v =
              (permGraph (q * e) G₀).dist ((permIso (q * e) G₀) r)
                ((permIso (q * e) G₀) ((q * e).symm v)) := by
            simp [permIso, hqe_r]
          rw [h1, iso_dist_eq (permIso (q * e) G₀) r ((q * e).symm v), ← he_level ((q * e).symm v)]
          have h2 : level (d := d) (q (e ((q * e).symm v))) = level (d := d) (e ((q * e).symm v)) :=
            hq _
          rw [← h2]
          congr 1
          change (q * e) ((q * e).symm v) = v
          exact Equiv.apply_symm_apply _ _
        · rw [Equiv.symm_apply_eq]
          exact hqe_r.symm
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [← hway1, hway2]

/-! ### 5. Unified theorem `classCount = labeledSum` -/

lemma classCount_eq_labeledSum (rooted trees : Bool) (cap : Option ℕ) :
    (classCount d rooted trees cap : ℚ) = labeledSum d rooted trees cap := by
  classical
  let Elig : Finset (Graph d) := Finset.univ.filter fun G =>
    graphConditions trees cap G ∧ ∃ r : Vertex d, (rooted = true → r = root d) ∧ profile d G r
  let Fixed : Finset (Graph d) := Finset.univ.filter fun G =>
    graphConditions trees cap G ∧ fixedLayers d G
  let Orbits : Finset (Set (Graph d)) := Elig.image (isoClass d rooted)
  have hclass_card : classCount d rooted trees cap = Orbits.card := by
    unfold classCount
    have hset : isoClass d rooted '' {G : Graph d | graphConditions trees cap G ∧
        ∃ r : Vertex d, (rooted = true → r = root d) ∧ profile d G r} = ↑Orbits := by
      ext O
      simp [Orbits, Elig]
    rw [hset, Set.ncard_coe_finset]
  have hmaps : ∀ G ∈ Fixed, isoClass d rooted G ∈ Orbits := by
    intro G hG
    simp only [Fixed, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    refine Finset.mem_image.mpr ⟨G, ?_, rfl⟩
    simp only [Elig, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hG.1, root d, fun _ => rfl, profile_root_of_fixedLayers hG.2⟩
  have hprod_pos : (∏ i : Fin k, ((d i).factorial : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact_mod_cast Nat.factorial_ne_zero (d i)
  have hsum_fixed :
      (∑ G : Graph d, if graphConditions trees cap G ∧ fixedLayers d G then
          (automorphisms d rooted G : ℚ) /
            (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ))
        else 0) =
      ∑ G ∈ Fixed,
        (automorphisms d rooted G : ℚ) /
          (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ)) := by
    rw [← Finset.sum_filter]
  have horbit_sum : ∀ O ∈ Orbits,
      (∑ G ∈ Fixed.filter (fun G => isoClass d rooted G = O),
        (automorphisms d rooted G : ℚ) /
          (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ))) =
      ∏ i : Fin k, ((d i).factorial : ℚ) := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨G₀, hG₀, rfl⟩
    simp only [Elig, Finset.mem_filter, Finset.mem_univ, true_and] at hG₀
    let F_O := Finset.univ.filter fun G : Graph d => G ∈ isoClass d rooted G₀ ∧ fixedLayers d G
    let R₀ := Finset.univ.filter fun r : Vertex d =>
      (rooted = true → r = root d) ∧ profile d G₀ r
    have hfib_eq : Fixed.filter (fun G => isoClass d rooted G = isoClass d rooted G₀) = F_O := by
      ext G
      simp only [Fixed, F_O, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hfl⟩, heq⟩
        have hmem : G ∈ isoClass d rooted G₀ := by
          rw [← heq]; exact self_mem_isoClass rooted G
        exact ⟨hmem, hfl⟩
      · rintro ⟨hmem, hfl⟩
        rcases (isoClass_iff_exists_perm rooted G₀ G).mp hmem with ⟨p, _, rfl⟩
        exact ⟨⟨(iso_graphConditions_iff (permIso p G₀) trees cap).mp hG₀.1, hfl⟩,
          isoClass_eq_of_mem hmem⟩
    have hR₀_pos : 0 < R₀.card := by
      rcases hG₀.2 with ⟨r₀, hr₀⟩
      exact Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
    have hR₀_eq_denom : ∀ G ∈ F_O,
        (if rooted = true then (1 : ℚ) else ({v : Vertex d | profile d G v}.ncard : ℚ)) =
        (R₀.card : ℚ) := by
      intro G hG
      simp only [F_O, Finset.mem_filter, Finset.mem_univ, true_and] at hG
      cases rooted with
      | true =>
        simp only [ite_true]
        have hR₀_sing : R₀ = {root d} := by
          ext r
          simp only [R₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact h.1 trivial
          · rintro rfl
            rcases hG₀.2 with ⟨r₀, hr₀_eq, hr₀_prof⟩
            rw [hr₀_eq rfl] at hr₀_prof
            exact ⟨fun _ => rfl, hr₀_prof⟩
        rw [hR₀_sing]; simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rcases (isoClass_iff_exists_perm false G₀ G).mp hG.1 with ⟨p, _, rfl⟩
        rw [iso_profile_roots_ncard (permIso p G₀)]
        have hset : {v : Vertex d | profile d G₀ v} = ↑R₀ := by
          ext v; simp [R₀]
        rw [hset, Set.ncard_coe_finset]
    rw [hfib_eq]
    have hterm_const : ∀ G ∈ F_O,
        (automorphisms d rooted G : ℚ) /
          (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ)) =
        (automorphisms d rooted G₀ : ℚ) / (R₀.card : ℚ) := by
      intro G hG
      rw [hR₀_eq_denom G hG]
      have hmem : G ∈ isoClass d rooted G₀ := (Finset.mem_filter.mp hG).2.1
      rw [automorphisms_eq_of_mem_isoClass hmem]
    rw [Finset.sum_congr rfl hterm_const, Finset.sum_const, nsmul_eq_mul]
    have hdc := orbit_double_count rooted trees cap hG₀.1 hG₀.2
    have hdc_q : (F_O.card : ℚ) * (automorphisms d rooted G₀ : ℚ) =
        (R₀.card : ℚ) * ∏ i : Fin k, ((d i).factorial : ℚ) := by
      exact_mod_cast hdc
    have hR₀_ne : (R₀.card : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hR₀_pos)
    rw [← mul_div_assoc, hdc_q, mul_div_cancel_left₀ _ hR₀_ne]
  unfold labeledSum
  rw [hsum_fixed, ← Finset.sum_fiberwise_of_maps_to hmaps,
      Finset.sum_congr rfl horbit_sum, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_right₀ _ hprod_pos, hclass_card]

end Core

end MO136648Proof

theorem OMA.solution : type_of% @OMA.S_mo_136648.main := by
  intro k d c
  exact ⟨MO136648Proof.classCount_eq_labeledSum true true none,
    MO136648Proof.classCount_eq_labeledSum true true (some c),
    MO136648Proof.classCount_eq_labeledSum false false none⟩
