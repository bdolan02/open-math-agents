import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1
-- Step opg-strong-edge-colouring-conjecture.R1.H1
-- Credit: @bdolan02 (prior work: Horák–He Qing–Trotter 1993, Andersen 1992, @mht77, @kaitsbox37-pixel, @lzvxck)
namespace BlockC4
open Finset
namespace C4L
open Finset
private lemma exists_mem_of_card_pos {α:Type*} {s:Finset α} (h:1<=s.card) :
    ∃ x,x∈s :=
  card_pos.mp (by omega)
private lemma exSL {α:Type*} [DecidableEq α] {s t:Finset α}
    (h:t.card<s.card):∃ x∈s,x∉t:=by
  have hpos:0<(s \ t).card:=by
    have:=card_sdiff_add_card_inter s t
    have:=card_le_card (inter_subset_right (s₁:=s) (s₂:=t))
    omega
  obtain ⟨x,hx⟩:=card_pos.mp hpos;exact ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
private lemma exists_mem_erase_of_ge_two {α:Type*} [DecidableEq α] {s:Finset α}
    (a:α) (h:2<=s.card):∃ x∈s,x≠a:=by
  have hpos:1<=(s.erase a).card:=by
    have:=Finset.card_erase_le (s:=s) (a:=a)
    by_cases ha:a∈s
    . rw [card_erase_of_mem ha];omega
    . rw [erase_eq_of_notMem ha];omega
  obtain ⟨x,hx⟩:=exists_mem_of_card_pos hpos;exact ⟨x,(mem_erase.mp hx).2,(mem_erase.mp hx).1⟩
private lemma cEg {α:Type*} [DecidableEq α] (s:Finset α) (a:α) :
    s.card - 1<=(s.erase a).card:=by
  by_cases ha:a∈s
  . rw [card_erase_of_mem ha]
  . rw [erase_eq_of_notMem ha];omega
private lemma exists_sdr_two {α:Type*} [DecidableEq α] {A B:Finset α}
    (hA:1<=A.card) (hB:1<=B.card) (hAB:2<=(A∪B).card) :
    ∃ a b:α,a∈A/\b∈B/\a≠b:=by
  obtain ⟨a,ha⟩:=exists_mem_of_card_pos hA;by_cases h:∃ b∈B,b≠a
  . obtain ⟨b,hb,hba⟩:=h
    exact ⟨a,b,ha,hb,hba.symm⟩
  . push Not at h
    have hBsub:B⊆{a}:=fun x hx=>mem_singleton.mpr (h x hx)
    have hABsub:A∪B⊆A:=union_subset Subset.rfl (hBsub.trans (singleton_subset_iff.mpr ha));have hA2:2<=A.card:=le_trans hAB (card_le_card hABsub);obtain ⟨b,hb⟩:=exists_mem_of_card_pos hB;have hba:b=a:=h b hb;subst hba;obtain ⟨a',ha',ha'ne⟩:=exists_mem_erase_of_ge_two b hA2
    exact ⟨a',b,ha',hb,ha'ne⟩
private lemma exists_sdr_three {α:Type*} [DecidableEq α] {A B C:Finset α}
    (hA:1<=A.card) (hB:1<=B.card) (hC:1<=C.card)
    (hAB:2<=(A∪B).card) (hAC:2<=(A∪C).card) (hBC:2<=(B∪C).card)
    (hABC:3<=(A∪B∪C).card) :
    ∃ a b c:α,a∈A/\b∈B/\c∈C/\a≠b/\a≠c/\b≠c:=by
  have reduce_single:∀ {X Y Z:Finset α},X.card=1 ->
      1<=Y.card->1<=Z.card ->
      2<=(X∪Y).card->2<=(X∪Z).card->2<=(Y∪Z).card->3<=(X∪Y∪Z).card ->
      ∃ x y z,x∈X/\y∈Y/\z∈Z/\x≠y/\x≠z/\y≠z:=by
    intro X Y Z hX1 _ _ hXY hXZ _ hXYZ;obtain ⟨x,hx⟩:=card_eq_one.mp hX1;subst hx;have hY':1<=(Y.erase x).card:=by
      have:({x}∪Y).card<=(Y.erase x).card+1:=by
        have hsub:{x}∪Y⊆insert x (Y.erase x):=by
          intro t ht;rcases Finset.mem_union.mp ht with ht1|ht2
          . rw [mem_singleton.mp ht1];exact mem_insert_self _ _
          . by_cases htx:t=x
            . rw [htx];exact mem_insert_self _ _
            . exact mem_insert_of_mem (mem_erase.mpr ⟨htx,ht2⟩)
        exact (card_le_card hsub).trans (card_insert_le _ _)
      omega
    have hZ':1<=(Z.erase x).card:=by
      have:({x}∪Z).card<=(Z.erase x).card+1:=by
        have hsub:{x}∪Z⊆insert x (Z.erase x):=by
          intro t ht;rcases Finset.mem_union.mp ht with ht1|ht2
          . rw [mem_singleton.mp ht1];exact mem_insert_self _ _
          . by_cases htx:t=x
            . rw [htx];exact mem_insert_self _ _
            . exact mem_insert_of_mem (mem_erase.mpr ⟨htx,ht2⟩)
        exact (card_le_card hsub).trans (card_insert_le _ _)
      omega
    have hYZ':2<=(Y.erase x∪Z.erase x).card:=by
      have:({x}∪Y∪Z).card<=(Y.erase x∪Z.erase x).card+1:=by
        have hsub:{x}∪Y∪Z⊆insert x (Y.erase x∪Z.erase x):=by
          intro t ht;by_cases htx:t=x
          . rw [htx];exact mem_insert_self _ _
          . refine mem_insert_of_mem ?_
            rcases Finset.mem_union.mp ht with ht1|htZ
            . rcases Finset.mem_union.mp ht1 with htX|htY
              . exact absurd (mem_singleton.mp htX) htx
              . exact mem_union_left _ (mem_erase.mpr ⟨htx,htY⟩)
            . exact mem_union_right _ (mem_erase.mpr ⟨htx,htZ⟩)
        exact (card_le_card hsub).trans (card_insert_le _ _)
      omega
    obtain ⟨y,z,hy,hz,hyz⟩:=exists_sdr_two hY' hZ' hYZ';exact ⟨x,y,z,mem_singleton_self x,(mem_erase.mp hy).2,
      (mem_erase.mp hz).2,(mem_erase.mp hy).1.symm,
      (mem_erase.mp hz).1.symm,hyz⟩
  by_cases hA1:A.card=1
  . exact reduce_single hA1 hB hC hAB hAC hBC hABC
  by_cases hB1:B.card=1
  . obtain ⟨b,a,c,hb,ha,hc,hba,hbc,hac⟩:=reduce_single hB1 hA hC
      (by rwa [union_comm]) hBC hAC
      (by convert hABC using 2;ext t;simp only [Finset.mem_union];tauto)
    exact ⟨a,b,c,ha,hb,hc,hba.symm,hac,hbc⟩
  by_cases hC1:C.card=1
  . obtain ⟨c,a,b,hc,ha,hb,hca,hcb,hab⟩:=reduce_single hC1 hA hB
      (by rwa [union_comm]) (by rwa [union_comm]) hAB
      (by convert hABC using 2;ext t;simp only [Finset.mem_union];tauto)
    exact ⟨a,b,c,ha,hb,hc,hab,hca.symm,hcb.symm⟩
  by_cases hAB2:(A∪B).card=2
  . obtain ⟨a,b,ha,hb,hab⟩:=exists_sdr_two hA hB hAB
    have heq:A∪B={a,b}:=by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      . intro t ht
        rcases mem_insert.mp ht with rfl|ht2
        . exact mem_union_left _ ha
        . rw [mem_singleton.mp ht2];exact mem_union_right _ hb
      . rw [hAB2,card_pair hab]
    have hlt:({a,b}:Finset α).card<(A∪B∪C).card:=by
      rw [card_pair hab];omega
    obtain ⟨c,hcU,hcnot⟩:=exSL hlt;have hcC:c∈C:=by
      rcases Finset.mem_union.mp hcU with h1|h2
      . rw [heq] at h1;exact absurd h1 hcnot
      . exact h2
    have hca:c≠a:=fun h=>hcnot (by rw [h];simp)
    have hcb:c≠b:=fun h=>hcnot (by rw [h];simp)
    exact ⟨a,b,c,ha,hb,hcC,hab,hca.symm,hcb.symm⟩
  by_cases hBC2:(B∪C).card=2
  . obtain ⟨b,c,hb,hc,hbc⟩:=exists_sdr_two hB hC hBC
    have heq:B∪C={b,c}:=by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      . intro t ht
        rcases mem_insert.mp ht with rfl|ht2
        . exact mem_union_left _ hb
        . rw [mem_singleton.mp ht2];exact mem_union_right _ hc
      . rw [hBC2,card_pair hbc]
    have hlt:({b,c}:Finset α).card<(A∪B∪C).card:=by
      rw [card_pair hbc];omega
    obtain ⟨a,haU,hanot⟩:=exSL hlt;have haA:a∈A:=by
      rcases Finset.mem_union.mp haU with h1|h2
      . rcases Finset.mem_union.mp h1 with hA'|hB'
        . exact hA'
        . exact absurd (heq▸mem_union_left C hB') hanot
      . exact absurd (heq▸mem_union_right B h2) hanot
    have hab:a≠b:=fun h=>hanot (by rw [h];simp)
    have hac:a≠c:=fun h=>hanot (by rw [h];simp)
    exact ⟨a,b,c,haA,hb,hc,hab,hac,hbc⟩
  obtain ⟨a,ha⟩:=exists_mem_of_card_pos hA;have hB':1<=(B.erase a).card:=by have:=cEg B a;omega
  have hC':1<=(C.erase a).card:=by have:=cEg C a;omega
  have hBC':2<=(B.erase a∪C.erase a).card:=by
    have hsub:(B∪C).erase a⊆B.erase a∪C.erase a:=by
      intro t ht;rcases mem_erase.mp ht with ⟨hta,htBC⟩;rcases Finset.mem_union.mp htBC with htB|htC
      . exact mem_union_left _ (mem_erase.mpr ⟨hta,htB⟩)
      . exact mem_union_right _ (mem_erase.mpr ⟨hta,htC⟩)
    have h1:=cEg (B∪C) a;have h2:=card_le_card hsub;omega
  obtain ⟨b,c,hb,hc,hbc⟩:=exists_sdr_two hB' hC' hBC';exact ⟨a,b,c,ha,(mem_erase.mp hb).2,(mem_erase.mp hc).2,
    (mem_erase.mp hb).1.symm,(mem_erase.mp hc).1.symm,hbc⟩
theorem eSD4 {α:Type*} [DecidableEq α] {R0 R1 R2 R3:Finset α}
    (h0:2<=R0.card) (h1:2<=R1.card) (h2:2<=R2.card) (h3:2<=R3.card)
    (h012:3<=(R0∪R1∪R2).card) (h013:3<=(R0∪R1∪R3).card)
    (h023:3<=(R0∪R2∪R3).card) (h123:3<=(R1∪R2∪R3).card)
    (h0123:4<=(R0∪R1∪R2∪R3).card) :
    ∃ e0 e1 e2 e3:α,e0∈R0/\e1∈R1/\e2∈R2/\e3∈R3 /\
      e0≠e1/\e0≠e2/\e0≠e3/\e1≠e2/\e1≠e3/\e2≠e3:=by
  have reduce_pair:∀ {X Y Z W:Finset α},
      2<=X.card->2<=Y.card->2<=Z.card->2<=W.card ->
      (X∪Y).card=2 ->
      3<=(X∪Y∪Z).card->3<=(X∪Y∪W).card->4<=(X∪Y∪Z∪W).card ->
      ∃ x y z w,x∈X/\y∈Y/\z∈Z/\w∈W /\
        x≠y/\x≠z/\x≠w/\y≠z/\y≠w/\z≠w:=by
    intro X Y Z W hX hY _ _ hXY2 hXYZ hXYW hXYZW;obtain ⟨x,y,hx,hy,hxy⟩:=exists_sdr_two (A:=X) (B:=Y) (by omega) (by omega) (by omega)
    have heq:X∪Y={x,y}:=by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      . intro t ht
        rcases mem_insert.mp ht with rfl|ht2
        . exact mem_union_left _ hx
        . rw [mem_singleton.mp ht2];exact mem_union_right _ hy
      . rw [hXY2,card_pair hxy]
    let Z':=Z \ {x,y};let W':=W \ {x,y};have hZ':1<=Z'.card:=by
      have hsub:X∪Y∪Z⊆{x,y}∪Z':=by
        intro t ht;rcases Finset.mem_union.mp ht with h1|h2
        . rw [heq] at h1;exact mem_union_left _ h1
        . by_cases hxy':t∈({x,y}:Finset α)
          . exact mem_union_left _ hxy'
          . exact mem_union_right _ (mem_sdiff.mpr ⟨h2,hxy'⟩)
      have:=(card_le_card hsub).trans (card_union_le _ _)
      rw [card_pair hxy] at this;omega
    have hW':1<=W'.card:=by
      have hsub:X∪Y∪W⊆{x,y}∪W':=by
        intro t ht;rcases Finset.mem_union.mp ht with h1|h2
        . rw [heq] at h1;exact mem_union_left _ h1
        . by_cases hxy':t∈({x,y}:Finset α)
          . exact mem_union_left _ hxy'
          . exact mem_union_right _ (mem_sdiff.mpr ⟨h2,hxy'⟩)
      have:=(card_le_card hsub).trans (card_union_le _ _)
      rw [card_pair hxy] at this;omega
    have hZW':2<=(Z'∪W').card:=by
      have hsub:X∪Y∪Z∪W⊆{x,y}∪(Z'∪W'):=by
        intro t ht;by_cases hxy':t∈({x,y}:Finset α)
        . exact mem_union_left _ hxy'
        . refine mem_union_right _ ?_
          rcases Finset.mem_union.mp ht with h1|hW'
          . rcases Finset.mem_union.mp h1 with hXY'|hZ'
            . rw [heq] at hXY';exact absurd hXY' hxy'
            . exact mem_union_left _ (mem_sdiff.mpr ⟨hZ',hxy'⟩)
          . exact mem_union_right _ (mem_sdiff.mpr ⟨hW',hxy'⟩)
      have:=(card_le_card hsub).trans (card_union_le _ _)
      rw [card_pair hxy] at this;omega
    obtain ⟨z,w,hz,hw,hzw⟩:=exists_sdr_two hZ' hW' hZW';have hz1:=mem_sdiff.mp hz;have hw1:=mem_sdiff.mp hw;refine ⟨x,y,z,w,hx,hy,hz1.1,hw1.1,hxy,?_,?_,?_,?_,hzw⟩
    . intro h;exact hz1.2 (by subst h;simp)
    . intro h;exact hw1.2 (by subst h;simp)
    . intro h;exact hz1.2 (by subst h;simp)
    . intro h;exact hw1.2 (by subst h;simp)
  have reduce_triple:∀ {X Y Z W:Finset α},
      2<=X.card->2<=Y.card->2<=Z.card ->
      (X∪Y∪Z).card=3->4<=(X∪Y∪Z∪W).card ->
      ∃ x y z w,x∈X/\y∈Y/\z∈Z/\w∈W /\
        x≠y/\x≠z/\x≠w/\y≠z/\y≠w/\z≠w:=by
    intro X Y Z W hX hY hZ hXYZ3 hXYZW;have hXY:2<=(X∪Y).card:=hX.trans (card_le_card subset_union_left);have hXZ:2<=(X∪Z).card:=hX.trans (card_le_card subset_union_left);have hYZ:2<=(Y∪Z).card:=hY.trans (card_le_card subset_union_left);obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ :=
      exists_sdr_three (by omega) (by omega) (by omega) hXY hXZ hYZ (by omega)
    have hcard3:({x,y,z}:Finset α).card=3:=by
      rw [card_insert_of_notMem (by simp [hxy,hxz]),card_pair hyz]
    have heq:X∪Y∪Z={x,y,z}:=by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      . intro t ht
        simp only [mem_insert,mem_singleton] at ht;rcases ht with rfl|rfl|rfl
        . exact mem_union_left _ (mem_union_left _ hx)
        . exact mem_union_left _ (mem_union_right _ hy)
        . exact mem_union_right _ hz
      . rw [hXYZ3,hcard3]
    obtain ⟨w,hwU,hwnot⟩:=exSL (s:=X∪Y∪Z∪W) (t:={x,y,z}) (by omega)
    have hwW:w∈W:=by
      rcases Finset.mem_union.mp hwU with h1|h2
      . rw [heq] at h1;exact absurd h1 hwnot
      . exact h2
    refine ⟨x,y,z,w,hx,hy,hz,hwW,hxy,hxz,?_,hyz,?_,?_⟩
    . intro h;exact hwnot (by subst h;simp)
    . intro h;exact hwnot (by subst h;simp)
    . intro h;exact hwnot (by subst h;simp)
  by_cases h12:(R1∪R2).card=2
  . obtain ⟨e1,e2,e0,e3,h_1,h_2,h_0,h_3,h12',h10',h13',h20',h23',h03'⟩ :=
      reduce_pair h1 h2 h0 h3 h12
        (by convert h012 using 2;ext t;simp only [Finset.mem_union];tauto)
        h123
        (by convert h0123 using 2;ext t;simp only [Finset.mem_union];tauto)
    exact ⟨e0,e1,e2,e3,h_0,h_1,h_2,h_3,h10'.symm,h20'.symm,h03',h12',h13',h23'⟩
  by_cases h13:(R1∪R3).card=2
  . obtain ⟨e1,e3,e0,e2,h_1,h_3,h_0,h_2,h13',h10',h12',h30',h32',h02'⟩ :=
      reduce_pair h1 h3 h0 h2 h13
        (by convert h013 using 2;ext t;simp only [Finset.mem_union];tauto)
        (by convert h123 using 2;ext t;simp only [Finset.mem_union];tauto)
        (by convert h0123 using 2;ext t;simp only [Finset.mem_union];tauto)
    exact ⟨e0,e1,e2,e3,h_0,h_1,h_2,h_3,h10'.symm,h02',h30'.symm,h12',h13',h32'.symm⟩
  by_cases h23:(R2∪R3).card=2
  . obtain ⟨e2,e3,e0,e1,h_2,h_3,h_0,h_1,h23',h20',h21',h30',h31',h01'⟩ :=
      reduce_pair h2 h3 h0 h1 h23
        (by convert h023 using 2;ext t;simp only [Finset.mem_union];tauto)
        (by convert h123 using 2;ext t;simp only [Finset.mem_union];tauto)
        (by convert h0123 using 2;ext t;simp only [Finset.mem_union];tauto)
    exact ⟨e0,e1,e2,e3,h_0,h_1,h_2,h_3,h01',h20'.symm,h30'.symm,h21'.symm,h31'.symm,h23'⟩
  by_cases h123_3:(R1∪R2∪R3).card=3
  . obtain ⟨e1,e2,e3,e0,h_1,h_2,h_3,h_0,h12',h13',h10',h23',h20',h30'⟩ :=
      reduce_triple (W:=R0) h1 h2 h3 h123_3
        (by convert h0123 using 2;ext t;simp only [Finset.mem_union];tauto)
    exact ⟨e0,e1,e2,e3,h_0,h_1,h_2,h_3,h10'.symm,h20'.symm,h30'.symm,h12',h13',h23'⟩
  obtain ⟨e0,he0⟩:=exists_mem_of_card_pos (by omega:1<=R0.card)
  have h12_ge3:3<=(R1∪R2).card:=by
    have:=h1.trans (card_le_card (subset_union_left (s₁:=R1) (s₂:=R2)));omega
  have h13_ge3:3<=(R1∪R3).card:=by
    have:=h1.trans (card_le_card (subset_union_left (s₁:=R1) (s₂:=R3)));omega
  have h23_ge3:3<=(R2∪R3).card:=by
    have:=h2.trans (card_le_card (subset_union_left (s₁:=R2) (s₂:=R3)));omega
  have erase_union_ge:∀ (X Y:Finset α) (n:ℕ),n+1<=(X∪Y).card ->
      n<=(X.erase e0∪Y.erase e0).card:=by
    intro X Y n hn;have hsub:(X∪Y).erase e0⊆X.erase e0∪Y.erase e0:=by
      intro t ht;rcases mem_erase.mp ht with ⟨ht0,htXY⟩;rcases Finset.mem_union.mp htXY with htX|htY
      . exact mem_union_left _ (mem_erase.mpr ⟨ht0,htX⟩)
      . exact mem_union_right _ (mem_erase.mpr ⟨ht0,htY⟩)
    have:=cEg (X∪Y) e0
    have:=card_le_card hsub
    omega
  have h123':3<=(R1.erase e0∪R2.erase e0∪R3.erase e0).card:=by
    have hsub:(R1∪R2∪R3).erase e0⊆R1.erase e0∪R2.erase e0∪R3.erase e0:=by
      intro t ht;rcases mem_erase.mp ht with ⟨ht0,htU⟩;rcases Finset.mem_union.mp htU with h12'|ht3
      . rcases Finset.mem_union.mp h12' with ht1|ht2
        . exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨ht0,ht1⟩))
        . exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨ht0,ht2⟩))
      . exact mem_union_right _ (mem_erase.mpr ⟨ht0,ht3⟩)
    have:=cEg (R1∪R2∪R3) e0
    have:=card_le_card hsub
    omega
  obtain ⟨e1,e2,e3,he1,he2,he3,h12',h13',h23'⟩:=exists_sdr_three
    (by have:=cEg R1 e0;omega)
    (by have:=cEg R2 e0;omega)
    (by have:=cEg R3 e0;omega)
    (erase_union_ge R1 R2 2 h12_ge3)
    (erase_union_ge R1 R3 2 h13_ge3)
    (erase_union_ge R2 R3 2 h23_ge3)
    h123'
  exact ⟨e0,e1,e2,e3,he0,(mem_erase.mp he1).2,(mem_erase.mp he2).2,
    (mem_erase.mp he3).2,(mem_erase.mp he1).1.symm,
    (mem_erase.mp he2).1.symm,(mem_erase.mp he3).1.symm,h12',h13',h23'⟩
private lemma card_sdiff_univ (S:Finset (Fin 10)) :
    (univ \ S).card=10 - S.card:=by
  rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
private lemma card_union_compl4 (A B C D:Finset (Fin 10)) :
    ((univ \ (A∪B))∪(univ \ (B∪C)) ∪
     (univ \ (C∪D))∪(univ \ (D∪A))).card =
    10 - ((A∩C)∪(B∩D)).card:=by
  have heq:(univ \ (A∪B))∪(univ \ (B∪C)) ∪
      (univ \ (C∪D))∪(univ \ (D∪A)) =
      univ \ ((A∩C)∪(B∩D)):=by
    ext x
    simp only [Finset.mem_union,mem_sdiff,mem_univ,true_and,mem_inter];tauto
  rw [heq,card_sdiff_univ]
theorem tU7 {A0 A1 A2 A3:Finset (Fin 10)}
    (hA0:A0.card<=2) (hA1:A1.card<=2) (hA2:A2.card<=2) (_hA3:A3.card<=2)
    (h4:7<=((univ \ (A0∪A1))∪(univ \ (A1∪A2)) ∪
               (univ \ (A2∪A3))∪(univ \ (A3∪A0))).card) :
    7<=((univ \ (A0∪A1))∪(univ \ (A1∪A2))∪(univ \ (A2∪A3))).card:=by
  have hU:((A0∩A2)∪(A1∩A3)).card<=3:=by
    rw [card_union_compl4] at h4;omega
  let T:=(A0∪A1)∩(A1∪A2)∩(A2∪A3);have heq:(univ \ (A0∪A1))∪(univ \ (A1∪A2))∪(univ \ (A2∪A3)) =
      univ \ T:=by
    ext x
    simp only [T,Finset.mem_union,mem_sdiff,mem_univ,true_and,mem_inter];tauto
  rw [heq,card_sdiff_univ];have hT_sub:T⊆(A0∩A2)∪(A1∩(A2∪A3)):=by
    intro x hx;simp only [T,mem_inter,Finset.mem_union] at hx ⊢;tauto
  by_contra hlt
  have hT4:4<=T.card:=by omega
  have h_sum:=(card_le_card hT_sub).trans (card_union_le _ _);have h1:(A0∩A2).card<=2:=(card_le_card inter_subset_left).trans hA0;have h2:(A1∩(A2∪A3)).card<=2:=(card_le_card inter_subset_left).trans hA1;have h_eq1:(A0∩A2).card=2:=by omega
  have h_eq2:(A1∩(A2∪A3)).card=2:=by omega
  have hA02_eq:A0∩A2=A2:=eq_of_subset_of_card_le inter_subset_right (by omega)
  have hdisj:Disjoint (A0∩A2) (A1∩(A2∪A3)):=by
    rw [disjoint_iff_inter_eq_empty];by_contra hne;have hpos:0<((A0∩A2)∩(A1∩(A2∪A3))).card :=
      card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    have hcu:=card_union_add_card_inter (A0∩A2) (A1∩(A2∪A3));have:=card_le_card hT_sub
    omega
  have hsub13:A1∩(A2∪A3)⊆A1∩A3:=by
    intro x hx;have hx1:x∈A1:=(mem_inter.mp hx).1;have hx23:x∈A2∪A3:=(mem_inter.mp hx).2;have hx_not2:x∉A2:=by
      intro hx2;rw [←hA02_eq] at hx2;exact disjoint_left.mp hdisj hx2 hx
    rcases Finset.mem_union.mp hx23 with h2'|h3'
    . exact absurd h2' hx_not2
    . exact mem_inter.mpr ⟨hx1,h3'⟩
  have hsubU:T⊆(A0∩A2)∪(A1∩A3) :=
    hT_sub.trans (union_subset_union Subset.rfl hsub13)
  have:=card_le_card hsubU
  omega
private lemma quad_eq_of_mem {α:Type*} [DecidableEq α] {a b c d e f g h:α}
    (h1:a=e\/a=f\/a=g\/a=h) (h2:b=e\/b=f\/b=g\/b=h)
    (h3:c=e\/c=f\/c=g\/c=h) (h4:d=e\/d=f\/d=g\/d=h)
    (h5:e=a\/e=b\/e=c\/e=d) (h6:f=a\/f=b\/f=c\/f=d)
    (h7:g=a\/g=b\/g=c\/g=d) (h8:h=a\/h=b\/h=c\/h=d) :
    ({a,b,c,d}:Finset α)={e,f,g,h}:=by
  ext t
  simp only [mem_insert,mem_singleton];constructor
  . rintro (rfl|rfl|rfl|rfl)<;>assumption
  . rintro (rfl|rfl|rfl|rfl)<;>assumption
private lemma union4_rot1 {α:Type*} [DecidableEq α] (X0 X1 X2 X3:Finset α) :
    X3∪X0∪X1∪X2=X0∪X1∪X2∪X3:=by
  ext t;simp only [Finset.mem_union]
  constructor
  . rintro (((h|h)|h)|h);exact Or.inr h;exact Or.inl (Or.inl (Or.inl h));exact Or.inl (Or.inl (Or.inr h));exact Or.inl (Or.inr h)
  . rintro (((h|h)|h)|h);exact Or.inl (Or.inl (Or.inr h));exact Or.inl (Or.inr h);exact Or.inr h;exact Or.inl (Or.inl (Or.inl h))
private lemma union4_rot2 {α:Type*} [DecidableEq α] (X0 X1 X2 X3:Finset α) :
    X2∪X3∪X0∪X1=X0∪X1∪X2∪X3:=by
  rw [←union4_rot1,←union4_rot1]
private lemma union4_rot3 {α:Type*} [DecidableEq α] (X0 X1 X2 X3:Finset α) :
    X1∪X2∪X3∪X0=X0∪X1∪X2∪X3:=by
  rw [←union4_rot1,←union4_rot1,←union4_rot1]
private lemma union3_perm1 {α:Type*} [DecidableEq α] (X0 X1 X3:Finset α) :
    X0∪X1∪X3=X3∪X0∪X1:=by
  ext t;simp only [Finset.mem_union]
  constructor
  . rintro ((h|h)|h);exact Or.inl (Or.inr h);exact Or.inr h;exact Or.inl (Or.inl h)
  . rintro ((h|h)|h);exact Or.inr h;exact Or.inl (Or.inl h);exact Or.inl (Or.inr h)
private lemma union3_perm2 {α:Type*} [DecidableEq α] (X0 X2 X3:Finset α) :
    X0∪X2∪X3=X2∪X3∪X0:=by
  rw [union3_perm1,union3_perm1]
private lemma complete_edges_from_spokes {A0 A1 A2 A3:Finset (Fin 10)}
    (hA0:A0.card<=2) (hA1:A1.card<=2) (hA2:A2.card<=2) (hA3:A3.card<=2)
    (S:Finset (Fin 10))
    (hS4:S.card<=4)
    (hS_cap:(S∩((univ \ (A0∪A1))∪(univ \ (A1∪A2)) ∪
                    (univ \ (A2∪A3))∪(univ \ (A3∪A0)))).card+4 <=
              ((univ \ (A0∪A1))∪(univ \ (A1∪A2)) ∪
               (univ \ (A2∪A3))∪(univ \ (A3∪A0))).card) :
    ∃ e0 e1 e2 e3:Fin 10,
      e0∈(univ \ (A0∪A1)) \ S /\
      e1∈(univ \ (A1∪A2)) \ S /\
      e2∈(univ \ (A2∪A3)) \ S /\
      e3∈(univ \ (A3∪A0)) \ S /\
      e0≠e1/\e0≠e2/\e0≠e3/\e1≠e2/\e1≠e3/\e2≠e3:=by
  let Le0:=univ \ (A0∪A1);let Le1:=univ \ (A1∪A2);let Le2:=univ \ (A2∪A3);let Le3:=univ \ (A3∪A0);let Ue:=Le0∪Le1∪Le2∪Le3;have hS_cap':(S∩Ue).card+4<=Ue.card:=hS_cap;have hLe0:6<=Le0.card:=by
    dsimp [Le0];rw [card_sdiff_univ];have:=card_union_le A0 A1;omega
  have hLe1:6<=Le1.card:=by
    dsimp [Le1];rw [card_sdiff_univ];have:=card_union_le A1 A2;omega
  have hLe2:6<=Le2.card:=by
    dsimp [Le2];rw [card_sdiff_univ];have:=card_union_le A2 A3;omega
  have hLe3:6<=Le3.card:=by
    dsimp [Le3];rw [card_sdiff_univ];have:=card_union_le A3 A0;omega
  have sdiff_card_ge:∀ (X:Finset (Fin 10)),X.card - (S∩X).card<=(X \ S).card:=by
    intro X;have h1:=card_sdiff_add_card_inter X S;rw [inter_comm] at h1;omega
  have h4_rem:4<=(Le0 \ S∪Le1 \ S∪Le2 \ S∪Le3 \ S).card:=by
    have heq:Le0 \ S∪Le1 \ S∪Le2 \ S∪Le3 \ S=Ue \ S:=by
      ext x;simp [Ue,Finset.mem_union,mem_sdiff];tauto
    rw [heq];have h1:=sdiff_card_ge Ue;have h2:=hS_cap';omega
  have q54:∀ (X:Finset (Fin 10)),6<=X.card->2<=(X \ S).card:=by
    intro X hX;have h1:=sdiff_card_ge X;have h2:(S∩X).card<=S.card:=card_le_card inter_subset_left;omega
  have q55:∀ (X Y Z:Finset (Fin 10)),
      (X∪Y∪Z⊆Ue) ->
      (7<=Ue.card->7<=(X∪Y∪Z).card) ->
      6<=(X∪Y∪Z).card ->
      3<=(X \ S∪Y \ S∪Z \ S).card:=by
    intro X Y Z hsub hge7 hge6;have heq:X \ S∪Y \ S∪Z \ S=(X∪Y∪Z) \ S:=by
      ext x;simp [Finset.mem_union,mem_sdiff];tauto
    rw [heq];have h1:=sdiff_card_ge (X∪Y∪Z);have h2:(S∩(X∪Y∪Z)).card<=(S∩Ue).card :=
      card_le_card (Finset.inter_subset_inter_left hsub)
    by_cases hU7:7<=Ue.card
    . have:=hge7 hU7
      have h3:(S∩(X∪Y∪Z)).card<=S.card:=card_le_card inter_subset_left;omega
    ·
      omega
  refine eSD4 (q54 Le0 hLe0) (q54 Le1 hLe1) (q54 Le2 hLe2) (q54 Le3 hLe3)
    (q55 Le0 Le1 Le2 (by intro x hx;simp only [Ue,Finset.mem_union] at hx ⊢;tauto)
      (fun hU7=>tU7 hA0 hA1 hA2 hA3 hU7)
      (hLe0.trans (card_le_card (subset_union_left.trans subset_union_left))))
    (q55 Le0 Le1 Le3 (by intro x hx;simp only [Ue,Finset.mem_union] at hx ⊢;tauto)
      (fun hU7=>by
        have hrot:7<=(Le3∪Le0∪Le1∪Le2).card:=by rw [union4_rot1];exact hU7
        have:=tU7 hA3 hA0 hA1 hA2 hrot
        rw [union3_perm1];exact this)
      (hLe0.trans (card_le_card (subset_union_left.trans subset_union_left))))
    (q55 Le0 Le2 Le3 (by intro x hx;simp only [Ue,Finset.mem_union] at hx ⊢;tauto)
      (fun hU7=>by
        have hrot:7<=(Le2∪Le3∪Le0∪Le1).card:=by rw [union4_rot2];exact hU7
        have:=tU7 hA2 hA3 hA0 hA1 hrot
        rw [union3_perm2];exact this)
      (hLe0.trans (card_le_card (subset_union_left.trans subset_union_left))))
    (q55 Le1 Le2 Le3 (by intro x hx;simp only [Ue,Finset.mem_union] at hx ⊢;tauto)
      (fun hU7=>by
        have hrot:7<=(Le1∪Le2∪Le3∪Le0).card:=by rw [union4_rot3];exact hU7
        exact tU7 hA1 hA2 hA3 hA0 hrot)
      (hLe1.trans (card_le_card (subset_union_left.trans subset_union_left))))
    h4_rem
private lemma cPl {α:Type*} [DecidableEq α] (a b:α) :
    ({a,b}:Finset α).card<=2:=by
  have:=card_insert_le a {b}
  rw [card_singleton] at this;omega
private lemma card_triple_le {α:Type*} [DecidableEq α] (a b c:α) :
    ({a,b,c}:Finset α).card<=3:=by
  have:=card_insert_le a {b,c}
  have:=cPl b c;omega
private lemma card_quad_le {α:Type*} [DecidableEq α] (a b c d:α) :
    ({a,b,c,d}:Finset α).card<=4:=by
  have:=card_insert_le a {b,c,d}
  have:=card_triple_le b c d;omega
private lemma pDf {S F:Finset (Fin 10)} (h:F.card<S.card) :
    ∃ x∈S,x∉F :=
  exSL h
theorem fC4
    {A0 A1 A2 A3 Ls0 Ls1 Ls2 Ls3:Finset (Fin 10)} {opp02 opp13:Prop}
    (hA0:A0.card<=2) (hA1:A1.card<=2) (hA2:A2.card<=2) (hA3:A3.card<=2)
    (hD0:Disjoint Ls0 A0) (hD1:Disjoint Ls1 A1) (hD2:Disjoint Ls2 A2) (hD3:Disjoint Ls3 A3)
    (hLs0:4<=Ls0.card) (hLs1:4<=Ls1.card) (hLs2:4<=Ls2.card) (hLs3:4<=Ls3.card)
    (hopp02:opp02->5<=Ls0.card/\5<=Ls2.card/\(A0∩A2).card<=1)
    (hopp13:opp13->5<=Ls1.card/\5<=Ls3.card/\(A1∩A3).card<=1) :
    ∃ (s0 s1 s2 s3 e0 e1 e2 e3:Fin 10),
      s0∈Ls0/\s1∈Ls1/\s2∈Ls2/\s3∈Ls3 /\
      s0≠s1/\s1≠s2/\s2≠s3/\s3≠s0 /\
      (opp02->s0≠s2)/\(opp13->s1≠s3) /\
      e0∈univ \ (A0∪A1)/\e1∈univ \ (A1∪A2) /\
      e2∈univ \ (A2∪A3)/\e3∈univ \ (A3∪A0) /\
      e0≠e1/\e0≠e2/\e0≠e3/\e1≠e2/\e1≠e3/\e2≠e3 /\
      ({e0,e1,e2,e3}:Finset (Fin 10))∩{s0,s1,s2,s3}=∅:=by
  let Le0:=univ \ (A0∪A1);let Le1:=univ \ (A1∪A2);let Le2:=univ \ (A2∪A3);let Le3:=univ \ (A3∪A0);let Ue:=Le0∪Le1∪Le2∪Le3;have hUe_card:Ue.card=10 - ((A0∩A2)∪(A1∩A3)).card:=card_union_compl4 A0 A1 A2 A3;have hUe_ge6:6<=Ue.card:=by
    have h1:(A0∩A2).card<=2:=(card_le_card inter_subset_left).trans hA0;have h2:(A1∩A3).card<=2:=(card_le_card inter_subset_left).trans hA1;have h3:=card_union_le (A0∩A2) (A1∩A3);omega
  have finish:∀ s0 s1 s2 s3:Fin 10,
      s0∈Ls0->s1∈Ls1->s2∈Ls2->s3∈Ls3 ->
      s0≠s1->s1≠s2->s2≠s3->s3≠s0 ->
      (opp02->s0≠s2)->(opp13->s1≠s3) ->
      (({s0,s1,s2,s3}:Finset (Fin 10))∩Ue).card+4<=Ue.card ->
      ∃ (s0 s1 s2 s3 e0 e1 e2 e3:Fin 10),
        s0∈Ls0/\s1∈Ls1/\s2∈Ls2/\s3∈Ls3 /\
        s0≠s1/\s1≠s2/\s2≠s3/\s3≠s0 /\
        (opp02->s0≠s2)/\(opp13->s1≠s3) /\
        e0∈Le0/\e1∈Le1/\e2∈Le2/\e3∈Le3 /\
        e0≠e1/\e0≠e2/\e0≠e3/\e1≠e2/\e1≠e3/\e2≠e3 /\
        ({e0,e1,e2,e3}:Finset (Fin 10))∩{s0,s1,s2,s3}=∅:=by
    intro s0 s1 s2 s3 hs0 hs1 hs2 hs3 h01 h12 h23 h30 h02 h13 hcap;let S:Finset (Fin 10):={s0,s1,s2,s3};have hS4:S.card<=4:=card_quad_le s0 s1 s2 s3;obtain ⟨e0,e1,e2,e3,he0,he1,he2,he3,h_01,h_02,h_03,h_12,h_13,h_23⟩ :=
      complete_edges_from_spokes hA0 hA1 hA2 hA3 S hS4 hcap
    refine ⟨s0,s1,s2,s3,e0,e1,e2,e3,hs0,hs1,hs2,hs3,h01,h12,h23,h30,h02,h13,
      (mem_sdiff.mp he0).1,(mem_sdiff.mp he1).1,
      (mem_sdiff.mp he2).1,(mem_sdiff.mp he3).1,
      h_01,h_02,h_03,h_12,h_13,h_23,?_⟩
    rw [Finset.eq_empty_iff_forall_notMem];intro x hx;rcases mem_inter.mp hx with ⟨hxE,hxS⟩;simp only [mem_insert,mem_singleton] at hxE;rcases hxE with rfl|rfl|rfl|rfl
    . exact (mem_sdiff.mp he0).2 hxS
    . exact (mem_sdiff.mp he1).2 hxS
    . exact (mem_sdiff.mp he2).2 hxS
    . exact (mem_sdiff.mp he3).2 hxS
  have cap_le_three_of_eq:∀ (a b c:Fin 10),
      (({a,b,c}:Finset (Fin 10))∩Ue).card<=3:=fun a b c =>
    (card_le_card inter_subset_left).trans (card_triple_le a b c)
  have cap_le_three_of_out:∀ (a b c d:Fin 10),a∉Ue ->
      (({a,b,c,d}:Finset (Fin 10))∩Ue).card<=3:=by
    intro a b c d ha;have hsub:({a,b,c,d}:Finset (Fin 10))∩Ue⊆{b,c,d}:=by
      intro x hx;rcases mem_inter.mp hx with ⟨hx1,hxU⟩;simp only [mem_insert,mem_singleton] at hx1 ⊢;rcases hx1 with rfl|h
      . exact absurd hxU ha
      . exact h
    exact (card_le_card hsub).trans (card_triple_le b c d)
  by_cases hU8:8<=Ue.card
  . by_cases h02:opp02
    . obtain ⟨hL0_5,hL2_5,_⟩:=hopp02 h02
      by_cases h13:opp13
      . obtain ⟨hL1_5,hL3_5,_⟩:=hopp13 h13
        obtain ⟨s0,hs0⟩:=exists_mem_of_card_pos (by omega:1<=Ls0.card)
        obtain ⟨s1,hs1,h10⟩:=pDf (S:=Ls1) (F:={s0}) (by rw [card_singleton];omega)
        obtain ⟨s2,hs2,h2n⟩:=pDf (S:=Ls2) (F:={s0,s1}) (by
          have:=cPl s0 s1;omega)
        obtain ⟨s3,hs3,h3n⟩:=pDf (S:=Ls3) (F:={s0,s1,s2}) (by
          have:=card_triple_le s0 s1 s2;omega)
        simp only [mem_insert,mem_singleton,not_or] at h10 h2n h3n;refine finish s0 s1 s2 s3 hs0 hs1 hs2 hs3
          (Ne.symm h10) (Ne.symm h2n.2) (Ne.symm h3n.2.2) h3n.1
          (fun _=>Ne.symm h2n.1) (fun _=>Ne.symm h3n.2.1) ?_
        have:(({s0,s1,s2,s3}:Finset (Fin 10))∩Ue).card<=4:=by
          have:=card_le_card (inter_subset_left (s₁:={s0,s1,s2,s3}) (s₂:=Ue))
          have:=card_insert_le s0 {s1,s2,s3}
          have:=card_triple_le s1 s2 s3;omega
        omega
      ·
        obtain ⟨s1,hs1⟩:=exists_mem_of_card_pos (by omega:1<=Ls1.card)
        obtain ⟨s3,hs3⟩:=exists_mem_of_card_pos (by omega:1<=Ls3.card)
        obtain ⟨s0,hs0,h0n⟩:=pDf (S:=Ls0) (F:={s1,s3}) (by
          have:=cPl s1 s3;omega)
        obtain ⟨s2,hs2,h2n⟩:=pDf (S:=Ls2) (F:={s0,s1,s3}) (by
          have:=card_triple_le s0 s1 s3;omega)
        simp only [mem_insert,mem_singleton,not_or] at h0n h2n;refine finish s0 s1 s2 s3 hs0 hs1 hs2 hs3
          h0n.1 (Ne.symm h2n.2.1) h2n.2.2 (Ne.symm h0n.2)
          (fun _=>Ne.symm h2n.1) (fun h=>absurd h h13) ?_
        have:(({s0,s1,s2,s3}:Finset (Fin 10))∩Ue).card<=4:=by
          have:=card_le_card (inter_subset_left (s₁:={s0,s1,s2,s3}) (s₂:=Ue))
          have:=card_insert_le s0 {s1,s2,s3}
          have:=card_triple_le s1 s2 s3;omega
        omega
    . by_cases h13:opp13
      ·
        obtain ⟨hL1_5,hL3_5,_⟩:=hopp13 h13;obtain ⟨s0,hs0⟩:=exists_mem_of_card_pos (by omega:1<=Ls0.card)
        obtain ⟨s2,hs2⟩:=exists_mem_of_card_pos (by omega:1<=Ls2.card)
        obtain ⟨s1,hs1,h1n⟩:=pDf (S:=Ls1) (F:={s0,s2}) (by
          have:=cPl s0 s2;omega)
        obtain ⟨s3,hs3,h3n⟩:=pDf (S:=Ls3) (F:={s0,s1,s2}) (by
          have:=card_triple_le s0 s1 s2;omega)
        simp only [mem_insert,mem_singleton,not_or] at h1n h3n;refine finish s0 s1 s2 s3 hs0 hs1 hs2 hs3
          (Ne.symm h1n.1) h1n.2 (Ne.symm h3n.2.2) h3n.1
          (fun h=>absurd h h02) (fun _=>Ne.symm h3n.2.1) ?_
        have:(({s0,s1,s2,s3}:Finset (Fin 10))∩Ue).card<=4:=by
          have:=card_le_card (inter_subset_left (s₁:={s0,s1,s2,s3}) (s₂:=Ue))
          have:=card_insert_le s0 {s1,s2,s3}
          have:=card_triple_le s1 s2 s3;omega
        omega
      ·
        obtain ⟨s0,hs0⟩:=exists_mem_of_card_pos (by omega:1<=Ls0.card)
        obtain ⟨s1,hs1,h10⟩:=pDf (S:=Ls1) (F:={s0}) (by rw [card_singleton];omega)
        obtain ⟨s2,hs2,h21⟩:=pDf (S:=Ls2) (F:={s1}) (by rw [card_singleton];omega)
        obtain ⟨s3,hs3,h3n⟩:=pDf (S:=Ls3) (F:={s0,s2}) (by
          have:=cPl s0 s2;omega)
        simp only [mem_insert,mem_singleton,not_or] at h10 h21 h3n;refine finish s0 s1 s2 s3 hs0 hs1 hs2 hs3
          (Ne.symm h10) (Ne.symm h21) (Ne.symm h3n.2) h3n.1
          (fun h=>absurd h h02) (fun h=>absurd h h13) ?_
        have:(({s0,s1,s2,s3}:Finset (Fin 10))∩Ue).card<=4:=by
          have:=card_le_card (inter_subset_left (s₁:={s0,s1,s2,s3}) (s₂:=Ue))
          have:=card_insert_le s0 {s1,s2,s3}
          have:=card_triple_le s1 s2 s3;omega
        omega
  by_cases hU7:Ue.card=7
  ·
    have q126:¬opp13\/¬opp02:=by
      by_contra h
      push Not at h;have h1:=(hopp02 h.2).2.2
      have h2:=(hopp13 h.1).2.2;have h3:=card_union_le (A0∩A2) (A1∩A3);omega
    rcases q126 with h13|h02;·
      by_cases h13int:(Ls1∩Ls3).Nonempty
      . obtain ⟨x,hx⟩:=h13int
        have hx1:=(mem_inter.mp hx).1;have hx3:=(mem_inter.mp hx).2;obtain ⟨s0,hs0,h0x⟩:=pDf (S:=Ls0) (F:={x}) (by rw [card_singleton];omega)
        obtain ⟨s2,hs2,h2n⟩:=pDf (S:=Ls2) (F:={x,s0}) (by
          have:=cPl x s0;omega)
        simp only [mem_insert,mem_singleton,not_or] at h0x h2n;refine finish s0 x s2 x hs0 hx1 hs2 hx3 h0x (Ne.symm h2n.1) h2n.1 (Ne.symm h0x)
          (fun _=>Ne.symm h2n.2) (fun h=>absurd h h13) ?_
        have heqS:({s0,x,s2,x}:Finset (Fin 10))={s0,x,s2}:=by ext t;simp only [mem_insert,mem_singleton];constructor<;>rintro (rfl|rfl|rfl|rfl)<;>simp
        rw [heqS];have:=cap_le_three_of_eq s0 x s2;omega
      ·
        have hdisj13:Disjoint Ls1 Ls3 :=
          disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h13int)
        have hu8:8<=(Ls1∪Ls3).card:=by
          rw [card_union_of_disjoint hdisj13];omega
        obtain ⟨x,hxU,hxnot⟩:=exSL (s:=Ls1∪Ls3) (t:=Ue) (by omega)
        have pick02:∀ (s1 s3:Fin 10),
            ∃ s0 s2,s0∈Ls0/\s2∈Ls2/\s0≠s1/\s0≠s3/\s2≠s1/\s2≠s3 /\
              (opp02->s0≠s2):=by
          intro s1 s3;obtain ⟨s0,hs0,h0n⟩:=pDf (S:=Ls0) (F:={s1,s3}) (by
            have:=cPl s1 s3;omega)
          simp only [mem_insert,mem_singleton,not_or] at h0n;by_cases h02':opp02
          . obtain ⟨_,hL2_5,_⟩:=hopp02 h02'
            obtain ⟨s2,hs2,h2n⟩:=pDf (S:=Ls2) (F:={s0,s1,s3}) (by
              have:=card_triple_le s0 s1 s3;omega)
            simp only [mem_insert,mem_singleton,not_or] at h2n;exact ⟨s0,s2,hs0,hs2,h0n.1,h0n.2,h2n.2.1,h2n.2.2,fun _=>Ne.symm h2n.1⟩
          . obtain ⟨s2,hs2,h2n⟩:=pDf (S:=Ls2) (F:={s1,s3}) (by
              have:=cPl s1 s3;omega)
            simp only [mem_insert,mem_singleton,not_or] at h2n;exact ⟨s0,s2,hs0,hs2,h0n.1,h0n.2,h2n.1,h2n.2,fun h=>absurd h h02'⟩
        rcases Finset.mem_union.mp hxU with hx1|hx3
        . obtain ⟨s3,hs3⟩:=exists_mem_of_card_pos (by omega:1<=Ls3.card)
          obtain ⟨s0,s2,hs0,hs2,h01,h03,h21,h23,h02'⟩:=pick02 x s3;refine finish s0 x s2 s3 hs0 hx1 hs2 hs3 h01 (Ne.symm h21) h23 (Ne.symm h03)
            h02' (fun h=>absurd h h13) ?_
          have hSperm:({s0,x,s2,s3}:Finset (Fin 10))={x,s0,s2,s3}:=Finset.insert_comm s0 x {s2,s3};rw [hSperm];have:=cap_le_three_of_out x s0 s2 s3 hxnot;omega
        . obtain ⟨s1,hs1⟩:=exists_mem_of_card_pos (by omega:1<=Ls1.card)
          obtain ⟨s0,s2,hs0,hs2,h01,h03,h21,h23,h02'⟩:=pick02 s1 x;refine finish s0 s1 s2 x hs0 hs1 hs2 hx3 h01 (Ne.symm h21) h23 (Ne.symm h03)
            h02' (fun h=>absurd h h13) ?_
          have hSperm:({s0,s1,s2,x}:Finset (Fin 10))={x,s0,s1,s2}:=quad_eq_of_mem (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          rw [hSperm];have:=cap_le_three_of_out x s0 s1 s2 hxnot;omega
    ·
      by_cases h02int:(Ls0∩Ls2).Nonempty
      . obtain ⟨x,hx⟩:=h02int
        have hx0:=(mem_inter.mp hx).1;have hx2:=(mem_inter.mp hx).2;obtain ⟨s1,hs1,h1x⟩:=pDf (S:=Ls1) (F:={x}) (by rw [card_singleton];omega)
        obtain ⟨s3,hs3,h3n⟩:=pDf (S:=Ls3) (F:={x,s1}) (by
          have:=cPl x s1;omega)
        simp only [mem_insert,mem_singleton,not_or] at h1x h3n;refine finish x s1 x s3 hx0 hs1 hx2 hs3 (Ne.symm h1x) h1x (Ne.symm h3n.1) h3n.1
          (fun h=>absurd h h02) (fun _=>Ne.symm h3n.2) ?_
        have heqS:({x,s1,x,s3}:Finset (Fin 10))={x,s1,s3}:=by ext t;simp only [mem_insert,mem_singleton];constructor<;>rintro (rfl|rfl|rfl|rfl)<;>simp
        rw [heqS];have:=cap_le_three_of_eq x s1 s3;omega
      . have hdisj02:Disjoint Ls0 Ls2 :=
          disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h02int)
        have hu8:8<=(Ls0∪Ls2).card:=by
          rw [card_union_of_disjoint hdisj02];omega
        obtain ⟨x,hxU,hxnot⟩:=exSL (s:=Ls0∪Ls2) (t:=Ue) (by omega)
        have pick13:∀ (s0 s2:Fin 10),
            ∃ s1 s3,s1∈Ls1/\s3∈Ls3/\s1≠s0/\s1≠s2/\s3≠s0/\s3≠s2 /\
              (opp13->s1≠s3):=by
          intro s0 s2;obtain ⟨s1,hs1,h1n⟩:=pDf (S:=Ls1) (F:={s0,s2}) (by
            have:=cPl s0 s2;omega)
          simp only [mem_insert,mem_singleton,not_or] at h1n;by_cases h13':opp13
          . obtain ⟨_,hL3_5,_⟩:=hopp13 h13'
            obtain ⟨s3,hs3,h3n⟩:=pDf (S:=Ls3) (F:={s1,s0,s2}) (by
              have:=card_triple_le s1 s0 s2;omega)
            simp only [mem_insert,mem_singleton,not_or] at h3n;exact ⟨s1,s3,hs1,hs3,h1n.1,h1n.2,h3n.2.1,h3n.2.2,fun _=>Ne.symm h3n.1⟩
          . obtain ⟨s3,hs3,h3n⟩:=pDf (S:=Ls3) (F:={s0,s2}) (by
              have:=cPl s0 s2;omega)
            simp only [mem_insert,mem_singleton,not_or] at h3n;exact ⟨s1,s3,hs1,hs3,h1n.1,h1n.2,h3n.1,h3n.2,fun h=>absurd h h13'⟩
        rcases Finset.mem_union.mp hxU with hx0|hx2
        . obtain ⟨s2,hs2⟩:=exists_mem_of_card_pos (by omega:1<=Ls2.card)
          obtain ⟨s1,s3,hs1,hs3,h10,h12,h30,h32,h13'⟩:=pick13 x s2;refine finish x s1 s2 s3 hx0 hs1 hs2 hs3 (Ne.symm h10) h12 (Ne.symm h32) h30
            (fun h=>absurd h h02) h13' ?_
          have:=cap_le_three_of_out x s1 s2 s3 hxnot;omega
        . obtain ⟨s0,hs0⟩:=exists_mem_of_card_pos (by omega:1<=Ls0.card)
          obtain ⟨s1,s3,hs1,hs3,h10,h12,h30,h32,h13'⟩:=pick13 s0 x;refine finish s0 s1 x s3 hs0 hs1 hx2 hs3 (Ne.symm h10) h12 (Ne.symm h32) h30
            (fun h=>absurd h h02) h13' ?_
          have hSperm:({s0,s1,x,s3}:Finset (Fin 10))={x,s0,s1,s3}:=quad_eq_of_mem (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          rw [hSperm];have:=cap_le_three_of_out x s0 s1 s3 hxnot;omega
  have hU6:Ue.card=6:=by omega
  have h02_2:(A0∩A2).card=2:=by
    have h1:(A0∩A2).card<=2:=(card_le_card inter_subset_left).trans hA0;have h2:(A1∩A3).card<=2:=(card_le_card inter_subset_left).trans hA1;have h3:=card_union_le (A0∩A2) (A1∩A3);omega
  have h13_2:(A1∩A3).card=2:=by
    have h1:(A0∩A2).card<=2:=(card_le_card inter_subset_left).trans hA0;have h2:(A1∩A3).card<=2:=(card_le_card inter_subset_left).trans hA1;have h3:=card_union_le (A0∩A2) (A1∩A3);omega
  have hnot02:¬opp02:=fun h=>by have:=(hopp02 h).2.2;omega
  have hnot13:¬opp13:=fun h=>by have:=(hopp13 h).2.2;omega
  have hA0_eq:A0∩A2=A0:=eq_of_subset_of_card_le inter_subset_left (by omega)
  have hA2_eq:A0∩A2=A2:=eq_of_subset_of_card_le inter_subset_right (by omega)
  have hA1_eq:A1∩A3=A1:=eq_of_subset_of_card_le inter_subset_left (by omega)
  have hA3_eq:A1∩A3=A3:=eq_of_subset_of_card_le inter_subset_right (by omega)
  have hUe_eq:Ue=univ \ ((A0∩A2)∪(A1∩A3)):=by
    ext x;simp only [Ue,Le0,Le1,Le2,Le3,Finset.mem_union,mem_sdiff,mem_univ,true_and,mem_inter];tauto
  by_cases hboth:(Ls0∩Ls2).Nonempty/\(Ls1∩Ls3).Nonempty/\2<=((Ls0∩Ls2)∪(Ls1∩Ls3)).card
  . obtain ⟨hI02,hI13,hI2⟩:=hboth
    obtain ⟨x,y,hx,hy,hxy⟩:=exists_sdr_two (card_pos.mpr hI02)
      (card_pos.mpr hI13) hI2
    refine finish x y x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
      (mem_inter.mp hx).2 (mem_inter.mp hy).2
      hxy hxy.symm hxy hxy.symm (fun h=>absurd h hnot02) (fun h=>absurd h hnot13) ?_
    have heqS:({x,y,x,y}:Finset (Fin 10))={x,y}:=by ext t;simp only [mem_insert,mem_singleton];constructor<;>rintro (rfl|rfl|rfl|rfl)<;>simp
    rw [heqS];have:(({x,y}:Finset (Fin 10))∩Ue).card<=2:=by
      have:=card_le_card (inter_subset_left (s₁:={x,y}) (s₂:=Ue))
      have:=cPl x y;omega
    omega
  have out_of_le1_02:(Ls0∩Ls2).card<=1 ->
      ∃ y,y∈Ls0∪Ls2/\y∉Ue/\y∉Ls1/\y∉Ls3:=by
    intro hle1;have hu7:7<=(Ls0∪Ls2).card:=by
      have:=card_union_add_card_inter Ls0 Ls2;omega
    obtain ⟨y,hyU,hynot⟩:=exSL (s:=Ls0∪Ls2) (t:=Ue) (by omega)
    have hy_in:y∈(A0∩A2)∪(A1∩A3):=by
      by_contra h
      exact hynot (hUe_eq▸mem_sdiff.mpr ⟨mem_univ y,h⟩)
    have q127:y∉A0∩A2:=by
      intro h02';rcases Finset.mem_union.mp hyU with hy0|hy2
      . exact disjoint_left.mp hD0 hy0 (hA0_eq▸h02')
      . exact disjoint_left.mp hD2 hy2 (hA2_eq▸h02')
    have hy13:y∈A1∩A3:=by
      rcases Finset.mem_union.mp hy_in with h1|h2
      . exact absurd h1 q127
      . exact h2
    exact ⟨y,hyU,hynot,
      fun h=>disjoint_left.mp hD1 h (hA1_eq▸hy13),
      fun h=>disjoint_left.mp hD3 h (hA3_eq▸hy13)⟩
  have out_of_le1_13:(Ls1∩Ls3).card<=1 ->
      ∃ z,z∈Ls1∪Ls3/\z∉Ue/\z∉Ls0/\z∉Ls2:=by
    intro hle1;have hu7:7<=(Ls1∪Ls3).card:=by
      have:=card_union_add_card_inter Ls1 Ls3;omega
    obtain ⟨z,hzU,hznot⟩:=exSL (s:=Ls1∪Ls3) (t:=Ue) (by omega)
    have hz_in:z∈(A0∩A2)∪(A1∩A3):=by
      by_contra h
      exact hznot (hUe_eq▸mem_sdiff.mpr ⟨mem_univ z,h⟩)
    have q128:z∉A1∩A3:=by
      intro h13';rcases Finset.mem_union.mp hzU with hz1|hz3
      . exact disjoint_left.mp hD1 hz1 (hA1_eq▸h13')
      . exact disjoint_left.mp hD3 hz3 (hA3_eq▸h13')
    have hz02:z∈A0∩A2:=by
      rcases Finset.mem_union.mp hz_in with h1|h2
      . exact h1
      . exact absurd h2 q128
    exact ⟨z,hzU,hznot,
      fun h=>disjoint_left.mp hD0 h (hA0_eq▸hz02),
      fun h=>disjoint_left.mp hD2 h (hA2_eq▸hz02)⟩
  by_cases hI13:(Ls1∩Ls3).Nonempty
  . have hle02:(Ls0∩Ls2).card<=1:=by
      by_contra hgt
      have hne02:(Ls0∩Ls2).Nonempty:=card_pos.mp (by omega)
      have hu2:2<=((Ls0∩Ls2)∪(Ls1∩Ls3)).card :=
        le_trans (by omega:2<=(Ls0∩Ls2).card) (card_le_card subset_union_left)
      exact hboth ⟨hne02,hI13,hu2⟩
    obtain ⟨x,hx⟩:=hI13;have hx1:=(mem_inter.mp hx).1;have hx3:=(mem_inter.mp hx).2;obtain ⟨y,hyU,hynot,hyn1,_⟩:=out_of_le1_02 hle02;have hyx:y≠x:=fun h=>hyn1 (h▸hx1)
    rcases Finset.mem_union.mp hyU with hy0|hy2
    . obtain ⟨s2,hs2,h2x⟩:=pDf (S:=Ls2) (F:={x}) (by rw [card_singleton];omega)
      simp only [mem_singleton] at h2x;refine finish y x s2 x hy0 hx1 hs2 hx3 hyx (Ne.symm h2x) h2x hyx.symm
        (fun h=>absurd h hnot02) (fun h=>absurd h hnot13) ?_
      have hsub:({y,x,s2,x}:Finset (Fin 10))∩Ue⊆{x,s2}:=by
        intro t ht;rcases mem_inter.mp ht with ⟨ht1,htU⟩;simp only [mem_insert,mem_singleton] at ht1 ⊢;rcases ht1 with rfl|rfl|rfl|rfl
        . exact absurd htU hynot
        . exact Or.inl rfl
        . exact Or.inr rfl
        . exact Or.inl rfl
      have:=(card_le_card hsub).trans (cPl x s2);omega
    . obtain ⟨s0,hs0,h0x⟩:=pDf (S:=Ls0) (F:={x}) (by rw [card_singleton];omega)
      simp only [mem_singleton] at h0x;refine finish s0 x y x hs0 hx1 hy2 hx3 h0x hyx.symm hyx (Ne.symm h0x)
        (fun h=>absurd h hnot02) (fun h=>absurd h hnot13) ?_
      have hsub:({s0,x,y,x}:Finset (Fin 10))∩Ue⊆{s0,x}:=by
        intro t ht;rcases mem_inter.mp ht with ⟨ht1,htU⟩;simp only [mem_insert,mem_singleton] at ht1 ⊢;rcases ht1 with rfl|rfl|rfl|rfl
        . exact Or.inl rfl
        . exact Or.inr rfl
        . exact absurd htU hynot
        . exact Or.inr rfl
      have:=(card_le_card hsub).trans (cPl s0 x);omega
  . by_cases hI02:(Ls0∩Ls2).Nonempty
    . have hle13:(Ls1∩Ls3).card<=1:=by
        rw [not_nonempty_iff_eq_empty.mp hI13];simp
      obtain ⟨x,hx⟩:=hI02;have hx0:=(mem_inter.mp hx).1;have hx2:=(mem_inter.mp hx).2;obtain ⟨z,hzU,hznot,hzn0,_⟩:=out_of_le1_13 hle13;have hzx:z≠x:=fun h=>hzn0 (h▸hx0)
      rcases Finset.mem_union.mp hzU with hz1|hz3
      . obtain ⟨s3,hs3,h3x⟩:=pDf (S:=Ls3) (F:={x}) (by rw [card_singleton];omega)
        simp only [mem_singleton] at h3x;refine finish x z x s3 hx0 hz1 hx2 hs3 hzx.symm hzx (Ne.symm h3x) h3x
          (fun h=>absurd h hnot02) (fun h=>absurd h hnot13) ?_
        have hsub:({x,z,x,s3}:Finset (Fin 10))∩Ue⊆{x,s3}:=by
          intro t ht;rcases mem_inter.mp ht with ⟨ht1,htU⟩;simp only [mem_insert,mem_singleton] at ht1 ⊢;rcases ht1 with rfl|rfl|rfl|rfl
          . exact Or.inl rfl
          . exact absurd htU hznot
          . exact Or.inl rfl
          . exact Or.inr rfl
        have:=(card_le_card hsub).trans (cPl x s3);omega
      . obtain ⟨s1,hs1,h1x⟩:=pDf (S:=Ls1) (F:={x}) (by rw [card_singleton];omega)
        simp only [mem_singleton] at h1x;refine finish x s1 x z hx0 hs1 hx2 hz3 (Ne.symm h1x) h1x hzx.symm hzx
          (fun h=>absurd h hnot02) (fun h=>absurd h hnot13) ?_
        have hsub:({x,s1,x,z}:Finset (Fin 10))∩Ue⊆{x,s1}:=by
          intro t ht;rcases mem_inter.mp ht with ⟨ht1,htU⟩;simp only [mem_insert,mem_singleton] at ht1 ⊢;rcases ht1 with rfl|rfl|rfl|rfl
          . exact Or.inl rfl
          . exact Or.inr rfl
          . exact Or.inl rfl
          . exact absurd htU hznot
        have:=(card_le_card hsub).trans (cPl x s1);omega
    ·
      have hle02:(Ls0∩Ls2).card<=1:=by
        rw [not_nonempty_iff_eq_empty.mp hI02];simp
      have hle13:(Ls1∩Ls3).card<=1:=by
        rw [not_nonempty_iff_eq_empty.mp hI13];simp
      obtain ⟨y,hyU,hynot,hyn1,hyn3⟩:=out_of_le1_02 hle02;obtain ⟨z,hzU,hznot,hzn0,hzn2⟩:=out_of_le1_13 hle13;have hyz:y≠z:=fun h=>by
        rcases Finset.mem_union.mp hyU with hy0|hy2
        . exact hzn0 (h▸hy0)
        . exact hzn2 (h▸hy2)
      have cap_two_out:∀ (a b c d:Fin 10),a∉Ue->b∉Ue ->
          (({a,b,c,d}:Finset (Fin 10))∩Ue).card<=2:=by
        intro a b c d ha hb;have hsub:({a,b,c,d}:Finset (Fin 10))∩Ue⊆{c,d}:=by
          intro t ht;rcases mem_inter.mp ht with ⟨ht1,htU⟩;simp only [mem_insert,mem_singleton] at ht1 ⊢;rcases ht1 with rfl|rfl|h
          . exact absurd htU ha
          . exact absurd htU hb
          . exact h
        have:=(card_le_card hsub).trans (cPl c d);omega
      rcases Finset.mem_union.mp hyU with hy0|hy2 <;> rcases Finset.mem_union.mp hzU with hz1|hz3
      . obtain ⟨s2,hs2⟩:=exists_mem_of_card_pos (by omega:1<=Ls2.card)
        obtain ⟨s3,hs3,h32⟩:=pDf (S:=Ls3) (F:={s2}) (by rw [card_singleton];omega)
        simp only [mem_singleton] at h32;have h2z:s2≠z:=fun h=>hzn2 (h▸hs2)
        have h3y:s3≠y:=fun h=>hyn3 (h▸hs3)
        refine finish y z s2 s3 hy0 hz1 hs2 hs3 hyz h2z.symm (Ne.symm h32) h3y
          (fun h=>absurd h hnot02) (fun h=>absurd h hnot13) ?_
        have:=cap_two_out y z s2 s3 hynot hznot;omega
      . obtain ⟨s2,hs2⟩:=exists_mem_of_card_pos (by omega:1<=Ls2.card)
        obtain ⟨s1,hs1,h12⟩:=pDf (S:=Ls1) (F:={s2}) (by rw [card_singleton];omega)
        simp only [mem_singleton] at h12;have h2z:s2≠z:=fun h=>hzn2 (h▸hs2)
        have h1y:s1≠y:=fun h=>hyn1 (h▸hs1)
        refine finish y s1 s2 z hy0 hs1 hs2 hz3 h1y.symm h12 h2z hyz.symm
          (fun h=>absurd h hnot02) (fun h=>absurd h hnot13) ?_
        have hperm:({y,s1,s2,z}:Finset (Fin 10))={y,z,s1,s2}:=quad_eq_of_mem (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        rw [hperm];have:=cap_two_out y z s1 s2 hynot hznot;omega
      . obtain ⟨s0,hs0⟩:=exists_mem_of_card_pos (by omega:1<=Ls0.card)
        obtain ⟨s3,hs3,h30⟩:=pDf (S:=Ls3) (F:={s0}) (by rw [card_singleton];omega)
        simp only [mem_singleton] at h30;have h0z:s0≠z:=fun h=>hzn0 (h▸hs0)
        have h3y:s3≠y:=fun h=>hyn3 (h▸hs3)
        refine finish s0 z y s3 hs0 hz1 hy2 hs3 h0z hyz.symm h3y.symm h30
          (fun h=>absurd h hnot02) (fun h=>absurd h hnot13) ?_
        have hperm:({s0,z,y,s3}:Finset (Fin 10))={y,z,s0,s3}:=quad_eq_of_mem (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        rw [hperm];have:=cap_two_out y z s0 s3 hynot hznot;omega
      . obtain ⟨s0,hs0⟩:=exists_mem_of_card_pos (by omega:1<=Ls0.card)
        obtain ⟨s1,hs1,h10⟩:=pDf (S:=Ls1) (F:={s0}) (by rw [card_singleton];omega)
        simp only [mem_singleton] at h10;have h0z:s0≠z:=fun h=>hzn0 (h▸hs0)
        have h1y:s1≠y:=fun h=>hyn1 (h▸hs1)
        refine finish s0 s1 y z hs0 hs1 hy2 hz3 (Ne.symm h10) h1y hyz h0z.symm
          (fun h=>absurd h hnot02) (fun h=>absurd h hnot13) ?_
        have hperm:({s0,s1,y,z}:Finset (Fin 10))={y,z,s0,s1}:=quad_eq_of_mem (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        rw [hperm];have:=cap_two_out y z s0 s1 hynot hznot;omega
end C4L
namespace C4G
open SimpleGraph
def SEC {V:Type*} (G:SimpleGraph V) {m:ℕ} (c:G.edgeSet->Fin m) :
    Prop :=
  ∀ e f:G.edgeSet,e≠f->c e=c f ->
    ∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y
theorem greedy {α:Type*} [Fintype α] [DecidableEq α] (conf:α->α->Prop)
    (hsymm:∀ e f,conf e f->conf f e) (key:α->ℕ) (k:ℕ)
    (h:∀ e,∃ S:Finset α,S.card<=k/\∀ f,f≠e->conf e f->key e<=key f->f∈S) :
    ∃ c:α->Fin (k+1),∀ e f,e≠f->conf e f->c e≠c f:=by
  have main:∀ n (T:Finset α),T.card=n ->
      ∃ c:α->Fin (k+1),∀ e∈T,∀ f∈T,e≠f->conf e f->c e≠c f:=by
    intro n;induction n with
   |zero =>
      intro T hT;rw [Finset.card_eq_zero] at hT;subst hT;exact ⟨fun _=>0,by simp⟩
   |succ n ih =>
      intro T hT;have hne:T.Nonempty:=by
        rw [←card_pos];omega
      obtain ⟨e,heT,hmin⟩:=Finset.exists_min_image T key hne;obtain ⟨c,hc⟩:=ih (T.erase e) (by rw [card_erase_of_mem heT];omega)
      obtain ⟨S,hS,hSmem⟩:=h e;have hfree:∃ x:Fin (k+1),x∉S.image c:=by
        by_contra hcon
        push Not at hcon;have h1:(univ:Finset (Fin (k+1))).card<=(S.image c).card :=
          card_le_card fun x _=>hcon x
        have h2:=card_image_le (s:=S) (f:=c);rw [card_univ,Fintype.card_fin] at h1;omega
      obtain ⟨x,hx⟩:=hfree;refine ⟨Function.update c e x,?_⟩
      intro a ha b hb hab hconf;by_cases hae:a=e
      . subst hae
        have hba:b≠a:=fun h=>hab h.symm
        rw [Function.update_self,Function.update_of_ne hba];intro heq;exact hx (mem_image.2 ⟨b,hSmem b hba hconf (hmin b hb),heq.symm⟩)
      . by_cases hbe:b=e
        . subst hbe
          rw [Function.update_self,Function.update_of_ne hae];intro heq;exact hx (mem_image.2 ⟨a,hSmem a hae (hsymm _ _ hconf) (hmin a ha),heq⟩)
        . rw [Function.update_of_ne hae,Function.update_of_ne hbe]
          exact hc a (mem_erase.2 ⟨hae,ha⟩) b (mem_erase.2 ⟨hbe,hb⟩) hab hconf
  obtain ⟨c,hc⟩:=main _ univ rfl;exact ⟨c,fun e f hef hconf=>hc e (mem_univ _) f (mem_univ _) hef hconf⟩
section HaloMht77
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
def halo (u v:V) (P:Finset V):Finset V :=
  ((G.neighborFinset u).erase v \ P)∪(G.neighborFinset v).erase u
lemma cover {u v:V} (P:Finset V) {f:Sym2 V} (hf:f∈G.edgeSet) (hne:f≠s(u,v))
    (hP:∀ q∈P,q∉f) (hconf:∃ x∈s(u,v),∃ y∈f,x=y\/G.Adj x y) :
    ∃ y∈halo G u v P,y∈f:=by
  have hu:∀ w,G.Adj u w->w≠v->w∈f->∃ y∈halo G u v P,y∈f:=by
    intro w huw hwv hwf;refine ⟨w,mem_union_left _ ?_,hwf⟩
    rw [mem_sdiff,mem_erase,mem_neighborFinset];exact ⟨⟨hwv,huw⟩,fun hw=>hP w hw hwf⟩
  have hv:∀ w,G.Adj v w->w≠u->w∈f->∃ y∈halo G u v P,y∈f:=by
    intro w hvw hwu hwf;refine ⟨w,mem_union_right _ ?_,hwf⟩
    rw [mem_erase,mem_neighborFinset];exact ⟨hwu,hvw⟩
  obtain ⟨x,hx,y,hy,hxy⟩:=hconf;obtain ⟨z,rfl⟩:=Sym2.mem_iff_exists.1 hy;have hyz:G.Adj y z:=hf;rcases Sym2.mem_iff.1 hx with rfl|rfl
  . rcases hxy with rfl|had
    . exact hu z hyz (fun h=>hne (by rw [h])) (Sym2.mem_mk_right _ _)
    . by_cases hyv:y=v
      . subst hyv
        exact hv z hyz (fun h=>hne (by rw [h,Sym2.eq_swap])) (Sym2.mem_mk_right _ _)
      . exact hu y had hyv (Sym2.mem_mk_left _ _)
  . rcases hxy with rfl|had
    . exact hv z hyz (fun h=>hne (by rw [h,Sym2.eq_swap])) (Sym2.mem_mk_right _ _)
    . by_cases hyu:y=u
      . subst hyu
        exact hu z hyz (fun h=>hne (by rw [h])) (Sym2.mem_mk_right _ _)
      . exact hv y had hyu (Sym2.mem_mk_left _ _)
lemma halo_card {u v:V} (huv:G.Adj u v) (P:Finset V) :
    (halo G u v P).card<=((G.neighborFinset u).erase v \ P).card+(G.degree v - 1):=by
  refine (card_union_le _ _).trans ?_
  rw [card_erase_of_mem (by rw [mem_neighborFinset];exact huv.symm),
    card_neighborFinset_eq_degree]
theorem strong_of_halo (D k:ℕ) (hD:∀ x,G.degree x<=D) (d:V->ℕ)
    (h:∀ u v,G.Adj u v->d u<=d v ->
      ∃ P:Finset V,(∀ q∈P,d q<d u)/\(halo G u v P).card * D<=k) :
    ∃ c:G.edgeSet->Fin (k+1),SEC G c:=by
  classical
  let keyE:Sym2 V->ℕ:=Sym2.lift ⟨fun a b=>min (d a) (d b),fun a b=>min_comm _ _⟩
  have hkey:∀ (f:Sym2 V) (q:V),q∈f->keyE f<=d q:=by
    intro f;induction f using Sym2.ind with
   |_ a b =>
      intro q hq;rcases Sym2.mem_iff.1 hq with rfl|rfl
      . exact min_le_left _ _
      . exact min_le_right _ _
  have hstep:∀ u v,G.Adj u v->d u<=d v ->
      ∃ S:Finset G.edgeSet,S.card<=k/\∀ f:G.edgeSet,(f:Sym2 V)≠s(u,v) ->
        (∃ x∈s(u,v),∃ y∈(f:Sym2 V),x=y\/G.Adj x y)->d u<=keyE f->f∈S:=by
    intro u v huv hle;obtain ⟨P,hP,hcard⟩:=h u v huv hle;refine ⟨((halo G u v P).biUnion fun y=>G.incidenceFinset y).subtype (.∈G.edgeSet),
      ?_,?_⟩
    . calc (((halo G u v P).biUnion fun y=>G.incidenceFinset y).subtype
              (.∈G.edgeSet)).card
         <=((halo G u v P).biUnion fun y=>G.incidenceFinset y).card:=by
            rw [Finset.card_subtype];exact Finset.card_filter_le _ _
        _<=∑ y∈halo G u v P,(G.incidenceFinset y).card:=card_biUnion_le
        _<=∑ _y∈halo G u v P,D:=sum_le_sum fun y _=>by
            rw [G.card_incidenceFinset_eq_degree];exact hD y
        _=(halo G u v P).card * D:=by simp
        _<=k:=hcard
    . intro f hne hconf hk
      obtain ⟨y,hy,hyf⟩:=cover G P f.2 hne
        (fun q hq hqf=>by
          have h1:=hkey _ q hqf;have h2:=hP q hq;omega) hconf
      rw [Finset.mem_subtype,mem_biUnion];exact ⟨y,hy,by rw [SimpleGraph.mem_incidenceFinset];exact ⟨f.2,hyf⟩⟩
  obtain ⟨c,hc⟩:=greedy (α:=G.edgeSet)
    (fun e f=>∃ x∈(e:Sym2 V),∃ y∈(f:Sym2 V),x=y\/G.Adj x y)
    (by
      rintro e f ⟨x,hx,y,hy,hxy⟩
      exact ⟨y,hy,x,hx,hxy.imp Eq.symm SimpleGraph.Adj.symm⟩)
    (fun e=>keyE e) k
    (by
      rintro ⟨e,he⟩
      induction e using Sym2.ind with
     |_ a b =>
        have hab:G.Adj a b:=he;have hk:keyE s(a,b)=min (d a) (d b):=rfl;rcases le_total (d a) (d b) with hle|hle
        . obtain ⟨S,hS,hmem⟩:=hstep a b hab hle
          refine ⟨S,hS,fun f hfe hconf hkf =>
            hmem f (fun h=>hfe (Subtype.ext h)) hconf ?_⟩
          have:keyE s(a,b)<=keyE f:=hkf
          rw [hk,min_eq_left hle] at this;exact this
        . obtain ⟨S,hS,hmem⟩:=hstep b a hab.symm hle
          refine ⟨S,hS,fun f hfe hconf hkf =>
            hmem f (fun h=>hfe (Subtype.ext (h.trans Sym2.eq_swap))) ?_ ?_⟩
          . obtain ⟨x,hx,hrest⟩:=hconf
            exact ⟨x,by rw [Sym2.eq_swap];exact hx,hrest⟩
          . have:keyE s(a,b)<=keyE f:=hkf
            rw [hk,min_eq_right hle] at this;exact this)
  refine ⟨c,fun e f hef hcol x hx y hy=>?_⟩
  by_contra hcon
  refine hc e f hef ⟨x,hx,y,hy,?_⟩ hcol
  by_contra h
  exact hcon ⟨fun h1=>h (Or.inl h1),fun h2=>h (Or.inr h2)⟩
theorem scR2
    (hdeg:∀ x:V,G.degree x<=3)
    (hreach:∀ v:V,∃ w:V,G.Reachable v w/\G.degree w<=2) :
    ∃ c:G.edgeSet->Fin 10,SEC G c:=by
  classical
  have hside:∀ u v,G.Adj u v->((G.neighborFinset u).erase v).card=G.degree u - 1:=by
    intro u v huv;rw [card_erase_of_mem (by rw [mem_neighborFinset];exact huv),
      card_neighborFinset_eq_degree]
  have hex:∀ v,∃ n,∃ w,G.degree w<=2/\∃ p:G.Walk v w,p.length=n:=by
    intro v;obtain ⟨w,⟨p⟩,hw⟩:=hreach v;exact ⟨_,w,hw,p,rfl⟩
  let d:V->ℕ:=fun v=>Nat.find (hex v)
  have hd0:∀ v,d v=0->G.degree v<=2:=by
    intro v hv;obtain ⟨w,hw,p,hp⟩:=Nat.find_spec (hex v);have h0:p.length=0:=hp.trans hv;rw [SimpleGraph.Walk.eq_of_length_eq_zero h0];exact hw
  have hdpos:∀ v,d v≠0->∃ p,G.Adj v p/\d p<d v:=by
    intro v hv;obtain ⟨w,hw,p,hp⟩:=Nat.find_spec (hex v);cases p with
   |nil=>exact absurd hp.symm hv
   |cons had q =>
      refine ⟨_,had,?_⟩
      have h1:d _<=q.length:=Nat.find_min' (hex _) ⟨w,hw,q,rfl⟩;have h2:q.length+1=d v:=hp;omega
  exact strong_of_halo G 3 9 hdeg d (by
    intro u v huv hle;have h3:=hdeg v;by_cases hu:d u=0
    . refine ⟨∅,by simp,?_⟩
      have h1:=halo_card G huv ∅;rw [Finset.sdiff_empty,hside u v huv] at h1;have h2:=hd0 u hu;omega
    . obtain ⟨p,hup,hp⟩:=hdpos u hu
      refine ⟨{p},by simpa using hp,?_⟩
      have hpv:p≠v:=by
        rintro rfl
        omega
      have h1:=halo_card G huv {p};have h4:(((G.neighborFinset u).erase v) \ {p}).card
         =((G.neighborFinset u).erase v).card - 1:=by
        rw [Finset.sdiff_singleton_eq_erase,card_erase_of_mem];rw [mem_erase,mem_neighborFinset];exact ⟨hpv,hup⟩
      rw [h4,hside u v huv] at h1;have h2:=hdeg u;omega)
end HaloMht77
private lemma exists_unique_ext_neighbor {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (C:Finset V) {v a b:V}
    (hdeg:G.degree v=3)
    (hva:G.Adj v a) (hvb:G.Adj v b) (hab:a≠b)
    (haC:a∈C) (hbC:b∈C)
    (hCnb:∀ z∈C,G.Adj v z->z=a\/z=b) :
    ∃ u:V,u∉C/\G.Adj v u/\∀ w:V,G.Adj v w->w∉C->w=u:=by
  let R:=((G.neighborFinset v).erase a).erase b;have ha_mem:a∈G.neighborFinset v:=(G.mem_neighborFinset v a).mpr hva;have hb_mem:b∈(G.neighborFinset v).erase a :=
    mem_erase.mpr ⟨hab.symm,(G.mem_neighborFinset v b).mpr hvb⟩
  have hRcard:R.card=1:=by
    dsimp [R];rw [card_erase_of_mem hb_mem,card_erase_of_mem ha_mem,
        card_neighborFinset_eq_degree]
    omega
  obtain ⟨u,hReq⟩:=card_eq_one.mp hRcard;have huR:u∈R:=hReq.symm▸mem_singleton_self u;have hub:u≠b:=(mem_erase.mp huR).1;have hua:u≠a:=(mem_erase.mp (mem_erase.mp huR).2).1;have hvu:G.Adj v u :=
    (G.mem_neighborFinset v u).mp (mem_erase.mp (mem_erase.mp huR).2).2
  have huC:u∉C:=fun hu_in=>by
    rcases hCnb u hu_in hvu with h1|h2
    . exact hua h1
    . exact hub h2
  refine ⟨u,huC,hvu,fun w hvw hwC=>?_⟩
  have hwa:w≠a:=fun h=>hwC (h▸haC)
  have hwb:w≠b:=fun h=>hwC (h▸hbC)
  have hwR:w∈R:=mem_erase.mpr ⟨hwb,mem_erase.mpr ⟨hwa,(G.mem_neighborFinset v w).mpr hvw⟩⟩;rw [hReq] at hwR;exact mem_singleton.mp hwR
theorem scC4
    {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (hconn:G.Connected)
    (hrg:∀ x:V,G.degree x=3)
    (htri:∀ a b c:V,G.Adj a b->G.Adj b c->¬ G.Adj a c)
    (v0 v1 v2 v3:V)
    (h01:G.Adj v0 v1) (h12:G.Adj v1 v2) (h23:G.Adj v2 v3) (h30:G.Adj v3 v0)
    (h02:v0≠v2) (h13:v1≠v3) :
    ∃ c:G.edgeSet->Fin 10,SEC G c:=by
  classical
  have h01_ne:v0≠v1:=G.ne_of_adj h01;have h12_ne:v1≠v2:=G.ne_of_adj h12;have h23_ne:v2≠v3:=G.ne_of_adj h23;have h30_ne:v3≠v0:=G.ne_of_adj h30;have h_n02:¬ G.Adj v0 v2:=htri v0 v1 v2 h01 h12;have h_n13:¬ G.Adj v1 v3:=htri v1 v2 v3 h12 h23;let C:Finset V:={v0,v1,v2,v3};have hv0C:v0∈C:=by simp [C]
  have hv1C:v1∈C:=by simp [C]
  have hv2C:v2∈C:=by simp [C]
  have hv3C:v3∈C:=by simp [C]
  let VH:={x:V // x∉C};let H:SimpleGraph VH:={
    Adj:=fun a b=>G.Adj a.val b.val
    symm:=⟨fun _ _ h=>h.symm⟩
    loopless:=⟨fun a h=>G.loopless.irrefl a.val h⟩
  }
  have q36:∀ a:VH,H.degree a=((G.neighborFinset a.val) \ C).card:=by
    intro a;rw [←card_neighborFinset_eq_degree];refine card_bij (fun b _=>b.val) ?_ ?_ ?_
    . intro b hb
      rw [mem_neighborFinset] at hb;exact mem_sdiff.mpr ⟨(G.mem_neighborFinset a.val b.val).mpr hb,b.2⟩
    . intro b₁ _ b₂ _ heq
      exact Subtype.ext heq
    . intro w hw
      rcases mem_sdiff.mp hw with ⟨hw_nb,hwC⟩;exact ⟨⟨w,hwC⟩,(H.mem_neighborFinset a ⟨w,hwC⟩).mpr ((G.mem_neighborFinset a.val w).mp hw_nb),rfl⟩
  have q63:∀ a:VH,H.degree a<=3:=fun a=>by
    rw [q36];have h1:((G.neighborFinset a.val) \ C).card<=(G.neighborFinset a.val).card :=
      card_le_card sdiff_subset
    rw [card_neighborFinset_eq_degree,hrg a.val] at h1;exact h1
  have q129:∀ (a:VH) (v:V),v∈C->G.Adj a.val v->H.degree a<=2:=by
    intro a v hvC hav;rw [q36];have hsub:(G.neighborFinset a.val) \ C⊆(G.neighborFinset a.val).erase v:=by
      intro w hw;rcases mem_sdiff.mp hw with ⟨hw1,hw2⟩;exact mem_erase.mpr ⟨fun h=>hw2 (h▸hvC),hw1⟩
    have h1:=card_le_card hsub;rw [card_erase_of_mem ((G.mem_neighborFinset a.val v).mpr hav),
        card_neighborFinset_eq_degree,hrg a.val] at h1
    omega
  have hHreach:∀ a:VH,∃ w:VH,H.Reachable a w/\H.degree w<=2:=by
    have hwalk:∀ {x y:V} (p:G.Walk x y) (hx:x∉C),y∈C ->
        ∃ w:VH,H.Reachable ⟨x,hx⟩ w/\∃ v∈C,G.Adj w.val v:=by
      intro x y p hx hy;induction p with
     |nil=>exact absurd hy hx
     |@cons x y z hxy q ih =>
        by_cases hyC:y∈C
        . exact ⟨⟨x,hx⟩,SimpleGraph.Reachable.refl _,y,hyC,hxy⟩
        . obtain ⟨w,hreach,v,hvC,hwv⟩:=ih hyC hy
          exact ⟨w,SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (G:=H) hxy) hreach,
            v,hvC,hwv⟩
    intro a;obtain ⟨p⟩:=hconn a.val v0;obtain ⟨w,hreach,v,hvC,hwv⟩:=hwalk p a.2 hv0C;exact ⟨w,hreach,q129 w v hvC hwv⟩
  obtain ⟨cH,hcH⟩:=scR2 H q63 hHreach;let E_H:Finset G.edgeSet:=univ.filter (fun e:G.edgeSet=>∀ v∈C,v∉(e:Sym2 V))
  have lift_H:∀ e:G.edgeSet,e∈E_H ->
      ∃ eH:H.edgeSet,Sym2.map Subtype.val (eH:Sym2 VH)=(e:Sym2 V):=by
    intro e he;have heC:∀ v∈C,v∉(e:Sym2 V):=(mem_filter.mp he).2;rcases e with ⟨e',he'⟩;induction e' using Sym2.ind with
   |_ a b =>
      have haC:a∉C:=fun h=>heC a h (Sym2.mem_mk_left a b)
      have hbC:b∉C:=fun h=>heC b h (Sym2.mem_mk_right a b)
      exact ⟨⟨s(⟨a,haC⟩,⟨b,hbC⟩),he'⟩,rfl⟩
  let c_out:G.edgeSet->Fin 10:=fun e =>
    if h:∃ eH:H.edgeSet,Sym2.map Subtype.val (eH:Sym2 VH)=(e:Sym2 V) then cH h.choose else 0
  have hcOS:∀ e f:G.edgeSet,e∈E_H->f∈E_H->e≠f->c_out e=c_out f ->
      ∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro e f he hf hne hcq x hx y hy;have hex_e:=lift_H e he;have hex_f:=lift_H f hf;dsimp [c_out] at hcq;rw [dif_pos hex_e,dif_pos hex_f] at hcq;have heH_ne:hex_e.choose≠hex_f.choose:=by
      intro h;apply hne
      apply Subtype.ext
      rw [←hex_e.choose_spec,←hex_f.choose_spec,h]
    have hx':∃ xH∈(hex_e.choose:Sym2 VH),xH.val=x:=by
      have hx'':x∈Sym2.map Subtype.val (hex_e.choose:Sym2 VH):=hex_e.choose_spec.symm▸hx;exact Sym2.mem_map.mp hx''
    have hy':∃ yH∈(hex_f.choose:Sym2 VH),yH.val=y:=by
      have hy'':y∈Sym2.map Subtype.val (hex_f.choose:Sym2 VH):=hex_f.choose_spec.symm▸hy;exact Sym2.mem_map.mp hy''
    obtain ⟨xH,hxH,rfl⟩:=hx';obtain ⟨yH,hyH,rfl⟩:=hy';have ⟨h1,h2⟩:=hcH hex_e.choose hex_f.choose heH_ne hcq xH hxH yH hyH;exact ⟨fun h=>h1 (Subtype.ext h),h2⟩
  obtain ⟨u0,hu0C,hv0u0,q11⟩:=exists_unique_ext_neighbor G C (hrg v0) h01 h30.symm
    (Ne.symm h13).symm hv1C hv3C (fun z hz had=>by
      simp only [C,mem_insert,mem_singleton] at hz;rcases hz with h|h|h|h
      . rw [h] at had;exact absurd had (G.loopless.irrefl v0)
      . exact Or.inl h
      . rw [h] at had;exact absurd had h_n02
      . exact Or.inr h)
  obtain ⟨u1,hu1C,hv1u1,q12⟩:=exists_unique_ext_neighbor G C (hrg v1) h12 h01.symm
    h02.symm hv2C hv0C (fun z hz had=>by
      simp only [C,mem_insert,mem_singleton] at hz;rcases hz with h|h|h|h
      . exact Or.inr h
      . rw [h] at had;exact absurd had (G.loopless.irrefl v1)
      . exact Or.inl h
      . rw [h] at had;exact absurd had h_n13)
  obtain ⟨u2,hu2C,hv2u2,q13⟩:=exists_unique_ext_neighbor G C (hrg v2) h23 h12.symm
    h13.symm hv3C hv1C (fun z hz had=>by
      simp only [C,mem_insert,mem_singleton] at hz;rcases hz with h|h|h|h
      . rw [h] at had;exact absurd had.symm h_n02
      . exact Or.inr h
      . rw [h] at had;exact absurd had (G.loopless.irrefl v2)
      . exact Or.inl h)
  obtain ⟨u3,hu3C,hv3u3,q18⟩:=exists_unique_ext_neighbor G C (hrg v3) h30 h23.symm
    h02 hv0C hv2C (fun z hz had=>by
      simp only [C,mem_insert,mem_singleton] at hz;rcases hz with h|h|h|h
      . exact Or.inl h
      . rw [h] at had;exact absurd had.symm h_n13
      . exact Or.inr h
      . rw [h] at had;exact absurd had (G.loopless.irrefl v3))
  let ce0:G.edgeSet:=⟨s(v0,v1),h01⟩;let ce1:G.edgeSet:=⟨s(v1,v2),h12⟩;let ce2:G.edgeSet:=⟨s(v2,v3),h23⟩;let ce3:G.edgeSet:=⟨s(v3,v0),h30⟩;let sp0:G.edgeSet:=⟨s(v0,u0),hv0u0⟩;let sp1:G.edgeSet:=⟨s(v1,u1),hv1u1⟩;let sp2:G.edgeSet:=⟨s(v2,u2),hv2u2⟩;let sp3:G.edgeSet:=⟨s(v3,u3),hv3u3⟩;let E_inc:V->Finset G.edgeSet:=fun u=>E_H.filter (fun f=>u∈(f:Sym2 V))
  have card_E_inc_le:∀ u:V,(E_inc u).card<=((G.neighborFinset u) \ C).card:=by
    intro u;refine card_le_card_of_injOn
      (fun f:G.edgeSet=>if h:∃ w,(f:Sym2 V)=s(u,w) then h.choose else u) ?_ ?_
    . intro f hf
      dsimp only;have hfH:f∈E_H:=(mem_filter.mp hf).1;have huf:u∈(f:Sym2 V):=(mem_filter.mp hf).2;have hex:∃ w,(f:Sym2 V)=s(u,w):=Sym2.mem_iff_exists.mp huf;rw [dif_pos hex];let w:=hex.choose;have hw:(f:Sym2 V)=s(u,w):=hex.choose_spec;have had:G.Adj u w:=by have h2:=f.2;rw [hw] at h2;exact h2
      have hwC:w∉C:=fun h =>
        (mem_filter.mp hfH).2 w h (by rw [hw];exact Sym2.mem_mk_right _ _)
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset u _).mpr had,hwC⟩
    . intro f₁ hf₁ f₂ hf₂ heq
      dsimp only at heq;have h1:∃ w,(f₁:Sym2 V)=s(u,w):=Sym2.mem_iff_exists.mp (mem_filter.mp hf₁).2;have h2:∃ w,(f₂:Sym2 V)=s(u,w):=Sym2.mem_iff_exists.mp (mem_filter.mp hf₂).2;rw [dif_pos h1,dif_pos h2] at heq;exact Subtype.ext (by rw [h1.choose_spec,h2.choose_spec,heq])
  have deg_out_le3:∀ w:V,((G.neighborFinset w) \ C).card<=3:=fun w=>by
    have h1:((G.neighborFinset w) \ C).card<=(G.neighborFinset w).card :=
      card_le_card sdiff_subset
    rw [card_neighborFinset_eq_degree,hrg w] at h1;exact h1
  have deg_out_le2:∀ (u v:V),v∈C->G.Adj v u->((G.neighborFinset u) \ C).card<=2:=by
    intro u v hvC hvu;have hsub:(G.neighborFinset u) \ C⊆(G.neighborFinset u).erase v:=by
      intro w hw;rcases mem_sdiff.mp hw with ⟨hw1,hw2⟩;exact mem_erase.mpr ⟨fun h=>hw2 (h▸hvC),hw1⟩
    have h1:=card_le_card hsub;rw [card_erase_of_mem ((G.mem_neighborFinset u v).mpr hvu.symm),
        card_neighborFinset_eq_degree,hrg u] at h1
    omega
  have deg_out_le1:∀ (u va vb:V),va∈C->vb∈C->va≠vb ->
      G.Adj va u->G.Adj vb u->((G.neighborFinset u) \ C).card<=1:=by
    intro u va vb hvaC hvbC hne hvau hvbu;have hsub:(G.neighborFinset u) \ C⊆((G.neighborFinset u).erase va).erase vb:=by
      intro w hw;rcases mem_sdiff.mp hw with ⟨hw1,hw2⟩;exact mem_erase.mpr ⟨fun h=>hw2 (h▸hvbC),
        mem_erase.mpr ⟨fun h=>hw2 (h▸hvaC),hw1⟩⟩
    have h1:=card_le_card hsub;have hvb_mem:vb∈(G.neighborFinset u).erase va :=
      mem_erase.mpr ⟨hne.symm,(G.mem_neighborFinset u vb).mpr hvbu.symm⟩
    rw [card_erase_of_mem hvb_mem,
        card_erase_of_mem ((G.mem_neighborFinset u va).mpr hvau.symm),
        card_neighborFinset_eq_degree,hrg u] at h1
    omega
  let A0:Finset (Fin 10):=(E_inc u0).image c_out;let A1:Finset (Fin 10):=(E_inc u1).image c_out;let A2:Finset (Fin 10):=(E_inc u2).image c_out;let A3:Finset (Fin 10):=(E_inc u3).image c_out;have hA0:A0.card<=2:=card_image_le.trans ((card_E_inc_le u0).trans (deg_out_le2 u0 v0 hv0C hv0u0));have hA1:A1.card<=2:=card_image_le.trans ((card_E_inc_le u1).trans (deg_out_le2 u1 v1 hv1C hv1u1));have hA2:A2.card<=2:=card_image_le.trans ((card_E_inc_le u2).trans (deg_out_le2 u2 v2 hv2C hv2u2));have hA3:A3.card<=2:=card_image_le.trans ((card_E_inc_le u3).trans (deg_out_le2 u3 v3 hv3C hv3u3));let E_conf:G.edgeSet->Finset G.edgeSet:=fun e =>
    E_H.filter (fun f=>∃ x∈(e:Sym2 V),∃ y∈(f:Sym2 V),x=y\/G.Adj x y)
  let Ls0:Finset (Fin 10):=univ \ (E_conf sp0).image c_out;let Ls1:Finset (Fin 10):=univ \ (E_conf sp1).image c_out;let Ls2:Finset (Fin 10):=univ \ (E_conf sp2).image c_out;let Ls3:Finset (Fin 10):=univ \ (E_conf sp3).image c_out;have disj_spoke:∀ (v u:V) (hvu:G.Adj v u),
      Disjoint (univ \ (E_conf ⟨s(v,u),hvu⟩).image c_out) ((E_inc u).image c_out):=by
    intro v u hvu;rw [Finset.disjoint_left];intro col hcol_L hcol_A;obtain ⟨f,hf_inc,rfl⟩:=mem_image.mp hcol_A;have hfH:=(mem_filter.mp hf_inc).1;have huf:=(mem_filter.mp hf_inc).2;have hconf:f∈E_conf ⟨s(v,u),hvu⟩ :=
      mem_filter.mpr ⟨hfH,u,Sym2.mem_mk_right v u,u,huf,Or.inl rfl⟩
    exact (mem_sdiff.mp hcol_L).2 (mem_image.mpr ⟨f,hconf,rfl⟩)
  have hD0:Disjoint Ls0 A0:=disj_spoke v0 u0 hv0u0;have hD1:Disjoint Ls1 A1:=disj_spoke v1 u1 hv1u1;have hD2:Disjoint Ls2 A2:=disj_spoke v2 u2 hv2u2;have hD3:Disjoint Ls3 A3:=disj_spoke v3 u3 hv3u3;have spoke_conf_sub:∀ (v u:V) (hvC:v∈C) (hvu:G.Adj v u)
      (huniq:∀ w,G.Adj v w->w∉C->w=u),
      E_conf ⟨s(v,u),hvu⟩⊆((G.neighborFinset u) \ C).biUnion E_inc:=by
    intro v u hvC hvu huniq f hf;have hfH:f∈E_H:=(mem_filter.mp hf).1;obtain ⟨x,hx,y,hy,hxy⟩:=(mem_filter.mp hf).2;have hyC:y∉C:=fun h=>(mem_filter.mp hfH).2 y h hy
    have h_u_in:u∈(f:Sym2 V)->f∈((G.neighborFinset u) \ C).biUnion E_inc:=by
      intro huf;obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp huf;have huw:G.Adj u w:=by have h2:=f.2;rw [hw] at h2;exact h2
      have hwC:w∉C:=fun h=>(mem_filter.mp hfH).2 w h (by rw [hw];exact Sym2.mem_mk_right _ _)
      refine mem_biUnion.mpr ⟨w,mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw,hwC⟩,?_⟩
      exact mem_filter.mpr ⟨hfH,by rw [hw];exact Sym2.mem_mk_right _ _⟩
    rcases Sym2.mem_iff.mp hx with hxv|hxu
    . subst x
      rcases hxy with rfl|had
      . exact absurd hvC hyC
      . rw [huniq y had hyC] at hy;exact h_u_in hy
    . subst x
      rcases hxy with hyu|had
      . subst y;exact h_u_in hy
      . refine mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨(G.mem_neighborFinset u y).mpr had,hyC⟩,?_⟩
        exact mem_filter.mpr ⟨hfH,hy⟩
  have spoke_card_ge4:∀ (v u:V) (hvC:v∈C) (hvu:G.Adj v u)
      (huniq:∀ w,G.Adj v w->w∉C->w=u),
      4<=(univ \ (E_conf ⟨s(v,u),hvu⟩).image c_out).card:=by
    intro v u hvC hvu huniq;have h1:(E_conf ⟨s(v,u),hvu⟩).card<=6:=by
      calc (E_conf ⟨s(v,u),hvu⟩).card
         <=(((G.neighborFinset u) \ C).biUnion E_inc).card :=
            card_le_card (spoke_conf_sub v u hvC hvu huniq)
        _<=∑ w∈(G.neighborFinset u) \ C,(E_inc w).card:=card_biUnion_le
        _<=∑ _w∈(G.neighborFinset u) \ C,3 :=
            sum_le_sum fun w _=>(card_E_inc_le w).trans (deg_out_le3 w)
        _=((G.neighborFinset u) \ C).card * 3:=by simp
        _<=2 * 3:=Nat.mul_le_mul_right 3 (deg_out_le2 u v hvC hvu)
        _=6:=rfl
    have h2:((E_conf ⟨s(v,u),hvu⟩).image c_out).card<=6:=card_image_le.trans h1;rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  have hLs0:4<=Ls0.card:=spoke_card_ge4 v0 u0 hv0C hv0u0 q11;have hLs1:4<=Ls1.card:=spoke_card_ge4 v1 u1 hv1C hv1u1 q12;have hLs2:4<=Ls2.card:=spoke_card_ge4 v2 u2 hv2C hv2u2 q13;have hLs3:4<=Ls3.card:=spoke_card_ge4 v3 u3 hv3C hv3u3 q18;have opp_bounds:∀ (va vb ua ub:V)
      (hvaC:va∈C) (hvbC:vb∈C) (hvab:va≠vb)
      (huaC:ua∉C) (hubC:ub∉C)
      (hvau:G.Adj va ua) (hvbu:G.Adj vb ub)
      (huniqa:∀ w,G.Adj va w->w∉C->w=ua)
      (huniqb:∀ w,G.Adj vb w->w∉C->w=ub),
      (ua=ub\/G.Adj ua ub) ->
      5<=(univ \ (E_conf ⟨s(va,ua),hvau⟩).image c_out).card /\
      5<=(univ \ (E_conf ⟨s(vb,ub),hvbu⟩).image c_out).card /\
      (((E_inc ua).image c_out)∩((E_inc ub).image c_out)).card<=1:=by
    intro va vb ua ub hvaC hvbC hvab huaC hubC hvau hvbu huniqa huniqb hopp;rcases hopp with rfl|hadj_ab;·
      have hd1:((G.neighborFinset ua) \ C).card<=1 :=
        deg_out_le1 ua va vb hvaC hvbC hvab hvau hvbu
      have q92:∀ (v:V) (hvC:v∈C) (hvu:G.Adj v ua)
          (huniq:∀ w,G.Adj v w->w∉C->w=ua),
          5<=(univ \ (E_conf ⟨s(v,ua),hvu⟩).image c_out).card:=by
        intro v hvC hvu huniq;have h1:(E_conf ⟨s(v,ua),hvu⟩).card<=3:=by
          calc (E_conf ⟨s(v,ua),hvu⟩).card
             <=(((G.neighborFinset ua) \ C).biUnion E_inc).card :=
                card_le_card (spoke_conf_sub v ua hvC hvu huniq)
            _<=∑ w∈(G.neighborFinset ua) \ C,(E_inc w).card:=card_biUnion_le
            _<=∑ _w∈(G.neighborFinset ua) \ C,3 :=
                sum_le_sum fun w _=>(card_E_inc_le w).trans (deg_out_le3 w)
            _=((G.neighborFinset ua) \ C).card * 3:=by simp
            _<=1 * 3:=Nat.mul_le_mul_right 3 hd1
            _=3:=rfl
        have h2:((E_conf ⟨s(v,ua),hvu⟩).image c_out).card<=3:=card_image_le.trans h1;rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
      refine ⟨q92 va hvaC hvau huniqa,q92 vb hvbC hvbu huniqb,?_⟩
      calc (((E_inc ua).image c_out)∩((E_inc ua).image c_out)).card
         <=((E_inc ua).image c_out).card:=card_le_card inter_subset_left
        _<=(E_inc ua).card:=card_image_le
        _<=((G.neighborFinset ua) \ C).card:=card_E_inc_le ua
        _<=1:=hd1
    ·
      have q93:∀ (v1 v2 u1 u2:V) (hv1C:v1∈C) (hv2C:v2∈C)
          (hu2C:u2∉C) (hv1u1:G.Adj v1 u1) (hv2u2:G.Adj v2 u2) (hu12:G.Adj u1 u2)
          (huniq1:∀ w,G.Adj v1 w->w∉C->w=u1),
          5<=(univ \ (E_conf ⟨s(v1,u1),hv1u1⟩).image c_out).card:=by
        intro v1 v2 u1 u2 hv1C hv2C hu2C hv1u1 hv2u2 hu12 huniq1;have hu2_mem:u2∈(G.neighborFinset u1) \ C :=
          mem_sdiff.mpr ⟨(G.mem_neighborFinset u1 u2).mpr hu12,hu2C⟩
        have h1:(E_conf ⟨s(v1,u1),hv1u1⟩).card<=5:=by
          calc (E_conf ⟨s(v1,u1),hv1u1⟩).card
             <=(((G.neighborFinset u1) \ C).biUnion E_inc).card :=
                card_le_card (spoke_conf_sub v1 u1 hv1C hv1u1 huniq1)
            _<=∑ w∈(G.neighborFinset u1) \ C,(E_inc w).card:=card_biUnion_le
            _=(E_inc u2).card+∑ w∈((G.neighborFinset u1) \ C).erase u2,(E_inc w).card :=
                (add_sum_erase _ _ hu2_mem).symm
            _<=2+∑ _w∈((G.neighborFinset u1) \ C).erase u2,3:=by
                have h_u2:(E_inc u2).card<=2 :=
                  (card_E_inc_le u2).trans (deg_out_le2 u2 v2 hv2C hv2u2)
                have h_rest:∑ w∈((G.neighborFinset u1) \ C).erase u2,(E_inc w).card <=
                    ∑ _w∈((G.neighborFinset u1) \ C).erase u2,3 :=
                  sum_le_sum fun w _=>(card_E_inc_le w).trans (deg_out_le3 w)
                omega
            _=2+(((G.neighborFinset u1) \ C).erase u2).card * 3:=by simp
            _<=2+1 * 3:=by
                rw [card_erase_of_mem hu2_mem];have:=deg_out_le2 u1 v1 hv1C hv1u1;omega
            _=5:=rfl
        have h2:((E_conf ⟨s(v1,u1),hv1u1⟩).image c_out).card<=5:=card_image_le.trans h1;rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
      refine ⟨q93 va vb ua ub hvaC hvbC hubC hvau hvbu hadj_ab huniqa,
              q93 vb va ub ua hvbC hvaC huaC hvbu hvau hadj_ab.symm huniqb,?_⟩
      let e_ab:G.edgeSet:=⟨s(ua,ub),hadj_ab⟩;have hsub1:((E_inc ua).image c_out)∩((E_inc ub).image c_out)⊆{c_out e_ab}:=by
        intro col hcol;rcases mem_inter.mp hcol with ⟨hca,hcb⟩;obtain ⟨fa,hfa_inc,rfl⟩:=mem_image.mp hca;obtain ⟨fb,hfb_inc,hcq⟩:=mem_image.mp hcb;have hfaH:=(mem_filter.mp hfa_inc).1;have hfbH:=(mem_filter.mp hfb_inc).1;have hua_in:=(mem_filter.mp hfa_inc).2;have hub_in:=(mem_filter.mp hfb_inc).2;have hfeq:fa=fb:=by
          by_contra hne
          exact (hcOS fa fb hfaH hfbH hne hcq.symm ua hua_in ub hub_in).2 hadj_ab
        subst hfeq;have hfa_eq:fa=e_ab:=by
          obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp hua_in;have hwb:ub=w:=by
            rw [hw] at hub_in;rcases Sym2.mem_iff.mp hub_in with h1|h2
            . exact absurd h1.symm (G.ne_of_adj hadj_ab)
            . exact h2
          exact Subtype.ext (by rw [hw,←hwb])
        rw [hfa_eq];exact mem_singleton_self _
      exact (card_le_card hsub1).trans (by rw [card_singleton])
  let opp02:Prop:=u0=u2\/G.Adj u0 u2;let opp13:Prop:=u1=u3\/G.Adj u1 u3;obtain ⟨s0,s1,s2,s3,e0,e1,e2,e3,
      hs0,hs1,hs2,hs3,h_s01,h_s12,h_s23,h_s30,h_s02,h_s13,
      he0,he1,he2,he3,h_e01,h_e02,h_e03,h_e12,h_e13,h_e23,q130⟩ :=
    C4L.fC4
      hA0 hA1 hA2 hA3 hD0 hD1 hD2 hD3 hLs0 hLs1 hLs2 hLs3
      (opp_bounds v0 v2 u0 u2 hv0C hv2C h02 hu0C hu2C hv0u0 hv2u2 q11 q13)
      (opp_bounds v1 v3 u1 u3 hv1C hv3C h13 hu1C hu3C hv1u1 hv3u3 q12 q18)
  have h8_ne_H:∀ e∈({ce0,ce1,ce2,ce3,sp0,sp1,sp2,sp3}:Finset G.edgeSet),e∉E_H:=by
    intro e he hH;have hnoC:=(mem_filter.mp hH).2;simp only [mem_insert,mem_singleton] at he;rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    . exact hnoC v0 hv0C (Sym2.mem_mk_left _ _)
    . exact hnoC v1 hv1C (Sym2.mem_mk_left _ _)
    . exact hnoC v2 hv2C (Sym2.mem_mk_left _ _)
    . exact hnoC v3 hv3C (Sym2.mem_mk_left _ _)
    . exact hnoC v0 hv0C (Sym2.mem_mk_left _ _)
    . exact hnoC v1 hv1C (Sym2.mem_mk_left _ _)
    . exact hnoC v2 hv2C (Sym2.mem_mk_left _ _)
    . exact hnoC v3 hv3C (Sym2.mem_mk_left _ _)
  have h_part:∀ e:G.edgeSet,
      e=ce0\/e=ce1\/e=ce2\/e=ce3 \/
      e=sp0\/e=sp1\/e=sp2\/e=sp3\/e∈E_H:=by
    intro e;by_cases hH:e∈E_H
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hH)))))))
    . have hexC:∃ v∈C,v∈(e:Sym2 V):=by
        by_contra hall
        push Not at hall;exact hH (mem_filter.mpr ⟨mem_univ e,hall⟩)
      obtain ⟨v,hvC,hve⟩:=hexC;obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp hve;have hvw:G.Adj v w:=by have h2:=e.2;rw [hw] at h2;exact h2
      have q56:∀ (va vb vc ua:V) (e1 e2 e3:G.edgeSet),
          (e1:Sym2 V)=s(va,vb)->(e2:Sym2 V)=s(vc,va)->(e3:Sym2 V)=s(va,ua) ->
          (∀ z∈C,G.Adj va z->z=vb\/z=vc) ->
          (∀ z,G.Adj va z->z∉C->z=ua) ->
          v=va->e=e1\/e=e2\/e=e3:=by
        intro va vb vc ua e1 e2 e3 he1' he2' he3' hCnb' huniq' hv_eq;subst hv_eq;by_cases hwC:w∈C
        . rcases hCnb' w hwC hvw with rfl|rfl
          . exact Or.inl (Subtype.ext (hw.trans he1'.symm))
          . exact Or.inr (Or.inl (Subtype.ext (hw.trans (Sym2.eq_swap.trans he2'.symm))))
        . rw [huniq' w hvw hwC] at hw
          exact Or.inr (Or.inr (Subtype.ext (hw.trans he3'.symm)))
      simp only [C,mem_insert,mem_singleton] at hvC;rcases hvC with hv|hv|hv|hv
      . rcases q56 v0 v1 v3 u0 ce0 ce3 sp0 rfl rfl rfl (fun z hz had=>by
          simp only [C,mem_insert,mem_singleton] at hz;rcases hz with h|h|h|h
          . rw [h] at had;exact absurd had (G.loopless.irrefl v0)
          . exact Or.inl h
          . rw [h] at had;exact absurd had h_n02
          . exact Or.inr h) q11 hv with h|h|h
        . exact Or.inl h
        . exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      . rcases q56 v1 v2 v0 u1 ce1 ce0 sp1 rfl rfl rfl (fun z hz had=>by
          simp only [C,mem_insert,mem_singleton] at hz;rcases hz with h|h|h|h
          . exact Or.inr h
          . rw [h] at had;exact absurd had (G.loopless.irrefl v1)
          . exact Or.inl h
          . rw [h] at had;exact absurd had h_n13) q12 hv with h|h|h
        . exact Or.inr (Or.inl h)
        . exact Or.inl h
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      . rcases q56 v2 v3 v1 u2 ce2 ce1 sp2 rfl rfl rfl (fun z hz had=>by
          simp only [C,mem_insert,mem_singleton] at hz;rcases hz with h|h|h|h
          . rw [h] at had;exact absurd had.symm h_n02
          . exact Or.inr h
          . rw [h] at had;exact absurd had (G.loopless.irrefl v2)
          . exact Or.inl h) q13 hv with h|h|h
        . exact Or.inr (Or.inr (Or.inl h))
        . exact Or.inr (Or.inl h)
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      . rcases q56 v3 v0 v2 u3 ce3 ce2 sp3 rfl rfl rfl (fun z hz had=>by
          simp only [C,mem_insert,mem_singleton] at hz;rcases hz with h|h|h|h
          . exact Or.inl h
          . rw [h] at had;exact absurd had.symm h_n13
          . exact Or.inr h
          . rw [h] at had;exact absurd had (G.loopless.irrefl v3)) q18 hv with h|h|h
        . exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        . exact Or.inr (Or.inr (Or.inl h))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  let c:G.edgeSet->Fin 10:=fun e =>
    if e=ce0 then e0
    else if e=ce1 then e1
    else if e=ce2 then e2
    else if e=ce3 then e3
    else if e=sp0 then s0
    else if e=sp1 then s1
    else if e=sp2 then s2
    else if e=sp3 then s3
    else c_out e
  have sym2_ne:∀ {a b p q:V},(a≠p\/b≠q)->(a≠q\/b≠p) ->
      (s(a,b):Sym2 V)≠s(p,q):=fun h1 h2 heq=>by
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    . rcases h1 with h|h<;>exact h rfl
    . rcases h2 with h|h<;>exact h rfl
  have ce_ne_sp:∀ (a b v u:V),a∈C->b∈C->u∉C->(s(a,b):Sym2 V)≠s(v,u) :=
    fun a b v u haC hbC huC heq=>by
      have hu_in:u∈(s(a,b):Sym2 V):=heq▸Sym2.mem_mk_right v u;rcases Sym2.mem_iff.mp hu_in with rfl|rfl
      . exact huC haC
      . exact huC hbC
  have sp_ne_sp:∀ (va vb ua ub:V),va∈C->vb∈C->va≠vb->ua∉C->ub∉C ->
      (s(va,ua):Sym2 V)≠s(vb,ub):=fun va vb ua ub hvaC hvbC hne huaC hubC heq=>by
    rcases Sym2.eq_iff.mp heq with ⟨h1,_⟩|⟨h1,_⟩
    . exact hne h1
    . exact hubC (h1▸hvaC)
  have q3:c ce0=e0:=by simp [c]
  have q4:c ce1=e1:=by
    have h10:ce1≠ce0:=fun h=>sym2_ne (Or.inl h01_ne.symm) (Or.inr h02.symm) (congrArg Subtype.val h)
    simp [c,h10]
  have q5:c ce2=e2:=by
    have h20:ce2≠ce0:=fun h=>sym2_ne (Or.inl h02.symm) (Or.inl h12_ne.symm) (congrArg Subtype.val h)
    have h21:ce2≠ce1:=fun h=>sym2_ne (Or.inl h12_ne.symm) (Or.inr h13.symm) (congrArg Subtype.val h)
    simp [c,h20,h21]
  have q6:c ce3=e3:=by
    have h30':ce3≠ce0:=fun h=>sym2_ne (Or.inl h30_ne) (Or.inl h13.symm) (congrArg Subtype.val h)
    have h31:ce3≠ce1:=fun h=>sym2_ne (Or.inl h13.symm) (Or.inr h01_ne) (congrArg Subtype.val h)
    have h32:ce3≠ce2:=fun h=>sym2_ne (Or.inl h23_ne.symm) (Or.inr h02) (congrArg Subtype.val h)
    simp [c,h30',h31,h32]
  have q7:c sp0=s0:=by
    have h0:sp0≠ce0:=fun h=>ce_ne_sp v0 v1 v0 u0 hv0C hv1C hu0C (congrArg Subtype.val h).symm
    have h1:sp0≠ce1:=fun h=>ce_ne_sp v1 v2 v0 u0 hv1C hv2C hu0C (congrArg Subtype.val h).symm
    have h2:sp0≠ce2:=fun h=>ce_ne_sp v2 v3 v0 u0 hv2C hv3C hu0C (congrArg Subtype.val h).symm
    have h3:sp0≠ce3:=fun h=>ce_ne_sp v3 v0 v0 u0 hv3C hv0C hu0C (congrArg Subtype.val h).symm
    simp [c,h0,h1,h2,h3]
  have q8:c sp1=s1:=by
    have h0:sp1≠ce0:=fun h=>ce_ne_sp v0 v1 v1 u1 hv0C hv1C hu1C (congrArg Subtype.val h).symm
    have h1:sp1≠ce1:=fun h=>ce_ne_sp v1 v2 v1 u1 hv1C hv2C hu1C (congrArg Subtype.val h).symm
    have h2:sp1≠ce2:=fun h=>ce_ne_sp v2 v3 v1 u1 hv2C hv3C hu1C (congrArg Subtype.val h).symm
    have h3:sp1≠ce3:=fun h=>ce_ne_sp v3 v0 v1 u1 hv3C hv0C hu1C (congrArg Subtype.val h).symm
    have h4:sp1≠sp0:=fun h=>sp_ne_sp v1 v0 u1 u0 hv1C hv0C h01_ne.symm hu1C hu0C (congrArg Subtype.val h)
    simp [c,h0,h1,h2,h3,h4]
  have q9:c sp2=s2:=by
    have h0:sp2≠ce0:=fun h=>ce_ne_sp v0 v1 v2 u2 hv0C hv1C hu2C (congrArg Subtype.val h).symm
    have h1:sp2≠ce1:=fun h=>ce_ne_sp v1 v2 v2 u2 hv1C hv2C hu2C (congrArg Subtype.val h).symm
    have h2:sp2≠ce2:=fun h=>ce_ne_sp v2 v3 v2 u2 hv2C hv3C hu2C (congrArg Subtype.val h).symm
    have h3:sp2≠ce3:=fun h=>ce_ne_sp v3 v0 v2 u2 hv3C hv0C hu2C (congrArg Subtype.val h).symm
    have h4:sp2≠sp0:=fun h=>sp_ne_sp v2 v0 u2 u0 hv2C hv0C h02.symm hu2C hu0C (congrArg Subtype.val h)
    have h5:sp2≠sp1:=fun h=>sp_ne_sp v2 v1 u2 u1 hv2C hv1C h12_ne.symm hu2C hu1C (congrArg Subtype.val h)
    simp [c,h0,h1,h2,h3,h4,h5]
  have q10:c sp3=s3:=by
    have h0:sp3≠ce0:=fun h=>ce_ne_sp v0 v1 v3 u3 hv0C hv1C hu3C (congrArg Subtype.val h).symm
    have h1:sp3≠ce1:=fun h=>ce_ne_sp v1 v2 v3 u3 hv1C hv2C hu3C (congrArg Subtype.val h).symm
    have h2:sp3≠ce2:=fun h=>ce_ne_sp v2 v3 v3 u3 hv2C hv3C hu3C (congrArg Subtype.val h).symm
    have h3:sp3≠ce3:=fun h=>ce_ne_sp v3 v0 v3 u3 hv3C hv0C hu3C (congrArg Subtype.val h).symm
    have h4:sp3≠sp0:=fun h=>sp_ne_sp v3 v0 u3 u0 hv3C hv0C h30_ne hu3C hu0C (congrArg Subtype.val h)
    have h5:sp3≠sp1:=fun h=>sp_ne_sp v3 v1 u3 u1 hv3C hv1C h13.symm hu3C hu1C (congrArg Subtype.val h)
    have h6:sp3≠sp2:=fun h=>sp_ne_sp v3 v2 u3 u2 hv3C hv2C h23_ne.symm hu3C hu2C (congrArg Subtype.val h)
    simp [c,h0,h1,h2,h3,h4,h5,h6]
  have hH_val:∀ f:G.edgeSet,f∈E_H->c f=c_out f:=by
    intro f hfH;have hn:∀ g∈({ce0,ce1,ce2,ce3,sp0,sp1,sp2,sp3}:Finset G.edgeSet),f≠g :=
      fun g hg heq=>h8_ne_H g hg (heq▸hfH)
    have h0:f≠ce0:=hn ce0 (by simp)
    have h1:f≠ce1:=hn ce1 (by simp)
    have h2:f≠ce2:=hn ce2 (by simp)
    have h3:f≠ce3:=hn ce3 (by simp)
    have h4:f≠sp0:=hn sp0 (by simp)
    have h5:f≠sp1:=hn sp1 (by simp)
    have h6:f≠sp2:=hn sp2 (by simp)
    have h7:f≠sp3:=hn sp3 (by simp)
    simp [c,h0,h1,h2,h3,h4,h5,h6,h7]
  have ce_vs_H:∀ (va vb ua ub:V) (hvaC:va∈C) (hvbC:vb∈C) (hvab:G.Adj va vb)
      (huniqa:∀ w,G.Adj va w->w∉C->w=ua)
      (huniqb:∀ w,G.Adj vb w->w∉C->w=ub)
      (col:Fin 10),
      col∈univ \ ((E_inc ua).image c_out∪(E_inc ub).image c_out) ->
      ∀ f:G.edgeSet,f∈E_H->col=c_out f ->
      ∀ x∈(s(va,vb):Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro va vb ua ub hvaC hvbC _ huniqa huniqb col hcol f hfH hcq x hx y hy;have hyC:y∉C:=fun h=>(mem_filter.mp hfH).2 y h hy
    have q37:col∉(E_inc ua).image c_out∪(E_inc ub).image c_out:=(mem_sdiff.mp hcol).2;rcases Sym2.mem_iff.mp hx with rfl|rfl
    . refine ⟨fun h=>hyC (h▸hvaC),fun had=>q37 (mem_union_left _ ?_)⟩
      rw [huniqa y had hyC] at hy;exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,hy⟩,hcq.symm⟩
    . refine ⟨fun h=>hyC (h▸hvbC),fun had=>q37 (mem_union_right _ ?_)⟩
      rw [huniqb y had hyC] at hy;exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,hy⟩,hcq.symm⟩
  have sp_vs_H:∀ (sp:G.edgeSet) (col:Fin 10),
      col∈univ \ (E_conf sp).image c_out ->
      ∀ f:G.edgeSet,f∈E_H->col=c_out f ->
      ∀ x∈(sp:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro sp col hcol f hfH hcq x hx y hy;have hnt:col∉(E_conf sp).image c_out:=(mem_sdiff.mp hcol).2;refine ⟨fun h=>hnt (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,x,hx,y,hy,Or.inl h⟩,hcq.symm⟩),
            fun h=>hnt (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,x,hx,y,hy,Or.inr h⟩,hcq.symm⟩)⟩
  have hES_ne:∀ (ec sc:Fin 10),
      ec∈({e0,e1,e2,e3}:Finset (Fin 10)) ->
      sc∈({s0,s1,s2,s3}:Finset (Fin 10))->ec≠sc:=by
    intro ec sc hec hsc heq;subst heq;have hmem:ec∈({e0,e1,e2,e3}:Finset (Fin 10))∩{s0,s1,s2,s3} :=
      mem_inter.mpr ⟨hec,hsc⟩
    rw [q130] at hmem;exact Finset.notMem_empty ec hmem
  have opp_sp_no_conf:∀ (va vb ua ub:V) (hvaC:va∈C) (hvbC:vb∈C)
      (huaC:ua∉C) (hubC:ub∉C) (hvab_ne:va≠vb) (q94:¬ G.Adj va vb)
      (huniqa:∀ w,G.Adj va w->w∉C->w=ua)
      (huniqb:∀ w,G.Adj vb w->w∉C->w=ub),
      ¬ (ua=ub\/G.Adj ua ub) ->
      ∀ x∈(s(va,ua):Sym2 V),∀ y∈(s(vb,ub):Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro va vb ua ub hvaC hvbC huaC hubC hvab_ne q94 huniqa huniqb hnt x hx y hy;rcases Sym2.mem_iff.mp hx with hx1|hx2<;>rcases Sym2.mem_iff.mp hy with hy1|hy2
    . subst x;subst y;exact ⟨hvab_ne,q94⟩
    . subst x;subst y;exact ⟨fun h=>hubC (h▸hvaC),fun had=>hnt (Or.inl (huniqa ub had hubC).symm)⟩
    . subst x;subst y;exact ⟨fun h=>huaC (h▸hvbC),fun had=>hnt (Or.inl (huniqb ua had.symm huaC))⟩
    . subst x;subst y;exact ⟨fun h=>hnt (Or.inl h),fun had=>hnt (Or.inr had)⟩
  have flip:∀ {e f:G.edgeSet},
      (∀ x∈(f:Sym2 V),∀ y∈(e:Sym2 V),x≠y/\¬ G.Adj x y) ->
      (∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y) :=
    fun h x hx y hy=>⟨(h y hy x hx).1.symm,fun had=>(h y hy x hx).2 had.symm⟩
  refine ⟨c,fun e f hne hcq=>?_⟩
  rcases h_part e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|heH <;> rcases h_part f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hfH
  . exact absurd rfl hne
  . rw [q3,q4] at hcq;exact absurd hcq h_e01
  . rw [q3,q5] at hcq;exact absurd hcq h_e02
  . rw [q3,q6] at hcq;exact absurd hcq h_e03
  . rw [q3,q7] at hcq;exact absurd hcq (hES_ne e0 s0 (by simp) (by simp))
  . rw [q3,q8] at hcq;exact absurd hcq (hES_ne e0 s1 (by simp) (by simp))
  . rw [q3,q9] at hcq;exact absurd hcq (hES_ne e0 s2 (by simp) (by simp))
  . rw [q3,q10] at hcq;exact absurd hcq (hES_ne e0 s3 (by simp) (by simp))
  . rw [q3,hH_val f hfH] at hcq;exact ce_vs_H v0 v1 u0 u1 hv0C hv1C h01 q11 q12 e0 he0 f hfH hcq
  . rw [q4,q3] at hcq;exact absurd hcq.symm h_e01
  . exact absurd rfl hne
  . rw [q4,q5] at hcq;exact absurd hcq h_e12
  . rw [q4,q6] at hcq;exact absurd hcq h_e13
  . rw [q4,q7] at hcq;exact absurd hcq (hES_ne e1 s0 (by simp) (by simp))
  . rw [q4,q8] at hcq;exact absurd hcq (hES_ne e1 s1 (by simp) (by simp))
  . rw [q4,q9] at hcq;exact absurd hcq (hES_ne e1 s2 (by simp) (by simp))
  . rw [q4,q10] at hcq;exact absurd hcq (hES_ne e1 s3 (by simp) (by simp))
  . rw [q4,hH_val f hfH] at hcq;exact ce_vs_H v1 v2 u1 u2 hv1C hv2C h12 q12 q13 e1 he1 f hfH hcq
  . rw [q5,q3] at hcq;exact absurd hcq.symm h_e02
  . rw [q5,q4] at hcq;exact absurd hcq.symm h_e12
  . exact absurd rfl hne
  . rw [q5,q6] at hcq;exact absurd hcq h_e23
  . rw [q5,q7] at hcq;exact absurd hcq (hES_ne e2 s0 (by simp) (by simp))
  . rw [q5,q8] at hcq;exact absurd hcq (hES_ne e2 s1 (by simp) (by simp))
  . rw [q5,q9] at hcq;exact absurd hcq (hES_ne e2 s2 (by simp) (by simp))
  . rw [q5,q10] at hcq;exact absurd hcq (hES_ne e2 s3 (by simp) (by simp))
  . rw [q5,hH_val f hfH] at hcq;exact ce_vs_H v2 v3 u2 u3 hv2C hv3C h23 q13 q18 e2 he2 f hfH hcq
  . rw [q6,q3] at hcq;exact absurd hcq.symm h_e03
  . rw [q6,q4] at hcq;exact absurd hcq.symm h_e13
  . rw [q6,q5] at hcq;exact absurd hcq.symm h_e23
  . exact absurd rfl hne
  . rw [q6,q7] at hcq;exact absurd hcq (hES_ne e3 s0 (by simp) (by simp))
  . rw [q6,q8] at hcq;exact absurd hcq (hES_ne e3 s1 (by simp) (by simp))
  . rw [q6,q9] at hcq;exact absurd hcq (hES_ne e3 s2 (by simp) (by simp))
  . rw [q6,q10] at hcq;exact absurd hcq (hES_ne e3 s3 (by simp) (by simp))
  . rw [q6,hH_val f hfH] at hcq;exact ce_vs_H v3 v0 u3 u0 hv3C hv0C h30 q18 q11 e3 he3 f hfH hcq
  . rw [q7,q3] at hcq;exact absurd hcq.symm (hES_ne e0 s0 (by simp) (by simp))
  . rw [q7,q4] at hcq;exact absurd hcq.symm (hES_ne e1 s0 (by simp) (by simp))
  . rw [q7,q5] at hcq;exact absurd hcq.symm (hES_ne e2 s0 (by simp) (by simp))
  . rw [q7,q6] at hcq;exact absurd hcq.symm (hES_ne e3 s0 (by simp) (by simp))
  . exact absurd rfl hne
  . rw [q7,q8] at hcq;exact absurd hcq h_s01
  . rw [q7,q9] at hcq
    exact opp_sp_no_conf v0 v2 u0 u2 hv0C hv2C hu0C hu2C h02 h_n02 q11 q13 (fun h=>h_s02 h hcq)
  . rw [q7,q10] at hcq;exact absurd hcq.symm h_s30
  . rw [q7,hH_val f hfH] at hcq;exact sp_vs_H sp0 s0 hs0 f hfH hcq
  . rw [q8,q3] at hcq;exact absurd hcq.symm (hES_ne e0 s1 (by simp) (by simp))
  . rw [q8,q4] at hcq;exact absurd hcq.symm (hES_ne e1 s1 (by simp) (by simp))
  . rw [q8,q5] at hcq;exact absurd hcq.symm (hES_ne e2 s1 (by simp) (by simp))
  . rw [q8,q6] at hcq;exact absurd hcq.symm (hES_ne e3 s1 (by simp) (by simp))
  . rw [q8,q7] at hcq;exact absurd hcq.symm h_s01
  . exact absurd rfl hne
  . rw [q8,q9] at hcq;exact absurd hcq h_s12
  . rw [q8,q10] at hcq
    exact opp_sp_no_conf v1 v3 u1 u3 hv1C hv3C hu1C hu3C h13 h_n13 q12 q18 (fun h=>h_s13 h hcq)
  . rw [q8,hH_val f hfH] at hcq;exact sp_vs_H sp1 s1 hs1 f hfH hcq
  . rw [q9,q3] at hcq;exact absurd hcq.symm (hES_ne e0 s2 (by simp) (by simp))
  . rw [q9,q4] at hcq;exact absurd hcq.symm (hES_ne e1 s2 (by simp) (by simp))
  . rw [q9,q5] at hcq;exact absurd hcq.symm (hES_ne e2 s2 (by simp) (by simp))
  . rw [q9,q6] at hcq;exact absurd hcq.symm (hES_ne e3 s2 (by simp) (by simp))
  . rw [q9,q7] at hcq
    exact flip (opp_sp_no_conf v0 v2 u0 u2 hv0C hv2C hu0C hu2C h02 h_n02 q11 q13 (fun h=>h_s02 h hcq.symm))
  . rw [q9,q8] at hcq;exact absurd hcq.symm h_s12
  . exact absurd rfl hne
  . rw [q9,q10] at hcq;exact absurd hcq h_s23
  . rw [q9,hH_val f hfH] at hcq;exact sp_vs_H sp2 s2 hs2 f hfH hcq
  . rw [q10,q3] at hcq;exact absurd hcq.symm (hES_ne e0 s3 (by simp) (by simp))
  . rw [q10,q4] at hcq;exact absurd hcq.symm (hES_ne e1 s3 (by simp) (by simp))
  . rw [q10,q5] at hcq;exact absurd hcq.symm (hES_ne e2 s3 (by simp) (by simp))
  . rw [q10,q6] at hcq;exact absurd hcq.symm (hES_ne e3 s3 (by simp) (by simp))
  . rw [q10,q7] at hcq;exact absurd hcq h_s30
  . rw [q10,q8] at hcq
    exact flip (opp_sp_no_conf v1 v3 u1 u3 hv1C hv3C hu1C hu3C h13 h_n13 q12 q18 (fun h=>h_s13 h hcq.symm))
  . rw [q10,q9] at hcq;exact absurd hcq.symm h_s23
  . exact absurd rfl hne
  . rw [q10,hH_val f hfH] at hcq;exact sp_vs_H sp3 s3 hs3 f hfH hcq
  . rw [hH_val e heH,q3] at hcq;exact flip (ce_vs_H v0 v1 u0 u1 hv0C hv1C h01 q11 q12 e0 he0 e heH hcq.symm)
  . rw [hH_val e heH,q4] at hcq;exact flip (ce_vs_H v1 v2 u1 u2 hv1C hv2C h12 q12 q13 e1 he1 e heH hcq.symm)
  . rw [hH_val e heH,q5] at hcq;exact flip (ce_vs_H v2 v3 u2 u3 hv2C hv3C h23 q13 q18 e2 he2 e heH hcq.symm)
  . rw [hH_val e heH,q6] at hcq;exact flip (ce_vs_H v3 v0 u3 u0 hv3C hv0C h30 q18 q11 e3 he3 e heH hcq.symm)
  . rw [hH_val e heH,q7] at hcq;exact flip (sp_vs_H sp0 s0 hs0 e heH hcq.symm)
  . rw [hH_val e heH,q8] at hcq;exact flip (sp_vs_H sp1 s1 hs1 e heH hcq.symm)
  . rw [hH_val e heH,q9] at hcq;exact flip (sp_vs_H sp2 s2 hs2 e heH hcq.symm)
  . rw [hH_val e heH,q10] at hcq;exact flip (sp_vs_H sp3 s3 hs3 e heH hcq.symm)
  . rw [hH_val e heH,hH_val f hfH] at hcq;exact hcOS e f heH hfH hne hcq
def Q3:SimpleGraph (Fin 8) where
  Adj u v:=(u.val ^^^ v.val=1)\/(u.val ^^^ v.val=2)\/(u.val ^^^ v.val=4)
  symm:=⟨fun u v h=>by rw [Nat.xor_comm];exact h⟩
  loopless:=⟨fun u h=>by fin_cases u<;>simp at h⟩
instance:DecidableRel Q3.Adj:=fun u v=>by unfold Q3;infer_instance
end C4G
end BlockC4
namespace BlockC5
open Finset
namespace C5G
open SimpleGraph Finset
private lemma fin5_exists_step2_bridge {J:Finset (Fin 5)}
    (hJ:J.Nonempty) (hI:(univ \ J).Nonempty) :
    ∃ j0∈J,∃ i0∈univ \ J,i0=j0+2\/j0=i0+2:=by
  by_contra hall
  push Not at hall;have hclosed:∀ x:Fin 5,x∈J->x+2∈J:=by
    intro x hx;by_contra hx2
    exact (hall x hx (x+2) (mem_sdiff.mpr ⟨mem_univ _,hx2⟩)).1 rfl
  obtain ⟨j,hj⟩:=hJ;have h1:j+2∈J:=hclosed j hj;have h2:j+2+2∈J:=hclosed _ h1;have h3:j+2+2+2∈J:=hclosed _ h2;have h4:j+2+2+2+2∈J:=hclosed _ h3;obtain ⟨i,hi⟩:=hI;have hi_not:i∉J:=(mem_sdiff.mp hi).2;have hcases:i=j\/i=j+2\/i=j+2+2\/i=j+2+2+2\/i=j+2+2+2+2:=by
    fin_cases j<;>fin_cases i<;>decide
  rcases hcases with rfl|rfl|rfl|rfl|rfl
  . exact hi_not hj
  . exact hi_not h1
  . exact hi_not h2
  . exact hi_not h3
  . exact hi_not h4
private lemma fin5_add2_inj:Function.Injective (fun i:Fin 5=>i+2):=by
  intro a b h;fin_cases a<;>fin_cases b<;>first|rfl|(exfalso;revert h;decide)
private lemma card_sdiff_ge_sub {α:Type*} [DecidableEq α] (A W:Finset α) :
    A.card - W.card<=(A \ W).card:=by
  have h1:=card_sdiff_add_card_inter A W;have h2:(A∩W).card<=W.card:=card_le_card inter_subset_right;omega
theorem fC5
    (Se Sf:Fin 5->Finset (Fin 10))
    (adj_opp:Fin 5->Prop)
    (hSe:∀ i,6<=(Se i).card)
    (hSf:∀ i,4<=(Sf i).card)
    (h_slack:∀ i,adj_opp i->5<=(Sf i).card/\5<=(Sf (i+2)).card) :
    ∃ (ce cf:Fin 5->Fin 10),
      (∀ i,ce i∈Se i)/\(∀ i,cf i∈Sf i) /\
      Function.Injective ce /\
      (∀ i j,ce i=cf j->i=j+2) /\
      (∀ i j,i≠j->cf i=cf j ->
        (j=i+2/\¬ adj_opp i)\/(i=j+2/\¬ adj_opp j)):=by
  classical
  let B:Fin 5->Finset (Fin 10):=fun i=>Sf i∩Se (i+2)
  let HasSDR:Finset (Fin 5)->Prop:=fun J =>
    ∃ α:Fin 5->Fin 10,Set.InjOn α J/\∀ j∈J,α j∈B j
  let validJs:Finset (Finset (Fin 5)):=univ.filter HasSDR;have q131:(∅:Finset (Fin 5))∈validJs:=by
    refine mem_filter.mpr ⟨mem_univ _,fun _=>0,by simp,by simp⟩
  obtain ⟨J,hJ_mem,hJ_max⟩:=Finset.exists_max_image validJs Finset.card ⟨∅,q131⟩;obtain ⟨α,hα_inj,hα_mem⟩:=(mem_filter.mp hJ_mem).2;let w:ℕ:=J.card;let W:Finset (Fin 10):=J.image α;have hW_card:W.card=w:=card_image_of_injOn hα_inj;let I:Finset (Fin 5):=univ \ J;have hI_card:I.card=5 - w:=by
    dsimp [I,w];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have hJw_le:w<=5:=by
    dsimp [w];have:=Finset.card_le_univ J;rwa [Fintype.card_fin] at this
  have q132:∀ i∈I,B i⊆W:=by
    intro i hi x hx;by_contra hxW
    have hiJ:i∉J:=(mem_sdiff.mp hi).2;let J':=insert i J;let α':Fin 5->Fin 10:=fun k=>if k=i then x else α k
    have q133:J'∈validJs:=by
      refine mem_filter.mpr ⟨mem_univ _,α',?_,?_⟩
      . intro a ha b hb hab
        rcases mem_insert.mp ha with rfl|haJ <;> rcases mem_insert.mp hb with rfl|hbJ
        . rfl
        . exfalso
          have hba:b≠a:=fun h=>hiJ (h▸hbJ)
          dsimp only [α'] at hab;rw [if_pos rfl,if_neg hba] at hab;exact hxW (mem_image.mpr ⟨b,hbJ,hab.symm⟩)
        . exfalso
          have hab':a≠b:=fun h=>hiJ (h▸haJ)
          dsimp only [α'] at hab;rw [if_neg hab',if_pos rfl] at hab;exact hxW (mem_image.mpr ⟨a,haJ,hab⟩)
        . have hna:a≠i:=fun h=>hiJ (h▸haJ)
          have hnb:b≠i:=fun h=>hiJ (h▸hbJ)
          dsimp only [α'] at hab;rw [if_neg hna,if_neg hnb] at hab;exact hα_inj haJ hbJ hab
      . intro k hk
        rcases mem_insert.mp hk with rfl|hkJ
        . simp [α',hx]
        . have hki:k≠i:=fun h=>hiJ (h▸hkJ)
          simp only [α',if_neg hki];exact hα_mem k hkJ
    have hle:=hJ_max J' q133;have hcard_gt:J'.card=J.card+1:=card_insert_of_notMem hiJ;omega
  have hdisj_I:∀ i∈I,Disjoint (Sf i \ W) (Se (i+2) \ W):=by
    intro i hi;rw [Finset.disjoint_left];intro x hxf hxe;have hxB:x∈B i:=mem_inter.mpr ⟨(mem_sdiff.mp hxf).1,(mem_sdiff.mp hxe).1⟩;exact (mem_sdiff.mp hxf).2 (q132 i hi hxB)
  have q95:∀ i∈I,10 - 2 * w<=((Sf i \ W)∪(Se (i+2) \ W)).card:=by
    intro i hi;rw [card_union_of_disjoint (hdisj_I i hi)];have h1:4 - w<=(Sf i \ W).card:=by
      have:=card_sdiff_ge_sub (Sf i) W;have:=hSf i;omega
    have h2:6 - w<=(Se (i+2) \ W).card:=by
      have:=card_sdiff_ge_sub (Se (i+2)) W;have:=hSe (i+2);omega
    omega
  by_cases hw5:w=5
  . have hJ_univ:J=univ:=Finset.eq_univ_of_card J (by rw [Fintype.card_fin];exact hw5)
    have hα_inj_all:Function.Injective α:=fun a b h =>
      hα_inj (hJ_univ▸mem_univ a) (hJ_univ▸mem_univ b) h
    refine ⟨fun i=>α (i+3),α,?_,?_,?_,?_,?_⟩
    . intro i
      have hmem:α (i+3)∈Sf (i+3)∩Se (i+3+2):=hα_mem (i+3) (hJ_univ▸mem_univ _);have hidx:i+3+2=i:=by fin_cases i<;>decide
      rw [hidx] at hmem;exact (mem_inter.mp hmem).2
    . intro i
      exact (mem_inter.mp (hα_mem i (hJ_univ▸mem_univ _))).1
    . intro a b hab
      have h3:a+3=b+3:=hα_inj_all hab;fin_cases a<;>fin_cases b<;>first|rfl|(exfalso;revert h3;decide)
    . intro i j heq
      have h3:i+3=j:=hα_inj_all heq;subst h3;fin_cases i<;>decide
    . intro i j hne heq
      exact absurd (hα_inj_all heq) hne
  have hw_lt5:w<5:=by omega
  let ι2:={i:Fin 5 // i∈I} ⊕ {i:Fin 5 // i∈I};let t2:ι2->Finset (Fin 10):=fun x =>
    match x with
   |Sum.inl ⟨i,_⟩=>Sf i \ W
   |Sum.inr ⟨i,_⟩=>Se (i+2) \ W
  by_cases hHall2:∀ s:Finset ι2,s.card<=(s.biUnion t2).card
  ·
    obtain ⟨g,hg_inj,hg_mem⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' t2).mp hHall2;have hg_notW:∀ x:ι2,g x∉W:=fun x=>by
      have hm:=hg_mem x;cases x with
     |inl p=>exact (mem_sdiff.mp hm).2
     |inr p=>exact (mem_sdiff.mp hm).2
    let cf:Fin 5->Fin 10:=fun i =>
      if h:i∈J then α i else g (Sum.inl ⟨i,mem_sdiff.mpr ⟨mem_univ i,h⟩⟩)
    let ce:Fin 5->Fin 10:=fun i =>
      if h:i+3∈J then α (i+3) else g (Sum.inr ⟨i+3,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩)
    have hidx32:∀ i:Fin 5,i+3+2=i:=fun i=>by fin_cases i<;>decide
    have hidx23:∀ i:Fin 5,i+2+3=i:=fun i=>by fin_cases i<;>decide
    refine ⟨ce,cf,?_,?_,?_,?_,?_⟩
    . intro i
      dsimp only [ce];split_ifs with h
      . have hm:=(mem_inter.mp (hα_mem (i+3) h)).2
        rwa [hidx32] at hm
      . have hI3:i+3∈I:=mem_sdiff.mpr ⟨mem_univ _,h⟩
        have hm:=(mem_sdiff.mp (hg_mem (Sum.inr ⟨i+3,hI3⟩))).1;rwa [hidx32] at hm
    . intro i
      dsimp only [cf];split_ifs with h
      . exact (mem_inter.mp (hα_mem i h)).1
      . exact (mem_sdiff.mp (hg_mem (Sum.inl ⟨i,mem_sdiff.mpr ⟨mem_univ i,h⟩⟩))).1
    ·
      intro a b hab;dsimp only [ce] at hab;by_cases ha:a+3∈J<;>by_cases hb:b+3∈J
      . rw [dif_pos ha,dif_pos hb] at hab
        have h3:=hα_inj ha hb hab;have:=congrArg (.+2) h3;rwa [hidx32,hidx32] at this
      . rw [dif_pos ha,dif_neg hb] at hab
        exfalso;exact hg_notW _ (by rw [←hab];exact mem_image.mpr ⟨a+3,ha,rfl⟩)
      . rw [dif_neg ha,dif_pos hb] at hab
        exfalso;exact hg_notW _ (by rw [hab];exact mem_image.mpr ⟨b+3,hb,rfl⟩)
      . rw [dif_neg ha,dif_neg hb] at hab
        have h3:a+3=b+3:=congrArg Subtype.val (Sum.inr.inj (hg_inj hab));have:=congrArg (.+2) h3;rwa [hidx32,hidx32] at this
    ·
      intro i j heq;dsimp only [ce,cf] at heq;by_cases hi:i+3∈J<;>by_cases hj:j∈J
      . rw [dif_pos hi,dif_pos hj] at heq
        have h3:=hα_inj hi hj heq;have:=congrArg (.+2) h3;rwa [hidx32] at this
      . rw [dif_pos hi,dif_neg hj] at heq
        exfalso;exact hg_notW _ (by rw [←heq];exact mem_image.mpr ⟨i+3,hi,rfl⟩)
      . rw [dif_neg hi,dif_pos hj] at heq
        exfalso;exact hg_notW _ (by rw [heq];exact mem_image.mpr ⟨j,hj,rfl⟩)
      . rw [dif_neg hi,dif_neg hj] at heq
        cases hg_inj heq
    ·
      intro i j hne heq;exfalso
      dsimp only [cf] at heq;by_cases hi:i∈J<;>by_cases hj:j∈J
      . rw [dif_pos hi,dif_pos hj] at heq
        exact hne (hα_inj hi hj heq)
      . rw [dif_pos hi,dif_neg hj] at heq
        exact hg_notW _ (by rw [←heq];exact mem_image.mpr ⟨i,hi,rfl⟩)
      . rw [dif_neg hi,dif_pos hj] at heq
        exact hg_notW _ (by rw [heq];exact mem_image.mpr ⟨j,hj,rfl⟩)
      . rw [dif_neg hi,dif_neg hj] at heq
        exact hne (congrArg Subtype.val (Sum.inl.inj (hg_inj heq)))
  push Not at hHall2;obtain ⟨K,hK_viol⟩:=hHall2
  let Kf:Finset (Fin 5):=univ.filter (fun i=>∃ h:i∈I,Sum.inl ⟨i,h⟩∈K)
  let Ke:Finset (Fin 5):=univ.filter (fun i=>∃ h:i∈I,Sum.inr ⟨i,h⟩∈K)
  have hKf_sub:Kf⊆I:=fun i hi=>(mem_filter.mp hi).2.choose
  have hKe_sub:Ke⊆I:=fun i hi=>(mem_filter.mp hi).2.choose
  have hK_card:K.card=Kf.card+Ke.card:=by
    let Kl:=K.filter (fun x=>x.isLeft)
    let Kr:=K.filter (fun x=>!x.isLeft)
    have hsplit:K.card=Kl.card+Kr.card:=by
      have hu:K=Kl∪Kr:=by
        ext x;simp only [Kl,Kr,Finset.mem_union,mem_filter]
        cases x.isLeft<;>simp
      have hd:Disjoint Kl Kr:=by
        rw [Finset.disjoint_left];intro x hx1 hx2;have h1:=(mem_filter.mp hx1).2;have h2:=(mem_filter.mp hx2).2;cases h:x.isLeft<;>simp [h] at h1 h2
      rw [hu,card_union_of_disjoint hd]
    have hKl_eq:Kl.card=Kf.card:=by
      refine card_bij (fun x _=>match x with|Sum.inl p=>p.1|Sum.inr p=>p.1) ?_ ?_ ?_
      . intro x hx
        rcases mem_filter.mp hx with ⟨hxK,hxl⟩;cases x with
       |inl p=>exact mem_filter.mpr ⟨mem_univ _,p.2,hxK⟩
       |inr p=>simp at hxl
      . intro x1 hx1 x2 hx2 heq
        rcases mem_filter.mp hx1 with ⟨_,hl1⟩;rcases mem_filter.mp hx2 with ⟨_,hl2⟩;cases x1 with
       |inl p1 =>
          cases x2 with
         |inl p2=>exact congrArg Sum.inl (Subtype.ext heq)
         |inr _=>simp at hl2
       |inr _=>simp at hl1
      . intro i hi
        obtain ⟨hiI,hiK⟩:=(mem_filter.mp hi).2;exact ⟨Sum.inl ⟨i,hiI⟩,mem_filter.mpr ⟨hiK,rfl⟩,rfl⟩
    have hKr_eq:Kr.card=Ke.card:=by
      refine card_bij (fun x _=>match x with|Sum.inl p=>p.1|Sum.inr p=>p.1) ?_ ?_ ?_
      . intro x hx
        rcases mem_filter.mp hx with ⟨hxK,hxr⟩;cases x with
       |inl p=>simp at hxr
       |inr p=>exact mem_filter.mpr ⟨mem_univ _,p.2,hxK⟩
      . intro x1 hx1 x2 hx2 heq
        rcases mem_filter.mp hx1 with ⟨_,hr1⟩;rcases mem_filter.mp hx2 with ⟨_,hr2⟩;cases x1 with
       |inr p1 =>
          cases x2 with
         |inr p2=>exact congrArg Sum.inr (Subtype.ext heq)
         |inl _=>simp at hr2
       |inl _=>simp at hr1
      . intro i hi
        obtain ⟨hiI,hiK⟩:=(mem_filter.mp hi).2;exact ⟨Sum.inr ⟨i,hiI⟩,mem_filter.mpr ⟨hiK,rfl⟩,rfl⟩
    omega
  have q134:Disjoint Kf Ke:=by
    rw [Finset.disjoint_left];intro i hif hie;obtain ⟨hiI,h1⟩:=(mem_filter.mp hif).2;obtain ⟨_,h2⟩:=(mem_filter.mp hie).2;have hsub:(Sf i \ W)∪(Se (i+2) \ W)⊆K.biUnion t2:=by
      intro x hx;rcases Finset.mem_union.mp hx with hx1|hx2
      . exact mem_biUnion.mpr ⟨Sum.inl ⟨i,hiI⟩,h1,hx1⟩
      . exact mem_biUnion.mpr ⟨Sum.inr ⟨i,hiI⟩,h2,hx2⟩
    have h10:10 - 2 * w<=(K.biUnion t2).card:=(q95 i hiI).trans (card_le_card hsub);have hKle:K.card<=10 - 2 * w:=by
      have:=card_le_card hKf_sub
      have:=card_le_card hKe_sub
      omega
    omega
  have hK_le_I:K.card<=5 - w:=by
    have hsub:Kf∪Ke⊆I:=union_subset hKf_sub hKe_sub;have:=card_le_card hsub
    rw [card_union_of_disjoint q134] at this;omega
  have q135:Ke=∅:=by
    by_contra hne
    obtain ⟨i,hie⟩:=nonempty_iff_ne_empty.mpr hne;obtain ⟨hiI,h2⟩:=(mem_filter.mp hie).2;have hsub:Se (i+2) \ W⊆K.biUnion t2:=fun x hx =>
      mem_biUnion.mpr ⟨Sum.inr ⟨i,hiI⟩,h2,hx⟩
    have h6:6 - w<=(K.biUnion t2).card:=by
      have:=card_sdiff_ge_sub (Se (i+2)) W;have:=hSe (i+2)
      have:=card_le_card hsub;omega
    omega
  have hKf_card_eq:Kf.card=K.card:=by rw [hK_card,q135,Finset.card_empty,add_zero]
  have q136:Kf.Nonempty:=card_pos.mp (by omega)
  obtain ⟨i_rep,hi_rep⟩:=q136;have hi_rep_I:i_rep∈I:=hKf_sub hi_rep;have hU_ge:4 - w<=(K.biUnion t2).card:=by
    obtain ⟨hiI,h1⟩:=(mem_filter.mp hi_rep).2;have hsub:Sf i_rep \ W⊆K.biUnion t2:=fun x hx =>
      mem_biUnion.mpr ⟨Sum.inl ⟨i_rep,hiI⟩,h1,hx⟩
    have:=card_sdiff_ge_sub (Sf i_rep) W;have:=hSf i_rep
    have:=card_le_card hsub;omega
  have q137:Kf=I:=eq_of_subset_of_card_le hKf_sub (by omega)
  have hU_eq:(K.biUnion t2).card=4 - w:=by omega
  let D:Finset (Fin 10):=K.biUnion t2;have hD_card:D.card=4 - w:=hU_eq;have q38:∀ i∈I,Sf i \ W=D/\(Sf i).card=4/\W⊆Sf i:=by
    intro i hiI;have hiKf:i∈Kf:=q137▸hiI;obtain ⟨_,h1⟩:=(mem_filter.mp hiKf).2;have hsub:Sf i \ W⊆D:=fun x hx=>mem_biUnion.mpr ⟨Sum.inl ⟨i,hiI⟩,h1,hx⟩
    have hge:4 - w<=(Sf i \ W).card:=by
      have:=card_sdiff_ge_sub (Sf i) W;have:=hSf i;omega
    have heq_D:Sf i \ W=D:=eq_of_subset_of_card_le hsub (by omega)
    have hcard_D:(Sf i \ W).card=4 - w:=by rw [heq_D,hD_card]
    have h_inter:=card_sdiff_add_card_inter (Sf i) W;have h_leW:(Sf i∩W).card<=w:=(card_le_card inter_subset_right).trans (by omega)
    have h4:(Sf i).card=4:=by have:=hSf i;omega
    have hWsub:W⊆Sf i:=by
      have heq_int:Sf i∩W=W:=eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [←heq_int];exact inter_subset_left
    exact ⟨heq_D,h4,hWsub⟩
  have q64:∀ i∈I,¬ adj_opp i/\¬ adj_opp (i+3):=by
    intro i hiI;have h4:=(q38 i hiI).2.1;refine ⟨fun h=>by have:=(h_slack i h).1;omega,fun h=>?_⟩
    have h5:=(h_slack (i+3) h).2;have hidx:i+3+2=i:=by fin_cases i<;>decide
    rw [hidx] at h5;omega
  by_cases hw0:w=0
  . have hI_univ:I=univ:=Finset.eq_univ_of_card I (by rw [Fintype.card_fin];omega)
    have q96:W=∅:=Finset.card_eq_zero.mp (by omega)
    have hD4:D.card=4:=by omega
    have q97:∀ i:Fin 5,Sf i=D:=fun i=>by
      have:=(q38 i (hI_univ▸mem_univ i)).1
      rwa [q96,Finset.sdiff_empty] at this
    have q138:∀ i:Fin 5,Se i=univ \ D:=by
      intro i;have hi3:i+3∈I:=hI_univ▸mem_univ _;have hidx:i+3+2=i:=by fin_cases i<;>decide
      have hdisj:=hdisj_I (i+3) hi3;rw [hidx,q96,Finset.sdiff_empty,Finset.sdiff_empty,q97] at hdisj;have hsub:Se i⊆univ \ D:=fun x hx =>
        mem_sdiff.mpr ⟨mem_univ x,fun hxD=>disjoint_left.mp hdisj hxD hx⟩
      have hcompl_card:(univ \ D).card=6:=by
        rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
      exact eq_of_subset_of_card_le hsub (by have:=hSe i;omega)
    have hD_fin:=Finset.equivFinOfCardEq hD4;let d0:Fin 10:=(hD_fin.symm ⟨0,by omega⟩).1
    let d1:Fin 10:=(hD_fin.symm ⟨1,by omega⟩).1
    let d2:Fin 10:=(hD_fin.symm ⟨2,by omega⟩).1
    have hd0:d0∈D:=(hD_fin.symm ⟨0,by omega⟩).2
    have hd1:d1∈D:=(hD_fin.symm ⟨1,by omega⟩).2
    have hd2:d2∈D:=(hD_fin.symm ⟨2,by omega⟩).2
    have hd01:d0≠d1:=fun h=>by
      have:=hD_fin.symm.injective (Subtype.ext h);simp at this
    have hd02:d0≠d2:=fun h=>by
      have:=hD_fin.symm.injective (Subtype.ext h);simp at this
    have hd12:d1≠d2:=fun h=>by
      have:=hD_fin.symm.injective (Subtype.ext h);simp at this
    have hC6:(univ \ D).card=6:=by
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
    have hC_fin:=Finset.equivFinOfCardEq hC6;let ce:Fin 5->Fin 10:=fun i=>(hC_fin.symm ⟨i.val,by omega⟩).1
    let cf:Fin 5->Fin 10:=fun i=>match i.val with|0=>d0|2=>d0|1=>d1|3=>d1|_=>d2
    refine ⟨ce,cf,?_,?_,?_,?_,?_⟩
    . intro i;rw [q138];exact (hC_fin.symm ⟨i.val,by omega⟩).2
    . intro i;rw [q97];fin_cases i<;>simp [cf,hd0,hd1,hd2]
    . intro a b hab
      have:=hC_fin.symm.injective (Subtype.ext hab)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    . intro i j heq
      exfalso
      have q139:ce i∉D:=(mem_sdiff.mp (hC_fin.symm ⟨i.val,by omega⟩).2).2
      have hcf_D:cf j∈D:=by fin_cases j<;>simp [cf,hd0,hd1,hd2]
      exact q139 (heq▸hcf_D)
    . intro i j hne heq
      have hna:∀ k:Fin 5,¬ adj_opp k:=fun k=>(q64 k (hI_univ▸mem_univ k)).1
      fin_cases i<;>fin_cases j<;>simp only [cf] at heq <;>
      first
     |exact absurd rfl hne
     |exact absurd heq hd01
     |exact absurd heq hd01.symm
     |exact absurd heq hd02
     |exact absurd heq hd02.symm
     |exact absurd heq hd12
     |exact absurd heq hd12.symm
     |exact Or.inl ⟨by decide,hna _⟩
     |exact Or.inr ⟨by decide,hna _⟩
  have hJ_ne:J.Nonempty:=card_pos.mp (by omega)
  have hI_ne:I.Nonempty:=card_pos.mp (by omega)
  obtain ⟨j0,hj0J,i0,hi0I,hstep⟩:=fin5_exists_step2_bridge hJ_ne hI_ne;let ι3:={i:Fin 5 // i∈I.erase i0} ⊕ {i:Fin 5 // i∈insert j0 I};let t3:ι3->Finset (Fin 10):=fun x =>
    match x with
   |Sum.inl ⟨i,_⟩=>Sf i \ W
   |Sum.inr ⟨i,_⟩=>Se (i+2) \ W
  have hHall3:∀ s:Finset ι3,s.card<=(s.biUnion t3).card:=by
    intro s;let Sf_s:=s.filter (fun x=>x.isLeft)
    let Se_s:=s.filter (fun x=>!x.isLeft)
    have hsplit:s.card=Sf_s.card+Se_s.card:=by
      have hu:s=Sf_s∪Se_s:=by
        ext x;simp only [Sf_s,Se_s,Finset.mem_union,mem_filter];cases x.isLeft<;>simp
      have hd:Disjoint Sf_s Se_s:=by
        rw [Finset.disjoint_left];intro x hx1 hx2;have h1:=(mem_filter.mp hx1).2;have h2:=(mem_filter.mp hx2).2;cases h:x.isLeft<;>simp [h] at h1 h2
      rw [hu,card_union_of_disjoint hd]
    have hSf_le:Sf_s.card<=4 - w:=by
      have hcard:Sf_s.card<=(I.erase i0).card:=by
        refine card_le_card_of_injOn (fun x=>match x with|Sum.inl p=>p.1|Sum.inr p=>p.1) ?_ ?_
        . intro x hx;rcases mem_filter.mp hx with ⟨_,hl⟩
          cases x with|inl p=>exact p.2|inr _=>simp at hl
        . intro x1 hx1 x2 hx2 heq
          rcases mem_filter.mp hx1 with ⟨_,hl1⟩;rcases mem_filter.mp hx2 with ⟨_,hl2⟩;cases x1 with
         |inl p1=>cases x2 with|inl p2=>exact congrArg Sum.inl (Subtype.ext heq)|inr _=>simp at hl2
         |inr _=>simp at hl1
      rw [card_erase_of_mem hi0I,hI_card] at hcard;omega
    have hSe_le:Se_s.card<=6 - w:=by
      have hcard:Se_s.card<=(insert j0 I).card:=by
        refine card_le_card_of_injOn (fun x=>match x with|Sum.inl p=>p.1|Sum.inr p=>p.1) ?_ ?_
        . intro x hx;rcases mem_filter.mp hx with ⟨_,hr⟩
          cases x with|inr p=>exact p.2|inl _=>simp at hr
        . intro x1 hx1 x2 hx2 heq
          rcases mem_filter.mp hx1 with ⟨_,hr1⟩;rcases mem_filter.mp hx2 with ⟨_,hr2⟩;cases x1 with
         |inr p1=>cases x2 with|inr p2=>exact congrArg Sum.inr (Subtype.ext heq)|inl _=>simp at hr2
         |inl _=>simp at hr1
      have q140:j0∉I:=fun h=>(mem_sdiff.mp h).2 hj0J
      rw [card_insert_of_notMem q140,hI_card] at hcard;omega
    by_cases hSe_emp:Se_s=∅
    . rw [hSe_emp,Finset.card_empty,add_zero] at hsplit
      by_cases hSf_emp:Sf_s=∅
      . rw [hSf_emp,Finset.card_empty] at hsplit;omega
      . obtain ⟨x,hx⟩:=nonempty_iff_ne_empty.mpr hSf_emp
        rcases mem_filter.mp hx with ⟨hxs,hxl⟩;cases x with
       |inr _=>simp at hxl
       |inl p =>
          have hsub:Sf p.1 \ W⊆s.biUnion t3:=fun c hc=>mem_biUnion.mpr ⟨Sum.inl p,hxs,hc⟩
          have:=card_sdiff_ge_sub (Sf p.1) W;have:=hSf p.1
          have:=card_le_card hsub;omega
    . by_cases hSf_emp:Sf_s=∅
      . rw [hSf_emp,Finset.card_empty,zero_add] at hsplit
        obtain ⟨x,hx⟩:=nonempty_iff_ne_empty.mpr hSe_emp;rcases mem_filter.mp hx with ⟨hxs,hxr⟩;cases x with
       |inl _=>simp at hxr
       |inr p =>
          have hsub:Se (p.1+2) \ W⊆s.biUnion t3:=fun c hc=>mem_biUnion.mpr ⟨Sum.inr p,hxs,hc⟩
          have:=card_sdiff_ge_sub (Se (p.1+2)) W;have:=hSe (p.1+2)
          have:=card_le_card hsub;omega
      ·
        obtain ⟨xf,hxf⟩:=nonempty_iff_ne_empty.mpr hSf_emp;rcases mem_filter.mp hxf with ⟨hxfs,hxl⟩;cases xf with
       |inr _=>simp at hxl
       |inl pf =>
          have hpfI:pf.1∈I:=(mem_erase.mp pf.2).2;by_cases q65:∃ xe∈Se_s,∃ pe:{i:Fin 5 // i∈insert j0 I},xe=Sum.inr pe/\pe.1∈I
          . obtain ⟨_,hxes,pe,rfl,hpeI⟩:=q65
            have hpes:Sum.inr pe∈s:=(mem_filter.mp hxes).1;have hpf_eq:Sf pf.1 \ W=Sf pe.1 \ W:=by
              rw [(q38 pf.1 hpfI).1,(q38 pe.1 hpeI).1]
            have hsub:(Sf pe.1 \ W)∪(Se (pe.1+2) \ W)⊆s.biUnion t3:=by
              intro c hc;rcases Finset.mem_union.mp hc with hc1|hc2
              . rw [←hpf_eq] at hc1;exact mem_biUnion.mpr ⟨Sum.inl pf,hxfs,hc1⟩
              . exact mem_biUnion.mpr ⟨Sum.inr pe,hpes,hc2⟩
            have h10:=(q95 pe.1 hpeI).trans (card_le_card hsub);omega
          ·
            push Not at q65;obtain ⟨xe,hxe⟩:=nonempty_iff_ne_empty.mpr hSe_emp
            rcases mem_filter.mp hxe with ⟨hxes,hxr⟩;cases xe with
           |inl _=>simp at hxr
           |inr pe =>
              have hSe_le1:Se_s.card<=1:=by
                have hsub1:Se_s⊆{Sum.inr ⟨j0,mem_insert_self j0 I⟩}:=by
                  intro y hy;rcases mem_filter.mp hy with ⟨_,hyr⟩;cases y with
                 |inl _=>simp at hyr
                 |inr py =>
                    have q141:=q65 (Sum.inr py) hy py rfl;have hpy_eq:py.1=j0:=by
                      rcases mem_insert.mp py.2 with h1|h2
                      . exact h1
                      . exact absurd h2 q141
                    exact mem_singleton.mpr (congrArg Sum.inr (Subtype.ext hpy_eq))
                exact (card_le_card hsub1).trans (by rw [card_singleton])
              have hsub:Se (pe.1+2) \ W⊆s.biUnion t3:=fun c hc =>
                mem_biUnion.mpr ⟨Sum.inr pe,hxes,hc⟩
              have:=card_sdiff_ge_sub (Se (pe.1+2)) W;have:=hSe (pe.1+2)
              have:=card_le_card hsub;omega
  obtain ⟨g3,hg3_inj,hg3_mem⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' t3).mp hHall3;have q19:∀ x:ι3,g3 x∉W:=fun x=>by
    have hm:=hg3_mem x;cases x with
   |inl p=>exact (mem_sdiff.mp hm).2
   |inr p=>exact (mem_sdiff.mp hm).2
  have hidx32:∀ i:Fin 5,i+3+2=i:=fun i=>by fin_cases i<;>decide
  have q142:i0∉J:=(mem_sdiff.mp hi0I).2;have hi0_ne_j0:i0≠j0:=fun h=>q142 (h▸hj0J)
  let cf:Fin 5->Fin 10:=fun i =>
    if h:i∈J then α i
    else if hi:i=i0 then α j0
    else g3 (Sum.inl ⟨i,mem_erase.mpr ⟨hi,mem_sdiff.mpr ⟨mem_univ i,h⟩⟩⟩)
  have hce_ins:∀ {k:Fin 5},¬ (k∈J/\k≠j0)->k∈insert j0 I:=by
    intro k hk;by_cases hj:k=j0
    . rw [hj];exact mem_insert_self j0 I
    . exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _,fun hJ'=>hk ⟨hJ',hj⟩⟩)
  let ce:Fin 5->Fin 10:=fun i =>
    if h:i+3∈J/\i+3≠j0 then α (i+3)
    else g3 (Sum.inr ⟨i+3,hce_ins h⟩)
  refine ⟨ce,cf,?_,?_,?_,?_,?_⟩
  ·
    intro i;dsimp only [ce];by_cases h:i+3∈J/\i+3≠j0
    . rw [dif_pos h]
      have hm:=(mem_inter.mp (hα_mem (i+3) h.1)).2;rwa [hidx32] at hm
    . rw [dif_neg h]
      have hm:=(mem_sdiff.mp (hg3_mem (Sum.inr ⟨i+3,hce_ins h⟩))).1;rwa [hidx32] at hm
  ·
    intro i;dsimp only [cf];by_cases h:i∈J
    . rw [dif_pos h];exact (mem_inter.mp (hα_mem i h)).1
    . rw [dif_neg h]
      by_cases hi:i=i0
      . rw [dif_pos hi,hi];exact (q38 i0 hi0I).2.2 (mem_image.mpr ⟨j0,hj0J,rfl⟩)
      . rw [dif_neg hi];exact (mem_sdiff.mp (hg3_mem (Sum.inl ⟨i,_⟩))).1
  ·
    intro a b hab;dsimp only [ce] at hab;by_cases ha:a+3∈J/\a+3≠j0<;>by_cases hb:b+3∈J/\b+3≠j0
    . rw [dif_pos ha,dif_pos hb] at hab
      have h3:=hα_inj ha.1 hb.1 hab;have:=congrArg (.+2) h3;rwa [hidx32,hidx32] at this
    . rw [dif_pos ha,dif_neg hb] at hab
      exfalso;exact q19 _ (by rw [←hab];exact mem_image.mpr ⟨a+3,ha.1,rfl⟩)
    . rw [dif_neg ha,dif_pos hb] at hab
      exfalso;exact q19 _ (by rw [hab];exact mem_image.mpr ⟨b+3,hb.1,rfl⟩)
    . rw [dif_neg ha,dif_neg hb] at hab
      have h3:a+3=b+3:=congrArg Subtype.val (Sum.inr.inj (hg3_inj hab));have:=congrArg (.+2) h3;rwa [hidx32,hidx32] at this
  ·
    intro i j heq;dsimp only [ce,cf] at heq;by_cases hi:i+3∈J/\i+3≠j0
    . rw [dif_pos hi] at heq
      by_cases hj:j∈J
      . rw [dif_pos hj] at heq
        have h3:=hα_inj hi.1 hj heq;have:=congrArg (.+2) h3;rwa [hidx32] at this
      . rw [dif_neg hj] at heq
        by_cases hj0:j=i0
        . rw [dif_pos hj0] at heq
          exfalso;exact hi.2 (hα_inj hi.1 hj0J heq)
        . rw [dif_neg hj0] at heq
          exfalso;exact q19 _ (by rw [←heq];exact mem_image.mpr ⟨i+3,hi.1,rfl⟩)
    . rw [dif_neg hi] at heq
      by_cases hj:j∈J
      . rw [dif_pos hj] at heq
        exfalso;exact q19 _ (by rw [heq];exact mem_image.mpr ⟨j,hj,rfl⟩)
      . rw [dif_neg hj] at heq
        by_cases hj0:j=i0
        . rw [dif_pos hj0] at heq
          exfalso;exact q19 _ (by rw [heq];exact mem_image.mpr ⟨j0,hj0J,rfl⟩)
        . rw [dif_neg hj0] at heq
          cases hg3_inj heq
  ·
    intro i j hne heq;dsimp only [cf] at heq;have q98:(i0=j0+2/\¬ adj_opp j0)\/(j0=i0+2/\¬ adj_opp i0):=by
      rcases hstep with h1|h2
      . left;refine ⟨h1,?_⟩
        have:=(q64 i0 hi0I).2
        have hidx:i0+3=j0:=by rw [h1];fin_cases j0<;>decide
        rwa [hidx] at this
      . right;exact ⟨h2,(q64 i0 hi0I).1⟩
    by_cases hi:i∈J
    . rw [dif_pos hi] at heq
      by_cases hj:j∈J
      . rw [dif_pos hj] at heq;exact absurd (hα_inj hi hj heq) hne
      . rw [dif_neg hj] at heq
        by_cases hj0:j=i0
        . rw [dif_pos hj0] at heq
          have hij0:i=j0:=hα_inj hi hj0J heq;rw [hij0,hj0];exact q98
        . rw [dif_neg hj0] at heq
          exfalso;exact q19 _ (by rw [←heq];exact mem_image.mpr ⟨i,hi,rfl⟩)
    . rw [dif_neg hi] at heq
      by_cases hi0':i=i0
      . rw [dif_pos hi0'] at heq
        by_cases hj:j∈J
        . rw [dif_pos hj] at heq
          have hjj0:j=j0:=hα_inj hj hj0J heq.symm;rw [hi0',hjj0];rcases q98 with h|h
          . exact Or.inr h
          . exact Or.inl h
        . rw [dif_neg hj] at heq
          by_cases hj':j=i0
          . exact absurd (hi0'.trans hj'.symm) hne
          . rw [dif_neg hj'] at heq
            exfalso;exact q19 _ (by rw [←heq];exact mem_image.mpr ⟨j0,hj0J,rfl⟩)
      . rw [dif_neg hi0'] at heq
        by_cases hj:j∈J
        . rw [dif_pos hj] at heq
          exfalso;exact q19 _ (by rw [heq];exact mem_image.mpr ⟨j,hj,rfl⟩)
        . rw [dif_neg hj] at heq
          by_cases hj':j=i0
          . rw [dif_pos hj'] at heq
            exfalso;exact q19 _ (by rw [heq];exact mem_image.mpr ⟨j0,hj0J,rfl⟩)
          . rw [dif_neg hj'] at heq
            exact absurd (congrArg Subtype.val (Sum.inl.inj (hg3_inj heq))) hne
theorem scC5
    {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (hconn:G.Connected)
    (hrg:∀ x:V,G.degree x=3)
    (htri:∀ a b c:V,G.Adj a b->G.Adj b c->¬ G.Adj a c)
    (hc4:∀ a b c d:V,G.Adj a b->G.Adj b c->G.Adj c d->G.Adj d a->a=c\/b=d)
    (v:Fin 5->V)
    (hv_inj:Function.Injective v)
    (hv_adj:∀ i:Fin 5,G.Adj (v i) (v (i+1))) :
    ∃ c:G.edgeSet->Fin 10,BlockC4.C4G.SEC G c:=by
  classical
  let C:Finset V:=univ.image v;have hvC:∀ i:Fin 5,v i∈C:=fun i=>mem_image.mpr ⟨i,mem_univ i,rfl⟩
  have hCNA:∀ i j:Fin 5,G.Adj (v i) (v j)->j=i+1\/j=i+4:=by
    intro i j had;have hcases:j=i\/j=i+1\/j=i+2\/j=i+3\/j=i+4:=by
      fin_cases i<;>fin_cases j<;>decide
    rcases hcases with rfl|rfl|rfl|rfl|rfl
    . exact absurd had (G.loopless.irrefl _)
    . exact Or.inl rfl
    . exact absurd had (htri (v i) (v (i+1)) (v (i+2)) (hv_adj i) (by
        have h:i+1+1=i+2:=by fin_cases i<;>decide
        rw [←h];exact hv_adj (i+1)))
    . have h1:G.Adj (v (i+3)) (v (i+4)):=by
        have h:i+3+1=i+4:=by fin_cases i<;>decide
        rw [←h];exact hv_adj (i+3)
      have h2:G.Adj (v (i+4)) (v i):=by
        have h:i+4+1=i:=by fin_cases i<;>decide
        have h':=hv_adj (i+4);rwa [h] at h'
      exact absurd had.symm (htri (v (i+3)) (v (i+4)) (v i) h1 h2)
    . exact Or.inr rfl
  let VH:={x:V // x∉C};let H:SimpleGraph VH:={
    Adj:=fun a b=>G.Adj a.val b.val
    symm:=⟨fun _ _ h=>h.symm⟩
    loopless:=⟨fun a h=>G.loopless.irrefl a.val h⟩
  }
  have q36:∀ a:VH,H.degree a=((G.neighborFinset a.val) \ C).card:=by
    intro a;rw [←card_neighborFinset_eq_degree];refine card_bij (fun b _=>b.val) ?_ ?_ ?_
    . intro b hb
      rw [mem_neighborFinset] at hb;exact mem_sdiff.mpr ⟨(G.mem_neighborFinset a.val b.val).mpr hb,b.2⟩
    . intro b₁ _ b₂ _ heq;exact Subtype.ext heq
    . intro w hw
      rcases mem_sdiff.mp hw with ⟨hw_nb,hwC⟩;exact ⟨⟨w,hwC⟩,(H.mem_neighborFinset a ⟨w,hwC⟩).mpr ((G.mem_neighborFinset a.val w).mp hw_nb),rfl⟩
  have q63:∀ a:VH,H.degree a<=3:=fun a=>by
    rw [q36];have h1:=card_le_card (sdiff_subset (s:=G.neighborFinset a.val) (t:=C));rw [card_neighborFinset_eq_degree,hrg a.val] at h1;exact h1
  have hHreach:∀ a:VH,∃ w:VH,H.Reachable a w/\H.degree w<=2:=by
    have hwalk:∀ {x y:V} (p:G.Walk x y) (hx:x∉C),y∈C ->
        ∃ w:VH,H.Reachable ⟨x,hx⟩ w/\∃ z∈C,G.Adj w.val z:=by
      intro x y p hx hy;induction p with
     |nil=>exact absurd hy hx
     |@cons x y z hxy q ih =>
        by_cases hyC:y∈C
        . exact ⟨⟨x,hx⟩,SimpleGraph.Reachable.refl _,y,hyC,hxy⟩
        . obtain ⟨w,hreach,z',hz'C,hwz'⟩:=ih hyC hy
          exact ⟨w,SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (G:=H) hxy) hreach,
            z',hz'C,hwz'⟩
    intro a;obtain ⟨p⟩:=hconn a.val (v 0);obtain ⟨w,hreach,z,hzC,hwz⟩:=hwalk p a.2 (hvC 0);refine ⟨w,hreach,?_⟩
    rw [q36];have hsub:(G.neighborFinset w.val) \ C⊆(G.neighborFinset w.val).erase z:=fun t ht=>by
      rcases mem_sdiff.mp ht with ⟨ht1,ht2⟩;exact mem_erase.mpr ⟨fun h=>ht2 (h▸hzC),ht1⟩
    have h1:=card_le_card hsub;rw [card_erase_of_mem ((G.mem_neighborFinset w.val z).mpr hwz),
        card_neighborFinset_eq_degree,hrg w.val] at h1
    omega
  obtain ⟨cH,hcH⟩:=BlockC4.C4G.scR2 H q63 hHreach;let E_H:Finset G.edgeSet:=univ.filter (fun e:G.edgeSet=>∀ z∈C,z∉(e:Sym2 V))
  have lift_H:∀ e∈E_H,∃ eH:H.edgeSet,Sym2.map Subtype.val (eH:Sym2 VH)=(e:Sym2 V):=by
    intro e he;have heC:=(mem_filter.mp he).2;rcases e with ⟨e',he'⟩;induction e' using Sym2.ind with
   |_ a b =>
      exact ⟨⟨s(⟨a,fun h=>heC a h (Sym2.mem_mk_left a b)⟩,
                ⟨b,fun h=>heC b h (Sym2.mem_mk_right a b)⟩),he'⟩,rfl⟩
  let c_out:G.edgeSet->Fin 10:=fun e =>
    if h:∃ eH:H.edgeSet,Sym2.map Subtype.val (eH:Sym2 VH)=(e:Sym2 V) then cH h.choose else 0
  have hcOS:∀ e f:G.edgeSet,e∈E_H->f∈E_H->e≠f->c_out e=c_out f ->
      ∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro e f he hf hne hcq x hx y hy;have hex_e:=lift_H e he;have hex_f:=lift_H f hf;dsimp [c_out] at hcq;rw [dif_pos hex_e,dif_pos hex_f] at hcq;have heH_ne:hex_e.choose≠hex_f.choose:=fun h =>
      hne (Subtype.ext (by rw [←hex_e.choose_spec,←hex_f.choose_spec,h]))
    obtain ⟨xH,hxH,rfl⟩:=Sym2.mem_map.mp (hex_e.choose_spec.symm▸hx);obtain ⟨yH,hyH,rfl⟩:=Sym2.mem_map.mp (hex_f.choose_spec.symm▸hy);have ⟨h1,h2⟩:=hcH hex_e.choose hex_f.choose heH_ne hcq xH hxH yH hyH;exact ⟨fun h=>h1 (Subtype.ext h),h2⟩
  have hex_u:∀ i:Fin 5,∃ u:V,u∉C/\G.Adj (v i) u/\∀ w,G.Adj (v i) w->w∉C->w=u:=by
    intro i;have hprev:G.Adj (v i) (v (i+4)):=by
      have h:i+4+1=i:=by fin_cases i<;>decide
      have:=hv_adj (i+4);rw [h] at this;exact this.symm
    have hne14:v (i+1)≠v (i+4):=fun h=>by
      have:=hv_inj h;revert this;fin_cases i<;>decide
    let R:=((G.neighborFinset (v i)).erase (v (i+1))).erase (v (i+4));have hRcard:R.card=1:=by
      dsimp [R];rw [card_erase_of_mem (mem_erase.mpr ⟨hne14.symm,(G.mem_neighborFinset _ _).mpr hprev⟩),
          card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (hv_adj i)),
          card_neighborFinset_eq_degree,hrg (v i)]
    obtain ⟨u,hReq⟩:=card_eq_one.mp hRcard;have huR:u∈R:=hReq.symm▸mem_singleton_self u;have hu4:u≠v (i+4):=(mem_erase.mp huR).1;have hu1:u≠v (i+1):=(mem_erase.mp (mem_erase.mp huR).2).1;have hvu:G.Adj (v i) u:=(G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp huR).2).2;have huC:u∉C:=fun hu_in=>by
      obtain ⟨j,_,rfl⟩:=mem_image.mp hu_in;rcases hCNA i j hvu with rfl|rfl
      . exact hu1 rfl
      . exact hu4 rfl
    refine ⟨u,huC,hvu,fun w hvw hwC=>?_⟩
    have hwR:w∈R:=mem_erase.mpr ⟨fun h=>hwC (h▸hvC _),
      mem_erase.mpr ⟨fun h=>hwC (h▸hvC _),(G.mem_neighborFinset _ _).mpr hvw⟩⟩
    rw [hReq] at hwR;exact mem_singleton.mp hwR
  let u:Fin 5->V:=fun i=>(hex_u i).choose
  have huC:∀ i,u i∉C:=fun i=>(hex_u i).choose_spec.1
  have hvu:∀ i,G.Adj (v i) (u i):=fun i=>(hex_u i).choose_spec.2.1
  have huUq:∀ i w,G.Adj (v i) w->w∉C->w=u i:=fun i=>(hex_u i).choose_spec.2.2
  have hu_inj:Function.Injective u:=by
    intro i j heq;by_contra hne
    have hcases:j=i+1\/j=i+2\/j=i+3\/j=i+4:=by
      fin_cases i<;>fin_cases j<;>first|exact absurd rfl hne|decide
    rcases hcases with rfl|rfl|rfl|rfl
    . exact htri (v i) (v (i+1)) (u i) (hv_adj i) (heq▸hvu (i+1)) (hvu i)
    . have h12:G.Adj (v (i+1)) (v (i+2)):=by
        have h:i+1+1=i+2:=by fin_cases i<;>decide
        rw [←h];exact hv_adj (i+1)
      rcases hc4 (v i) (v (i+1)) (v (i+2)) (u i) (hv_adj i) h12 (heq▸hvu (i+2)) (hvu i).symm with h1|h2
      . have:=hv_inj h1;revert this;fin_cases i<;>decide
      . exact huC i (h2▸hvC (i+1))
    . have h34:G.Adj (v (i+3)) (v (i+4)):=by
        have h:i+3+1=i+4:=by fin_cases i<;>decide
        rw [←h];exact hv_adj (i+3)
      have h40:G.Adj (v (i+4)) (v i):=by
        have h:i+4+1=i:=by fin_cases i<;>decide
        have h':=hv_adj (i+4);rwa [h] at h'
      rcases hc4 (v (i+3)) (v (i+4)) (v i) (u i) h34 h40 (hvu i) (heq▸hvu (i+3)).symm with h1|h2
      . have:=hv_inj h1;revert this;fin_cases i<;>decide
      . exact huC i (h2▸hvC (i+4))
    . have h40:G.Adj (v (i+4)) (v i):=by
        have h:i+4+1=i:=by fin_cases i<;>decide
        have h':=hv_adj (i+4);rwa [h] at h'
      exact htri (v (i+4)) (v i) (u i) h40 (hvu i) (heq▸hvu (i+4))
  let ce:Fin 5->G.edgeSet:=fun i=>⟨s(v i,v (i+1)),hv_adj i⟩
  let sp:Fin 5->G.edgeSet:=fun i=>⟨s(v i,u i),hvu i⟩
  let E_inc:V->Finset G.edgeSet:=fun x=>E_H.filter (fun f=>x∈(f:Sym2 V))
  have card_E_inc_le:∀ x:V,(E_inc x).card<=((G.neighborFinset x) \ C).card:=by
    intro x;refine card_le_card_of_injOn
      (fun f:G.edgeSet=>if h:∃ w,(f:Sym2 V)=s(x,w) then h.choose else x) ?_ ?_
    . intro f hf
      dsimp only;have hfH:=(mem_filter.mp hf).1;have hex:∃ w,(f:Sym2 V)=s(x,w):=Sym2.mem_iff_exists.mp (mem_filter.mp hf).2;rw [dif_pos hex];let w:=hex.choose;have hw:(f:Sym2 V)=s(x,w):=hex.choose_spec;have had:G.Adj x w:=by have h2:=f.2;rw [hw] at h2;exact h2
      have hwC:w∉C:=fun h=>(mem_filter.mp hfH).2 w h (by rw [hw];exact Sym2.mem_mk_right _ _)
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset x w).mpr had,hwC⟩
    . intro f₁ hf₁ f₂ hf₂ heq
      dsimp only at heq;have h1:∃ w,(f₁:Sym2 V)=s(x,w):=Sym2.mem_iff_exists.mp (mem_filter.mp hf₁).2;have h2:∃ w,(f₂:Sym2 V)=s(x,w):=Sym2.mem_iff_exists.mp (mem_filter.mp hf₂).2;rw [dif_pos h1,dif_pos h2] at heq;exact Subtype.ext (by rw [h1.choose_spec,h2.choose_spec,heq])
  have deg_out_le3:∀ w:V,((G.neighborFinset w) \ C).card<=3:=fun w=>by
    have h1:=card_le_card (sdiff_subset (s:=G.neighborFinset w) (t:=C));rw [card_neighborFinset_eq_degree,hrg w] at h1;exact h1
  have deg_out_u_le2:∀ i:Fin 5,((G.neighborFinset (u i)) \ C).card<=2:=by
    intro i;have hsub:(G.neighborFinset (u i)) \ C⊆(G.neighborFinset (u i)).erase (v i):=fun w hw=>by
      rcases mem_sdiff.mp hw with ⟨hw1,hw2⟩;exact mem_erase.mpr ⟨fun h=>hw2 (h▸hvC i),hw1⟩
    have h1:=card_le_card hsub;rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (hvu i).symm),
        card_neighborFinset_eq_degree,hrg (u i)] at h1;omega
  let E_conf:G.edgeSet->Finset G.edgeSet:=fun e =>
    E_H.filter (fun f=>∃ x∈(e:Sym2 V),∃ y∈(f:Sym2 V),x=y\/G.Adj x y)
  let Se:Fin 5->Finset (Fin 10):=fun i=>univ \ ((E_inc (u i)∪E_inc (u (i+1))).image c_out)
  let Sf:Fin 5->Finset (Fin 10):=fun i=>univ \ (E_conf (sp i)).image c_out
  have hSe:∀ i,6<=(Se i).card:=by
    intro i;have h1:(E_inc (u i)∪E_inc (u (i+1))).card<=4:=by
      calc (E_inc (u i)∪E_inc (u (i+1))).card
         <=(E_inc (u i)).card+(E_inc (u (i+1))).card:=card_union_le _ _
        _<=2+2:=Nat.add_le_add ((card_E_inc_le _).trans (deg_out_u_le2 i))
              ((card_E_inc_le _).trans (deg_out_u_le2 (i+1)))
        _=4:=rfl
    have h2:((E_inc (u i)∪E_inc (u (i+1))).image c_out).card<=4:=card_image_le.trans h1;dsimp only [Se];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  have spoke_conf_sub:∀ i:Fin 5,E_conf (sp i)⊆((G.neighborFinset (u i)) \ C).biUnion E_inc:=by
    intro i f hf;have hfH:=(mem_filter.mp hf).1;obtain ⟨x,hx,y,hy,hxy⟩:=(mem_filter.mp hf).2;have hyC:y∉C:=fun h=>(mem_filter.mp hfH).2 y h hy
    have h_u_in:u i∈(f:Sym2 V)->f∈((G.neighborFinset (u i)) \ C).biUnion E_inc:=by
      intro huf;obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp huf;have huw:G.Adj (u i) w:=by have h2:=f.2;rw [hw] at h2;exact h2
      have hwC:w∉C:=fun h=>(mem_filter.mp hfH).2 w h (by rw [hw];exact Sym2.mem_mk_right _ _)
      refine mem_biUnion.mpr ⟨w,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr huw,hwC⟩,?_⟩
      exact mem_filter.mpr ⟨hfH,by rw [hw];exact Sym2.mem_mk_right _ _⟩
    dsimp only [sp] at hx;rcases Sym2.mem_iff.mp hx with hxv|hxu
    . subst x
      rcases hxy with rfl|had
      . exact absurd (hvC i) hyC
      . rw [huUq i y had hyC] at hy;exact h_u_in hy
    . subst x
      rcases hxy with hyu|had
      . subst y;exact h_u_in hy
      . refine mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr had,hyC⟩,?_⟩
        exact mem_filter.mpr ⟨hfH,hy⟩
  have hSf:∀ i,4<=(Sf i).card:=by
    intro i;have h1:(E_conf (sp i)).card<=6:=by
      calc (E_conf (sp i)).card
         <=(((G.neighborFinset (u i)) \ C).biUnion E_inc).card:=card_le_card (spoke_conf_sub i)
        _<=∑ w∈(G.neighborFinset (u i)) \ C,(E_inc w).card:=card_biUnion_le
        _<=∑ _w∈(G.neighborFinset (u i)) \ C,3 :=
            sum_le_sum fun w _=>(card_E_inc_le w).trans (deg_out_le3 w)
        _=((G.neighborFinset (u i)) \ C).card * 3:=by simp
        _<=2 * 3:=Nat.mul_le_mul_right 3 (deg_out_u_le2 i)
        _=6:=rfl
    have h2:((E_conf (sp i)).image c_out).card<=6:=card_image_le.trans h1;dsimp only [Sf];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  have q99:∀ i j:Fin 5,G.Adj (u i) (u j)->5<=(Sf i).card:=by
    intro i j had;have huj_mem:u j∈(G.neighborFinset (u i)) \ C :=
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr had,huC j⟩
    have h1:(E_conf (sp i)).card<=5:=by
      calc (E_conf (sp i)).card
         <=(((G.neighborFinset (u i)) \ C).biUnion E_inc).card:=card_le_card (spoke_conf_sub i)
        _<=∑ w∈(G.neighborFinset (u i)) \ C,(E_inc w).card:=card_biUnion_le
        _=(E_inc (u j)).card+∑ w∈((G.neighborFinset (u i)) \ C).erase (u j),(E_inc w).card :=
            (add_sum_erase _ _ huj_mem).symm
        _<=2+∑ _w∈((G.neighborFinset (u i)) \ C).erase (u j),3:=by
            have h_uj:(E_inc (u j)).card<=2:=(card_E_inc_le _).trans (deg_out_u_le2 j);have h_rest:∑ w∈((G.neighborFinset (u i)) \ C).erase (u j),(E_inc w).card <=
                ∑ _w∈((G.neighborFinset (u i)) \ C).erase (u j),3 :=
              sum_le_sum fun w _=>(card_E_inc_le w).trans (deg_out_le3 w)
            omega
        _=2+(((G.neighborFinset (u i)) \ C).erase (u j)).card * 3:=by simp
        _<=2+1 * 3:=by
            rw [card_erase_of_mem huj_mem];have:=deg_out_u_le2 i;omega
        _=5:=rfl
    have h2:((E_conf (sp i)).image c_out).card<=5:=card_image_le.trans h1;dsimp only [Sf];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  obtain ⟨ceC,spC,hce_mem,hsp_mem,hce_inj,hce_sp,hsp_sp⟩ :=
    fC5 Se Sf (fun i=>G.Adj (u i) (u (i+2))) hSe hSf
      (fun i had=>⟨q99 i (i+2) had,q99 (i+2) i had.symm⟩)
  have q66:Function.Injective ce:=by
    intro i j h;have h1:(s(v i,v (i+1)):Sym2 V)=s(v j,v (j+1)):=congrArg Subtype.val h;rcases Sym2.eq_iff.mp h1 with ⟨ha,_⟩|⟨ha,hb⟩
    . exact hv_inj ha
    . have h1':=hv_inj ha;have h2':=hv_inj hb
      exfalso;revert h1' h2';fin_cases i<;>fin_cases j<;>decide
  have q67:Function.Injective sp:=by
    intro i j h;have h1:(s(v i,u i):Sym2 V)=s(v j,u j):=congrArg Subtype.val h;rcases Sym2.eq_iff.mp h1 with ⟨ha,_⟩|⟨ha,_⟩
    . exact hv_inj ha
    . exact absurd (ha▸hvC i) (huC j)
  have q68:∀ i j,ce i≠sp j:=by
    intro i j h;have h0:(s(v i,v (i+1)):Sym2 V)=s(v j,u j):=congrArg Subtype.val h;have h1:u j∈(s(v i,v (i+1)):Sym2 V):=h0.symm▸Sym2.mem_mk_right _ _;rcases Sym2.mem_iff.mp h1 with h'|h'
    . exact huC j (h'▸hvC i)
    . exact huC j (h'▸hvC (i+1))
  have q39:∀ i,ce i∉E_H:=fun i hH =>
    (mem_filter.mp hH).2 (v i) (hvC i) (Sym2.mem_mk_left _ _)
  have q40:∀ i,sp i∉E_H:=fun i hH =>
    (mem_filter.mp hH).2 (v i) (hvC i) (Sym2.mem_mk_left _ _)
  have h_part:∀ e:G.edgeSet,(∃ i:Fin 5,e=ce i)\/(∃ i:Fin 5,e=sp i)\/e∈E_H:=by
    intro e;by_cases hH:e∈E_H
    . exact Or.inr (Or.inr hH)
    . have hexC:∃ z∈C,z∈(e:Sym2 V):=by
        by_contra hall;push Not at hall
        exact hH (mem_filter.mpr ⟨mem_univ e,hall⟩)
      obtain ⟨z,hzC,hze⟩:=hexC;obtain ⟨i,_,rfl⟩:=mem_image.mp hzC;obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp hze;have hvw:G.Adj (v i) w:=by have h2:=e.2;rw [hw] at h2;exact h2
      by_cases hwC:w∈C
      . obtain ⟨j,_,rfl⟩:=mem_image.mp hwC
        rcases hCNA i j hvw with rfl|rfl
        . exact Or.inl ⟨i,Subtype.ext hw⟩
        . have h41:i+4+1=i:=by fin_cases i<;>decide
          left;refine ⟨i+4,Subtype.ext ?_⟩
          rw [hw,Sym2.eq_swap];dsimp only [ce];rw [h41]
      . rw [huUq i w hvw hwC] at hw
        exact Or.inr (Or.inl ⟨i,Subtype.ext hw⟩)
  let c:G.edgeSet->Fin 10:=fun e =>
    if h:∃ i:Fin 5,e=ce i then ceC h.choose
    else if h2:∃ i:Fin 5,e=sp i then spC h2.choose
    else c_out e
  have hc_ce:∀ i,c (ce i)=ceC i:=by
    intro i;have hex:∃ k,ce i=ce k:=⟨i,rfl⟩;dsimp only [c];rw [dif_pos hex];exact congrArg ceC (q66 hex.choose_spec).symm
  have hc_sp:∀ i,c (sp i)=spC i:=by
    intro i;have hnc:¬ ∃ k,sp i=ce k:=fun ⟨k,hk⟩=>q68 k i hk.symm
    have hex:∃ k,sp i=sp k:=⟨i,rfl⟩;dsimp only [c];rw [dif_neg hnc,dif_pos hex];exact congrArg spC (q67 hex.choose_spec).symm
  have hc_H:∀ f∈E_H,c f=c_out f:=by
    intro f hfH;have hnc:¬ ∃ k,f=ce k:=fun ⟨k,hk⟩=>q39 k (hk▸hfH)
    have hns:¬ ∃ k,f=sp k:=fun ⟨k,hk⟩=>q40 k (hk▸hfH)
    dsimp only [c];rw [dif_neg hnc,dif_neg hns]
  have flip:∀ {e f:G.edgeSet},
      (∀ x∈(f:Sym2 V),∀ y∈(e:Sym2 V),x≠y/\¬ G.Adj x y) ->
      (∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y) :=
    fun h x hx y hy=>⟨(h y hy x hx).1.symm,fun had=>(h y hy x hx).2 had.symm⟩
  have q100:∀ j:Fin 5,
      ∀ x∈(ce (j+2):Sym2 V),∀ y∈(sp j:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro j x hx y hy;dsimp only [ce,sp] at hx hy;have h23:j+2+1=j+3:=by fin_cases j<;>decide
    rw [h23] at hx;rcases Sym2.mem_iff.mp hx with rfl|rfl<;>rcases Sym2.mem_iff.mp hy with rfl|rfl
    . refine ⟨fun h=>by have:=hv_inj h;revert this;fin_cases j<;>decide,
        fun had=>by rcases hCNA j (j+2) had.symm with h|h<;>(revert h;fin_cases j<;>decide)⟩
    . refine ⟨fun h=>huC j (h▸hvC _),fun had=>?_⟩
      have heq:=huUq (j+2) (u j) had (huC j);have:=hu_inj heq;revert this;fin_cases j<;>decide
    . refine ⟨fun h=>by have:=hv_inj h;revert this;fin_cases j<;>decide,
        fun had=>by rcases hCNA j (j+3) had.symm with h|h<;>(revert h;fin_cases j<;>decide)⟩
    . refine ⟨fun h=>huC j (h▸hvC _),fun had=>?_⟩
      have heq:=huUq (j+3) (u j) had (huC j);have:=hu_inj heq;revert this;fin_cases j<;>decide
  have q101:∀ i:Fin 5,¬ G.Adj (u i) (u (i+2)) ->
      ∀ x∈(sp i:Sym2 V),∀ y∈(sp (i+2):Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i hna x hx y hy;dsimp only [sp] at hx hy;rcases Sym2.mem_iff.mp hx with rfl|rfl<;>rcases Sym2.mem_iff.mp hy with rfl|rfl
    . refine ⟨fun h=>by have:=hv_inj h;revert this;fin_cases i<;>decide,
        fun had=>by rcases hCNA i (i+2) had with h|h<;>(revert h;fin_cases i<;>decide)⟩
    . refine ⟨fun h=>huC (i+2) (h▸hvC i),fun had=>?_⟩
      have heq:=huUq i (u (i+2)) had (huC (i+2));have:=hu_inj heq;revert this;fin_cases i<;>decide
    . refine ⟨fun h=>huC i (h.symm▸hvC (i+2)),fun had=>?_⟩
      have heq:=huUq (i+2) (u i) had.symm (huC i);have:=hu_inj heq;revert this;fin_cases i<;>decide
    . exact ⟨fun h=>by have:=hu_inj h;revert this;fin_cases i<;>decide,hna⟩
  have q102:∀ i:Fin 5,∀ f∈E_H,ceC i=c_out f ->
      ∀ x∈(ce i:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i f hfH hcq x hx y hy;have hyC:y∉C:=fun h=>(mem_filter.mp hfH).2 y h hy
    have hnt:ceC i∉(E_inc (u i)∪E_inc (u (i+1))).image c_out :=
      (mem_sdiff.mp (hce_mem i)).2
    dsimp only [ce] at hx;rcases Sym2.mem_iff.mp hx with rfl|rfl
    . refine ⟨fun h=>hyC (h▸hvC i),fun had=>hnt (mem_image.mpr ⟨f,?_,hcq.symm⟩)⟩
      rw [huUq i y had hyC] at hy;exact mem_union_left _ (mem_filter.mpr ⟨hfH,hy⟩)
    . refine ⟨fun h=>hyC (h▸hvC (i+1)),fun had=>hnt (mem_image.mpr ⟨f,?_,hcq.symm⟩)⟩
      rw [huUq (i+1) y had hyC] at hy;exact mem_union_right _ (mem_filter.mpr ⟨hfH,hy⟩)
  have q103:∀ i:Fin 5,∀ f∈E_H,spC i=c_out f ->
      ∀ x∈(sp i:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i f hfH hcq x hx y hy;have hnt:spC i∉(E_conf (sp i)).image c_out:=(mem_sdiff.mp (hsp_mem i)).2;refine ⟨fun h=>hnt (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,x,hx,y,hy,Or.inl h⟩,hcq.symm⟩),
            fun h=>hnt (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,x,hx,y,hy,Or.inr h⟩,hcq.symm⟩)⟩
  refine ⟨c,fun e f hne hcq=>?_⟩
  rcases h_part e with ⟨i,rfl⟩|⟨i,rfl⟩|heH <;> rcases h_part f with ⟨j,rfl⟩|⟨j,rfl⟩|hfH
  . rw [hc_ce,hc_ce] at hcq;exact absurd (congrArg ce (hce_inj hcq)) hne
  . rw [hc_ce,hc_sp] at hcq;rw [hce_sp i j hcq];exact q100 j
  . rw [hc_ce,hc_H f hfH] at hcq;exact q102 i f hfH hcq
  . rw [hc_sp,hc_ce] at hcq;rw [hce_sp j i hcq.symm];exact flip (q100 i)
  . rw [hc_sp,hc_sp] at hcq
    have hij:i≠j:=fun h=>hne (congrArg sp h)
    rcases hsp_sp i j hij hcq with ⟨rfl,hna⟩|⟨rfl,hna⟩
    . exact q101 i hna
    . exact flip (q101 j hna)
  . rw [hc_sp,hc_H f hfH] at hcq;exact q103 i f hfH hcq
  . rw [hc_H e heH,hc_ce] at hcq;exact flip (q102 j e heH hcq.symm)
  . rw [hc_H e heH,hc_sp] at hcq;exact flip (q103 j e heH hcq.symm)
  . rw [hc_H e heH,hc_H f hfH] at hcq;exact hcOS e f heH hfH hne hcq
def Petersen:SimpleGraph (Fin 10) where
  Adj u v :=
    (u.val<5/\v.val<5/\((u.val+1) % 5=v.val\/(v.val+1) % 5=u.val)) \/
    (5<=u.val/\5<=v.val/\((u.val - 5+2) % 5=v.val - 5\/(v.val - 5+2) % 5=u.val - 5)) \/
    (u.val<5/\v.val=u.val+5) \/
    (v.val<5/\u.val=v.val+5)
  symm:=⟨fun u v h=>by
    rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|h|h
    . exact Or.inl ⟨h2,h1,h3.symm⟩
    . exact Or.inr (Or.inl ⟨h2,h1,h3.symm⟩)
    . exact Or.inr (Or.inr (Or.inr h))
    . exact Or.inr (Or.inr (Or.inl h))⟩
  loopless:=⟨fun u h=>by
    rcases h with ⟨h1,_,h3⟩|⟨h1,_,h3⟩|⟨_,h2⟩|⟨_,h2⟩<;>omega⟩
instance:DecidableRel Petersen.Adj:=fun u v=>by unfold Petersen;infer_instance
end C5G
end BlockC5
namespace BlockC6
namespace CatL
open SimpleGraph Finset
def SEC {V:Type*} (G:SimpleGraph V) {α:Type*} (c:G.edgeSet->α):Prop :=
  ∀ e f:G.edgeSet,e≠f->c e=c f ->
    ∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y
def VCC {α:Type*} (n:ℕ) (ce cf:ℕ->α):Prop :=
  (∀ i j,i<n->j<n->i≠j->i<=j+2->j<=i+2->ce i≠ce j) /\
  (∀ i j,i<n->j<n->(i+1=j\/j+1=i)->cf i≠cf j) /\
  (∀ i j,i<n->j<n->i<=j+2->j<=i+1->ce i≠cf j)
private lemma exSL {α:Type*} [DecidableEq α] {s t:Finset α}
    (h:t.card<s.card):∃ x∈s,x∉t:=by
  have hpos:0<(s \ t).card:=by
    have:=card_sdiff_add_card_inter s t
    have:=card_le_card (inter_subset_right (s₁:=s) (s₂:=t))
    omega
  obtain ⟨x,hx⟩:=card_pos.mp hpos;exact ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
private lemma cPl {α:Type*} [DecidableEq α] (a b:α) :
    ({a,b}:Finset α).card<=2:=by
  have:=card_insert_le a {b}
  rw [card_singleton] at this;omega
private lemma card_triple_le {α:Type*} [DecidableEq α] (a b c:α) :
    ({a,b,c}:Finset α).card<=3:=by
  have:=card_insert_le a {b,c}
  have:=cPl b c;omega
private lemma card_quad_le {α:Type*} [DecidableEq α] (a b c d:α) :
    ({a,b,c,d}:Finset α).card<=4:=by
  have:=card_insert_le a {b,c,d}
  have:=card_triple_le b c d;omega
private lemma exists_sdr_two {α:Type*} [DecidableEq α] {A B:Finset α}
    (hA:1<=A.card) (hB:1<=B.card) (hAB:2<=(A∪B).card) :
    ∃ a b:α,a∈A/\b∈B/\a≠b:=by
  obtain ⟨a,ha⟩:=card_pos.mp (by omega:0<A.card)
  by_cases h:∃ b∈B,b≠a
  . obtain ⟨b,hb,hba⟩:=h
    exact ⟨a,b,ha,hb,hba.symm⟩
  . push Not at h
    have hBsub:B⊆{a}:=fun x hx=>mem_singleton.mpr (h x hx)
    have hABsub:A∪B⊆A :=
      union_subset Subset.rfl (hBsub.trans (singleton_subset_iff.mpr ha))
    have hA2:2<=A.card:=le_trans hAB (card_le_card hABsub);obtain ⟨b,hb⟩:=card_pos.mp (by omega:0<B.card)
    have hba:b=a:=h b hb;subst hba;obtain ⟨a',ha',ha'ne⟩:=exSL (s:=A) (t:={b}) (by rw [card_singleton];omega)
    exact ⟨a',b,ha',hb,fun h=>ha'ne (mem_singleton.mpr h)⟩
private lemma extend_step {α:Type*} {k:ℕ} {ce cf:ℕ->α} (hk:1<=k)
    (hval:VCC k ce cf)
    {c d:α}
    (hc_prev:c≠ce (k - 1)/\c≠cf (k - 1))
    (q69:2<=k->c≠ce (k - 2)/\c≠cf (k - 2))
    (hd_prev:d≠ce (k - 1)/\d≠cf (k - 1)/\d≠c) :
    VCC (k+1)
      (fun i=>if i=k then c else ce i)
      (fun i=>if i=k then d else cf i):=by
  let ce':=fun i=>if i=k then c else ce i
  let cf':=fun i=>if i=k then d else cf i
  refine ⟨?_,?_,?_⟩
  ·
    intro i j hi hj hij h1 h2;by_cases hik:i=k<;>by_cases hjk:j=k
    . exact absurd (hik.trans hjk.symm) hij
    . subst i
      dsimp only [ce'];rw [if_pos rfl,if_neg hjk];have hcase:j=k - 1\/(2<=k/\j=k - 2):=by omega
      rcases hcase with rfl|⟨hk2,rfl⟩
      . exact hc_prev.1
      . exact (q69 hk2).1
    . subst j
      dsimp only [ce'];rw [if_neg hik,if_pos rfl];have hcase:i=k - 1\/(2<=k/\i=k - 2):=by omega
      rcases hcase with rfl|⟨hk2,rfl⟩
      . exact hc_prev.1.symm
      . exact (q69 hk2).1.symm
    . dsimp only [ce'];rw [if_neg hik,if_neg hjk]
      exact hval.1 i j (by omega) (by omega) hij h1 h2
  ·
    intro i j hi hj had;by_cases hik:i=k<;>by_cases hjk:j=k
    . omega
    . subst i
      dsimp only [cf'];rw [if_pos rfl,if_neg hjk];have hj1:j=k - 1:=by omega
      subst hj1;exact hd_prev.2.1
    . subst j
      dsimp only [cf'];rw [if_neg hik,if_pos rfl];have hi1:i=k - 1:=by omega
      subst hi1;exact hd_prev.2.1.symm
    . dsimp only [cf'];rw [if_neg hik,if_neg hjk]
      exact hval.2.1 i j (by omega) (by omega) had
  ·
    intro i j hi hj h1 h2;by_cases hik:i=k<;>by_cases hjk:j=k
    . subst i;subst j
      dsimp only [ce',cf'];rw [if_pos rfl,if_pos rfl];exact hd_prev.2.2.symm
    . subst i
      dsimp only [ce',cf'];rw [if_pos rfl,if_neg hjk];have hcase:j=k - 1\/(2<=k/\j=k - 2):=by omega
      rcases hcase with rfl|⟨hk2,rfl⟩
      . exact hc_prev.2
      . exact (q69 hk2).2
    . subst j
      dsimp only [ce',cf'];rw [if_neg hik,if_pos rfl];have hi1:i=k - 1:=by omega
      subst hi1;exact hd_prev.1.symm
    . dsimp only [ce',cf'];rw [if_neg hik,if_neg hjk]
      exact hval.2.2 i j (by omega) (by omega) h1 h2
theorem c2p {α:Type*} [DecidableEq α] {n:ℕ} (hn:3<=n)
    (Se Sf:ℕ->Finset α)
    (he0:1<=(Se 0).card) (he1:3<=(Se 1).card)
    (hei:∀ i,2<=i->i<n->5<=(Se i).card)
    (hf0:2<=(Sf 0).card)
    (hfi:∀ i,1<=i->i<n - 1->4<=(Sf i).card)
    (hun:3<=(Se 0∪Sf 0).card) :
    ∀ k,1<=k->k<=n - 2 ->
      ∃ (ce₁ cf₁ ce₂ cf₂:ℕ->α),
        VCC k ce₁ cf₁ /\
        (∀ i<k,ce₁ i∈Se i)/\(∀ i<k,cf₁ i∈Sf i) /\
        VCC k ce₂ cf₂ /\
        (∀ i<k,ce₂ i∈Se i)/\(∀ i<k,cf₂ i∈Sf i) /\
        ({ce₁ (k - 1),cf₁ (k - 1)}:Finset α)≠{ce₂ (k - 1),cf₂ (k - 1)}:=by
  intro k hk1 hkn;induction k with
 |zero=>omega
 |succ k ih =>
    by_cases hk0:k=0
    . subst hk0
      obtain ⟨a1,ha1⟩:=card_pos.mp (by omega:0<(Se 0).card)
      obtain ⟨b1,hb1,hb1_ne⟩:=exSL (s:=Sf 0) (t:={a1})
        (by rw [card_singleton];omega)
      have hab1:a1≠b1:=fun h=>hb1_ne (mem_singleton.mpr h.symm)
      obtain ⟨z,hzU,hznot⟩:=exSL (s:=Se 0∪Sf 0) (t:={a1,b1})
        (by have:=cPl a1 b1;omega)
      have mk1:∀ (a b:α),a∈Se 0->b∈Sf 0->a≠b ->
          VCC 1 (fun _=>a) (fun _=>b) /\
          (∀ i<1,(fun _=>a) i∈Se i)/\(∀ i<1,(fun _=>b) i∈Sf i):=by
        intro a b ha hb hab;refine ⟨⟨fun _ _ _ _ _ _ _=>by omega,fun _ _ _ _ _=>by omega,
          fun _ _ _ _ _ _=>hab⟩,?_,?_⟩
        . intro i hi
          have h0:i=0:=by omega
          subst h0;exact ha
        . intro i hi
          have h0:i=0:=by omega
          subst h0;exact hb
      obtain ⟨h1a,h1b,h1c⟩:=mk1 a1 b1 ha1 hb1 hab1;rcases Finset.mem_union.mp hzU with hze|hzf
      . obtain ⟨b2,hb2,hb2_ne⟩:=exSL (s:=Sf 0) (t:={z})
          (by rw [card_singleton];omega)
        have hzb2:z≠b2:=fun h=>hb2_ne (mem_singleton.mpr h.symm)
        obtain ⟨h2a,h2b,h2c⟩:=mk1 z b2 hze hb2 hzb2;refine ⟨fun _=>a1,fun _=>b1,fun _=>z,fun _=>b2,h1a,h1b,h1c,h2a,h2b,h2c,?_⟩
        intro heq;have hz_in:z∈({a1,b1}:Finset α):=heq.symm▸mem_insert_self z {b2};exact hznot hz_in
      . have haz:a1≠z:=fun h=>hznot (by rw [←h];exact mem_insert_self _ _)
        obtain ⟨h2a,h2b,h2c⟩:=mk1 a1 z ha1 hzf haz;refine ⟨fun _=>a1,fun _=>b1,fun _=>a1,fun _=>z,h1a,h1b,h1c,h2a,h2b,h2c,?_⟩
        intro heq;have hz_in:z∈({a1,b1}:Finset α):=heq.symm▸mem_insert_of_mem (mem_singleton_self z);exact hznot hz_in
    ·
      obtain ⟨ce₁,cf₁,ce₂,cf₂,hval₁,hce₁,hcf₁,hval₂,hce₂,hcf₂,hneA⟩ :=
        ih (by omega) (by omega)
      have pick_c:∀ (ce cf:ℕ->α),
          ∃ c∈Se k,(c≠ce (k - 1)/\c≠cf (k - 1)) /\
            (2<=k->c≠ce (k - 2)/\c≠cf (k - 2)):=by
        intro ce cf;by_cases hk1':k=1
        . subst hk1'
          obtain ⟨c,hc,hcnot⟩:=exSL (s:=Se 1) (t:={ce 0,cf 0})
            (by have:=cPl (ce 0) (cf 0);omega)
          simp only [mem_insert,mem_singleton,not_or] at hcnot;exact ⟨c,hc,hcnot,fun h=>by omega⟩
        . have hk2:2<=k:=by omega
          have h5:=hei k hk2 (by omega)
          obtain ⟨c,hc,hcnot⟩:=exSL (s:=Se k)
            (t:={ce (k - 1),cf (k - 1),ce (k - 2),cf (k - 2)})
            (by have:=card_quad_le (ce (k - 1)) (cf (k - 1)) (ce (k - 2)) (cf (k - 2));omega)
          simp only [mem_insert,mem_singleton,not_or] at hcnot;exact ⟨c,hc,⟨hcnot.1,hcnot.2.1⟩,fun _=>⟨hcnot.2.2.1,hcnot.2.2.2⟩⟩
      have hfk4:4<=(Sf k).card:=hfi k (by omega) (by omega)
      obtain ⟨c1,hc1_mem,hc1_1,hc1_2⟩:=pick_c ce₁ cf₁;let F1:Finset α:={ce₁ (k - 1),cf₁ (k - 1),c1};have hF1_card:F1.card<=3:=card_triple_le _ _ _;obtain ⟨d1,hd1_mem,hd1_not⟩:=exSL (s:=Sf k) (t:=F1) (by omega)
      have hd1_sep:d1≠ce₁ (k - 1)/\d1≠cf₁ (k - 1)/\d1≠c1:=by
        simpa only [F1,mem_insert,mem_singleton,not_or] using hd1_not
      let ce₁':=fun i=>if i=k then c1 else ce₁ i
      let cf₁':=fun i=>if i=k then d1 else cf₁ i
      have hval₁':=extend_step (by omega) hval₁ hc1_1 hc1_2 hd1_sep
      have hce₁':∀ i<k+1,ce₁' i∈Se i:=fun i hi=>by
        by_cases hik:i=k
        . subst hik;simp [ce₁',hc1_mem]
        . simp only [ce₁',if_neg hik];exact hce₁ i (by omega)
      have hcf₁':∀ i<k+1,cf₁' i∈Sf i:=fun i hi=>by
        by_cases hik:i=k
        . subst hik;simp [cf₁',hd1_mem]
        . simp only [cf₁',if_neg hik];exact hcf₁ i (by omega)
      by_cases hmore:∃ d1'∈Sf k \ F1,d1'≠d1
      . obtain ⟨d1',q104,hd1'_ne⟩:=hmore
        have hd1'_in:d1'∈Sf k:=(mem_sdiff.mp q104).1;have q143:d1'∉F1:=(mem_sdiff.mp q104).2;have q105:d1'≠ce₁ (k - 1)/\d1'≠cf₁ (k - 1)/\d1'≠c1:=by
          simpa only [F1,mem_insert,mem_singleton,not_or] using q143
        let cf₁'':=fun i=>if i=k then d1' else cf₁ i
        refine ⟨ce₁',cf₁',ce₁',cf₁'',hval₁',hce₁',hcf₁',
          extend_step (by omega) hval₁ hc1_1 hc1_2 q105,hce₁',?_,?_⟩
        . intro i hi
          by_cases hik:i=k
          . subst hik;simp [cf₁'',hd1'_in]
          . simp only [cf₁'',if_neg hik];exact hcf₁ i (by omega)
        . simp only [Nat.add_sub_cancel,ce₁',cf₁',cf₁'',if_pos rfl]
          intro heq;have hmem:d1'∈({c1,d1}:Finset α):=heq.symm▸mem_insert_of_mem (mem_singleton_self d1');simp only [mem_insert,mem_singleton] at hmem;rcases hmem with h1|h2
          . exact q105.2.2 h1
          . exact hd1'_ne h2
      ·
        push Not at hmore;have q144:Sf k \ F1⊆{d1}:=fun x hx=>mem_singleton.mpr (hmore x hx)
        have hdiff_le1:(Sf k \ F1).card<=1 :=
          (card_le_card q144).trans (by rw [card_singleton])
        have hF1_sub:F1⊆Sf k:=by
          have h_inter:=card_sdiff_add_card_inter (Sf k) F1;have h_le:(Sf k∩F1).card<=F1.card:=card_le_card inter_subset_right;have q145:Sf k∩F1=F1 :=
            eq_of_subset_of_card_le inter_subset_right (by omega)
          rw [←q145];exact inter_subset_left
        obtain ⟨c2,hc2_mem,hc2_1,hc2_2⟩:=pick_c ce₂ cf₂;let F2:Finset α:={ce₂ (k - 1),cf₂ (k - 1),c2};have hF2_card:F2.card<=3:=card_triple_le _ _ _;let ce₂':=fun i=>if i=k then c2 else ce₂ i
        have hce₂':∀ i<k+1,ce₂' i∈Se i:=fun i hi=>by
          by_cases hik:i=k
          . subst hik;simp [ce₂',hc2_mem]
          . simp only [ce₂',if_neg hik];exact hce₂ i (by omega)
        by_cases hc2_in:c2∈({c1,d1}:Finset α)
        ·
          have hA1_card:({ce₁ (k - 1),cf₁ (k - 1)}:Finset α).card=2 :=
            card_pair (hval₁.2.2 (k - 1) (k - 1) (by omega) (by omega) (by omega) (by omega))
          have hA2_card:({ce₂ (k - 1),cf₂ (k - 1)}:Finset α).card=2 :=
            card_pair (hval₂.2.2 (k - 1) (k - 1) (by omega) (by omega) (by omega) (by omega))
          have hex_x:∃ x∈({ce₁ (k - 1),cf₁ (k - 1)}:Finset α),
              x∉({ce₂ (k - 1),cf₂ (k - 1)}:Finset α):=by
            by_contra hall
            push Not at hall;exact hneA (eq_of_subset_of_card_le hall (by omega))
          obtain ⟨x,hxA1,hxA2⟩:=hex_x;have hxSf:x∈Sf k:=hF1_sub (by
            simp only [F1,mem_insert,mem_singleton] at hxA1 ⊢;rcases hxA1 with rfl|rfl
            . exact Or.inl rfl
            . exact Or.inr (Or.inl rfl))
          have q106:x∉({c1,d1}:Finset α):=by
            simp only [mem_insert,mem_singleton] at hxA1 ⊢;rintro (rfl|rfl)
            . rcases hxA1 with h|h
              . exact hc1_1.1 h
              . exact hc1_1.2 h
            . rcases hxA1 with h|h
              . exact hd1_sep.1 h
              . exact hd1_sep.2.1 h
          have hxc2:x≠c2:=fun h=>q106 (h▸hc2_in)
          have hx_sep:x≠ce₂ (k - 1)/\x≠cf₂ (k - 1)/\x≠c2:=by
            simp only [mem_insert,mem_singleton,not_or] at hxA2;exact ⟨hxA2.1,hxA2.2,hxc2⟩
          let cf₂':=fun i=>if i=k then x else cf₂ i
          refine ⟨ce₁',cf₁',ce₂',cf₂',hval₁',hce₁',hcf₁',
            extend_step (by omega) hval₂ hc2_1 hc2_2 hx_sep,hce₂',?_,?_⟩
          . intro i hi
            by_cases hik:i=k
            . subst hik;simp [cf₂',hxSf]
            . simp only [cf₂',if_neg hik];exact hcf₂ i (by omega)
          . simp only [Nat.add_sub_cancel,ce₁',cf₁',ce₂',cf₂',if_pos rfl]
            intro heq;exact q106 (heq▸mem_insert_of_mem (mem_singleton_self x))
        ·
          obtain ⟨d2,hd2_mem,hd2_not⟩:=exSL (s:=Sf k) (t:=F2) (by omega)
          have hd2_sep:d2≠ce₂ (k - 1)/\d2≠cf₂ (k - 1)/\d2≠c2:=by
            simpa only [F2,mem_insert,mem_singleton,not_or] using hd2_not
          let cf₂':=fun i=>if i=k then d2 else cf₂ i
          refine ⟨ce₁',cf₁',ce₂',cf₂',hval₁',hce₁',hcf₁',
            extend_step (by omega) hval₂ hc2_1 hc2_2 hd2_sep,hce₂',?_,?_⟩
          . intro i hi
            by_cases hik:i=k
            . subst hik;simp [cf₂',hd2_mem]
            . simp only [cf₂',if_neg hik];exact hcf₂ i (by omega)
          . simp only [Nat.add_sub_cancel,ce₁',cf₁',ce₂',cf₂',if_pos rfl]
            intro heq;exact hc2_in (heq▸mem_insert_self c2 {d2})
theorem c5b {α:Type*} [DecidableEq α] {n:ℕ} (hn:3<=n)
    (Se Sf:ℕ->Finset α)
    (he0:1<=(Se 0).card) (he1:3<=(Se 1).card)
    (hei:∀ i,2<=i->i<n->5<=(Se i).card)
    (hf0:2<=(Sf 0).card)
    (hfi:∀ i,1<=i->i<n - 1->4<=(Sf i).card)
    (hfn:3<=(Sf (n - 1)).card)
    (hun:3<=(Se 0∪Sf 0).card) :
    ∃ ce cf:ℕ->α,VCC n ce cf /\
      (∀ i<n,ce i∈Se i)/\(∀ i<n,cf i∈Sf i):=by
  obtain ⟨ce₁,cf₁,ce₂,cf₂,hval₁,hce₁,hcf₁,hval₂,hce₂,hcf₂,hneB⟩ :=
    c2p hn Se Sf he0 he1 hei hf0 hfi hun (n - 2) (by omega) le_rfl
  let B1:Finset α:={ce₁ (n - 3),cf₁ (n - 3)};let B2:Finset α:={ce₂ (n - 3),cf₂ (n - 3)};have hneB':B1≠B2:=by
    have heq_idx:n - 2 - 1=n - 3:=by omega
    rw [heq_idx] at hneB;exact hneB
  have finish_from_prefix:∀ (ce cf:ℕ->α),
      VCC (n - 2) ce cf ->
      (∀ i<n - 2,ce i∈Se i)->(∀ i<n - 2,cf i∈Sf i) ->
      4<=((Se (n - 1) \ {ce (n - 3),cf (n - 3)})∪Sf (n - 1)).card ->
      ∃ ce' cf':ℕ->α,VCC n ce' cf' /\
        (∀ i<n,ce' i∈Se i)/\(∀ i<n,cf' i∈Sf i):=by
    intro ce cf hval hce hcf hU4;let B:Finset α:={ce (n - 3),cf (n - 3)};have q146:∃ c∈Se (n - 2),(c≠ce (n - 3)/\c≠cf (n - 3)) /\
        (2<=n - 2->c≠ce (n - 4)/\c≠cf (n - 4)):=by
      by_cases hn3:n=3
      . subst hn3
        obtain ⟨c,hc,hcnot⟩:=exSL (s:=Se 1) (t:={ce 0,cf 0})
          (by have:=cPl (ce 0) (cf 0);omega)
        simp only [mem_insert,mem_singleton,not_or] at hcnot;exact ⟨c,hc,hcnot,fun h=>by omega⟩
      . have h5:=hei (n - 2) (by omega) (by omega)
        obtain ⟨c,hc,hcnot⟩:=exSL (s:=Se (n - 2))
          (t:={ce (n - 3),cf (n - 3),ce (n - 4),cf (n - 4)})
          (by have:=card_quad_le (ce (n - 3)) (cf (n - 3)) (ce (n - 4)) (cf (n - 4));omega)
        simp only [mem_insert,mem_singleton,not_or] at hcnot;exact ⟨c,hc,⟨hcnot.1,hcnot.2.1⟩,fun _=>⟨hcnot.2.2.1,hcnot.2.2.2⟩⟩
    obtain ⟨a,ha_mem,ha1,ha2⟩:=q146;have hf_nm2:4<=(Sf (n - 2)).card:=hfi (n - 2) (by omega) (by omega)
    obtain ⟨b,hb_mem,hbnot⟩:=exSL (s:=Sf (n - 2))
      (t:={ce (n - 3),cf (n - 3),a}) (by have:=card_triple_le (ce (n - 3)) (cf (n - 3)) a;omega)
    simp only [mem_insert,mem_singleton,not_or] at hbnot;let R3:=(Se (n - 1) \ B) \ {a,b};let R4:=Sf (n - 1) \ {a,b};have q147:5<=(Se (n - 1)).card:=hei (n - 1) (by omega) (by omega)
    have q148:1<=R3.card:=by
      dsimp only [R3];have h1:3<=(Se (n - 1) \ B).card:=by
        have:=card_sdiff_add_card_inter (Se (n - 1)) B
        have:=(card_le_card (inter_subset_right (s₁:=Se (n - 1)) (s₂:=B))).trans (cPl (ce (n - 3)) (cf (n - 3)))
        omega
      have:=card_sdiff_add_card_inter (Se (n - 1) \ B) {a,b}
      have:=(card_le_card (inter_subset_right (s₁:=Se (n - 1) \ B) (s₂:=({a,b}:Finset α)))).trans (cPl a b)
      omega
    have q149:1<=R4.card:=by
      dsimp only [R4];have:=card_sdiff_add_card_inter (Sf (n - 1)) {a,b};have:=(card_le_card (inter_subset_right (s₁:=Sf (n - 1)) (s₂:=({a,b}:Finset α)))).trans (cPl a b)
      omega
    have q150:2<=(R3∪R4).card:=by
      have heq:R3∪R4=((Se (n - 1) \ B)∪Sf (n - 1)) \ {a,b}:=by
        ext x;simp only [R3,R4,Finset.mem_union,mem_sdiff];constructor
        . rintro (⟨h1,h2⟩|⟨h1,h2⟩)
          . exact ⟨Or.inl h1,h2⟩
          . exact ⟨Or.inr h1,h2⟩
        . rintro ⟨h1|h1,h2⟩
          . exact Or.inl ⟨h1,h2⟩
          . exact Or.inr ⟨h1,h2⟩
      rw [heq];have hU4':4<=((Se (n - 1) \ B)∪Sf (n - 1)).card:=hU4;have:=card_sdiff_add_card_inter ((Se (n - 1) \ B)∪Sf (n - 1)) {a,b}
      have:=(card_le_card (inter_subset_right (s₁:=(Se (n - 1) \ B)∪Sf (n - 1)) (s₂:=({a,b}:Finset α)))).trans (cPl a b)
      omega
    obtain ⟨c,d,hcR3,hdR4,hcd⟩:=exists_sdr_two q148 q149 q150;have hc_in:c∈Se (n - 1):=(mem_sdiff.mp (mem_sdiff.mp hcR3).1).1;have hc_notB:c∉B:=(mem_sdiff.mp (mem_sdiff.mp hcR3).1).2;have q107:c∉({a,b}:Finset α):=(mem_sdiff.mp hcR3).2;have hd_in:d∈Sf (n - 1):=(mem_sdiff.mp hdR4).1;have q70:d∉({a,b}:Finset α):=(mem_sdiff.mp hdR4).2;simp only [B,mem_insert,mem_singleton,not_or] at hc_notB q107 q70;let ce1:=fun i=>if i=n - 2 then a else ce i
    let cf1:=fun i=>if i=n - 2 then b else cf i
    have hval1:VCC (n - 1) ce1 cf1:=by
      have hidx:n - 2+1=n - 1:=by omega
      rw [←hidx];have ha1':a≠ce (n - 2 - 1)/\a≠cf (n - 2 - 1):=by
        have h:n - 2 - 1=n - 3:=by omega
        rw [h];exact ha1
      have ha2':2<=n - 2->a≠ce (n - 2 - 2)/\a≠cf (n - 2 - 2):=by
        have h:n - 2 - 2=n - 4:=by omega
        rw [h];exact ha2
      have hb':b≠ce (n - 2 - 1)/\b≠cf (n - 2 - 1)/\b≠a:=by
        have h:n - 2 - 1=n - 3:=by omega
        rw [h];exact hbnot
      exact extend_step (by omega) hval ha1' ha2' hb'
    let ce2:=fun i=>if i=n - 1 then c else ce1 i
    let cf2:=fun i=>if i=n - 1 then d else cf1 i
    have hval2:VCC n ce2 cf2:=by
      have hidx:n - 1+1=n:=by omega
      rw [←hidx];have h1:c≠ce1 (n - 1 - 1)/\c≠cf1 (n - 1 - 1):=by
        have:n - 1 - 1=n - 2:=by omega
        rw [this];simp only [ce1,cf1,if_pos rfl];exact q107
      have h2:2<=n - 1->c≠ce1 (n - 1 - 2)/\c≠cf1 (n - 1 - 2):=by
        intro _;have h3:n - 1 - 2=n - 3:=by omega
        have hne3:n - 3≠n - 2:=by omega
        rw [h3];simp only [ce1,cf1,if_neg hne3];exact hc_notB
      have h3:d≠ce1 (n - 1 - 1)/\d≠cf1 (n - 1 - 1)/\d≠c:=by
        have:n - 1 - 1=n - 2:=by omega
        rw [this];simp only [ce1,cf1,if_pos rfl];exact ⟨q70.1,q70.2,hcd.symm⟩
      exact extend_step (by omega) hval1 h1 h2 h3
    refine ⟨ce2,cf2,hval2,?_,?_⟩
    . intro i hi
      by_cases hi1:i=n - 1
      . subst hi1;simp [ce2,hc_in]
      . simp only [ce2,if_neg hi1]
        by_cases hi2:i=n - 2
        . subst hi2;simp [ce1,ha_mem]
        . simp only [ce1,if_neg hi2];exact hce i (by omega)
    . intro i hi
      by_cases hi1:i=n - 1
      . subst hi1;simp [cf2,hd_in]
      . simp only [cf2,if_neg hi1]
        by_cases hi2:i=n - 2
        . subst hi2;simp [cf1,hb_mem]
        . simp only [cf1,if_neg hi2];exact hcf i (by omega)
  by_cases h1:4<=((Se (n - 1) \ B1)∪Sf (n - 1)).card
  . exact finish_from_prefix ce₁ cf₁ hval₁ hce₁ hcf₁ h1
  . refine finish_from_prefix ce₂ cf₂ hval₂ hce₂ hcf₂ ?_
    by_contra h2
    have q147:5<=(Se (n - 1)).card:=hei (n - 1) (by omega) (by omega)
    have bad_forces:∀ (B:Finset α),B.card<=2 ->
        ¬ (4<=((Se (n - 1) \ B)∪Sf (n - 1)).card) ->
        B=Se (n - 1) \ Sf (n - 1):=by
      intro B hB2 hlt;have hU_le3:((Se (n - 1) \ B)∪Sf (n - 1)).card<=3:=by omega
      have hsub_eq:Se (n - 1) \ B=Sf (n - 1):=by
        have h_sdiff:3<=(Se (n - 1) \ B).card:=by
          have:=card_sdiff_add_card_inter (Se (n - 1)) B
          have:=(card_le_card (inter_subset_right (s₁:=Se (n - 1)) (s₂:=B))).trans hB2
          omega
        have h1':(Se (n - 1) \ B)=(Se (n - 1) \ B)∪Sf (n - 1) :=
          eq_of_subset_of_card_le subset_union_left (by omega)
        have h2':Sf (n - 1)=(Se (n - 1) \ B)∪Sf (n - 1) :=
          eq_of_subset_of_card_le subset_union_right (by omega)
        exact h1'.trans h2'.symm
      have hB_sub:B⊆Se (n - 1):=by
        have h_sdiff_le3:(Se (n - 1) \ B).card<=3 :=
          (card_le_card (subset_union_left (s₁:=Se (n - 1) \ B) (s₂:=Sf (n - 1)))).trans hU_le3
        have h_inter:=card_sdiff_add_card_inter (Se (n - 1)) B;have heq:Se (n - 1)∩B=B :=
          eq_of_subset_of_card_le inter_subset_right (by omega)
        rw [←heq];exact inter_subset_left
      ext x
      rw [mem_sdiff,←hsub_eq,mem_sdiff];constructor
      . intro hx;exact ⟨hB_sub hx,fun h=>h.2 hx⟩
      . rintro ⟨hxSe,hnt⟩
        by_contra hxB
        exact hnt ⟨hxSe,hxB⟩
    have hB1_eq:=bad_forces B1 (cPl _ _) h1;have hB2_eq:=bad_forces B2 (cPl _ _) h2;exact hneB' (hB1_eq.trans hB2_eq.symm)
end CatL
namespace C6M
open SimpleGraph Finset CatL
private lemma cEg {α:Type*} [DecidableEq α] (S:Finset α) (x:α) :
    S.card - 1<=(S.erase x).card:=by
  by_cases h:x∈S
  . rw [card_erase_of_mem h]
  . rw [erase_eq_of_notMem h];omega
private lemma cSg {α:Type*} [DecidableEq α] (S T:Finset α) :
    S.card - T.card<=(S \ T).card:=by
  have h1:=card_sdiff_add_card_inter S T;have h2:(S∩T).card<=T.card:=card_le_card inter_subset_right;omega
private lemma cP2 {α:Type*} [DecidableEq α] (a b:α) :
    ({a,b}:Finset α).card<=2:=by
  have:=card_insert_le a {b};rw [card_singleton] at this;exact this
private lemma cT3 {α:Type*} [DecidableEq α] (a b c:α) :
    ({a,b,c}:Finset α).card<=3:=by
  have h1:=card_insert_le a {b,c};have h2:=cP2 b c;omega
private lemma cQ4 {α:Type*} [DecidableEq α] (a b c d:α) :
    ({a,b,c,d}:Finset α).card<=4:=by
  have h1:=card_insert_le a {b,c,d};have h2:=cT3 b c d;omega
private lemma cF5 {α:Type*} [DecidableEq α] (a b c d e:α) :
    ({a,b,c,d,e}:Finset α).card<=5:=by
  have h1:=card_insert_le a {b,c,d,e};have h2:=cQ4 b c d e;omega
private lemma cS6 {α:Type*} [DecidableEq α] (a b c d e f:α) :
    ({a,b,c,d,e,f}:Finset α).card<=6:=by
  have h1:=card_insert_le a {b,c,d,e,f};have h2:=cF5 b c d e f;omega
lemma exSd {α:Type*} [DecidableEq α] {s t:Finset α}
    (h:t.card<s.card):∃ x∈s,x∉t:=by
  have hpos:0<(s \ t).card:=by have:=cSg s t;omega
  obtain ⟨x,hx⟩:=card_pos.mp hpos;exact ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
private lemma exO2 {α:Type*} [DecidableEq α] {S:Finset α} {a:α}
    (hS:S.card=2) (ha:a∈S):∃ b:α,b≠a/\S={a,b}:=by
  obtain ⟨x,y,hxy,rfl⟩:=card_eq_two.mp hS;rcases mem_insert.mp ha with rfl|hy
  . exact ⟨y,hxy.symm,rfl⟩
  . rw [mem_singleton.mp hy];exact ⟨x,hxy,pair_comm x y⟩
private lemma sdr4 {α:Type*} [DecidableEq α] {R0 R1 R2 R3:Finset α}
    (h0:2<=R0.card) (h1:2<=R1.card) (h2:3<=R2.card) (h3:3<=R3.card)
    (h23:4<=(R2∪R3).card) :
    ∃ x0∈R0,∃ x1∈R1,∃ x2∈R2,∃ x3∈R3,
      x0≠x1/\x0≠x2/\x0≠x3/\x1≠x2/\x1≠x3/\x2≠x3:=by
  obtain ⟨x0,hx0⟩:=card_pos.mp (by omega:0<R0.card)
  obtain ⟨x1,hx1,hx1_ne⟩:=exSd (s:=R1) (t:={x0}) (by simp;omega)
  have hx01:x0≠x1:=fun h=>hx1_ne (by simp [h])
  let B2:=R2 \ {x0,x1};let B3:=R3 \ {x0,x1};have hB2:1<=B2.card:=by dsimp only [B2];have:=cSg R2 {x0,x1};have:=cP2 x0 x1;omega
  have hB3:1<=B3.card:=by dsimp only [B3];have:=cSg R3 {x0,x1};have:=cP2 x0 x1;omega
  have hB23:2<=(B2∪B3).card:=by
    have heq:B2∪B3=(R2∪R3) \ {x0,x1}:=(union_sdiff_distrib R2 R3 {x0,x1}).symm;rw [heq];have:=cSg (R2∪R3) {x0,x1};have:=cP2 x0 x1;omega
  obtain ⟨x2,hx2B,x3,hx3B,hx23⟩:∃ a∈B2,∃ b∈B3,a≠b:=by
    by_cases hgt:2<=B2.card
    . obtain ⟨b,hb⟩:=card_pos.mp (by omega:0<B3.card)
      obtain ⟨a,ha,hab⟩:=exSd (s:=B2) (t:={b}) (by simp;omega)
      exact ⟨a,ha,b,hb,fun h=>hab (by simp [h])⟩
    . have hB2_1:B2.card=1:=by omega
      obtain ⟨a,ha_eq⟩:=card_eq_one.mp hB2_1;have ha:a∈B2:=by rw [ha_eq];exact mem_singleton_self a
      have hB3_sub:¬ B3⊆{a}:=fun hsub=>by
        have hle:(B2∪B3).card<=1:=by
          rw [ha_eq];have:({a}∪B3)⊆{a}:=union_subset (Finset.Subset.refl _) hsub;exact (card_le_card this).trans (by simp)
        omega
      obtain ⟨b,hb,hba⟩:=not_subset.mp hB3_sub;exact ⟨a,ha,b,hb,fun h=>hba (by simp [h])⟩
  rcases mem_sdiff.mp hx2B with ⟨hx2,hx2_n⟩;rcases mem_sdiff.mp hx3B with ⟨hx3,hx3_n⟩;simp only [mem_insert,mem_singleton,not_or] at hx2_n hx3_n;exact ⟨x0,hx0,x1,hx1,x2,hx2,x3,hx3,hx01,Ne.symm hx2_n.1,Ne.symm hx3_n.1,
    Ne.symm hx2_n.2,Ne.symm hx3_n.2,hx23⟩
theorem ct3 {α:Type*} [DecidableEq α]
    (Se0 Se1 Se2 Sf0 Sf1 Sf2:Finset α)
    (he0:1<=Se0.card) (hf0:3<=Sf0.card)
    (he1:5<=Se1.card) (hf1:5<=Sf1.card)
    (he2:5<=Se2.card) (hf2:3<=Sf2.card) :
    ∃ e0∈Se0,∃ f0∈Sf0,∃ e1∈Se1,∃ f1∈Sf1,∃ e2∈Se2,∃ f2∈Sf2,
      e0≠e1/\e0≠e2/\e1≠e2 /\
      f0≠f1/\f1≠f2 /\
      e0≠f0/\e0≠f1/\e1≠f0/\e1≠f1/\e1≠f2/\e2≠f0/\e2≠f1/\e2≠f2:=by
  obtain ⟨e0,he0m⟩:=card_pos.mp (by omega:0<Se0.card)
  have hSf0':2<=(Sf0.erase e0).card:=by have:=cEg Sf0 e0;omega
  obtain ⟨x,hx⟩:=card_pos.mp (by omega:0<(Sf0.erase e0).card)
  obtain ⟨y,hy,hy_ne⟩:=exSd (s:=Sf0.erase e0) (t:={x}) (by simp;omega)
  have hxy:x≠y:=fun h=>hy_ne (by simp [h])
  have hx_f0:x∈Sf0:=mem_of_mem_erase hx;have hx_ne:x≠e0:=(mem_erase.mp hx).1;have hy_f0:y∈Sf0:=mem_of_mem_erase hy;have hy_ne0:y≠e0:=(mem_erase.mp hy).1;obtain ⟨f0,hf0m,hf0_ne,hunion4⟩ :
      ∃ f0∈Sf0,f0≠e0/\4<=((Se2 \ {e0,f0})∪Sf2).card:=by
    by_cases h1:4<=((Se2 \ {e0,x})∪Sf2).card
    . exact ⟨x,hx_f0,hx_ne,h1⟩
    . refine ⟨y,hy_f0,hy_ne0,?_⟩
      have hCx:3<=(Se2 \ {e0,x}).card:=by
        have:=cSg Se2 {e0,x};have:=cP2 e0 x;omega
      have hsub:Se2 \ {e0,x}⊆Sf2:=by
        by_contra hns
        obtain ⟨w,hwC,hwD⟩:=not_subset.mp hns;have hi:insert w Sf2⊆(Se2 \ {e0,x})∪Sf2 :=
          insert_subset_iff.mpr ⟨mem_union_left _ hwC,subset_union_right⟩
        have hc:=card_le_card hi;rw [card_insert_of_notMem hwD] at hc;omega
      have hCx_le3:(Se2 \ {e0,x}).card<=3:=by
        have:=card_le_card (subset_union_left (s₁:=Se2 \ {e0,x}) (s₂:=Sf2));omega
      have q151:x∈Se2:=by
        by_contra hnx
        have hsub2:Se2.erase e0⊆Se2 \ {e0,x}:=fun w hw=>by
          rcases mem_erase.mp hw with ⟨hne,hm⟩;exact mem_sdiff.mpr ⟨hm,by simp only [mem_insert,mem_singleton,not_or];exact ⟨hne,fun h=>hnx (h▸hm)⟩⟩
        have:=card_le_card hsub2;have:=cEg Se2 e0;omega
      have q152:x∉Sf2:=by
        intro hxSf;have hle:(Se2 \ {e0,x}).card+1<=Sf2.card:=by
          have:insert x (Se2 \ {e0,x})⊆Sf2:=insert_subset_iff.mpr ⟨hxSf,hsub⟩
          have hc:=card_le_card this;rw [card_insert_of_notMem (by simp)] at hc;exact hc
        have hc2:Sf2.card<=((Se2 \ {e0,x})∪Sf2).card:=card_le_card subset_union_right;omega
      have q153:x∈Se2 \ {e0,y} :=
        mem_sdiff.mpr ⟨q151,by simp [hx_ne,hxy]⟩
      have hi:insert x Sf2⊆(Se2 \ {e0,y})∪Sf2 :=
        insert_subset_iff.mpr ⟨mem_union_left _ q153,subset_union_right⟩
      have hc:=card_le_card hi;rw [card_insert_of_notMem q152] at hc;omega
  obtain ⟨e1,he1m,f1,hf1m,e2,he2m,f2,hf2m,h12,h13,h14,h23,h24,h34⟩ :=
    sdr4
      (R0:=Se1 \ {e0,f0}) (R1:=Sf1 \ {e0,f0}) (R2:=Se2 \ {e0,f0}) (R3:=Sf2)
      (by have:=cSg Se1 {e0,f0};have:=cP2 e0 f0;omega)
      (by have:=cSg Sf1 {e0,f0};have:=cP2 e0 f0;omega)
      (by have:=cSg Se2 {e0,f0};have:=cP2 e0 f0;omega)
      hf2 hunion4
  rcases mem_sdiff.mp he1m with ⟨he1S,he1N⟩;rcases mem_sdiff.mp hf1m with ⟨hf1S,hf1N⟩;rcases mem_sdiff.mp he2m with ⟨he2S,he2N⟩;simp only [mem_insert,mem_singleton,not_or] at he1N hf1N he2N;exact ⟨e0,he0m,f0,hf0m,e1,he1S,f1,hf1S,e2,he2S,f2,hf2m,
    (Ne.symm he1N.1),(Ne.symm he2N.1),h13,
    (Ne.symm hf1N.2),h24,
    Ne.symm hf0_ne,(Ne.symm hf1N.1),he1N.2,h12,h14,he2N.2,Ne.symm h23,h34⟩
theorem ct4 {α:Type*} [DecidableEq α]
    (Se0 Se1 Se2 Se3 Sf0 Sf1 Sf2 Sf3:Finset α)
    (he0:3<=Se0.card) (he1:4<=Se1.card) (he2:6<=Se2.card) (he3:5<=Se3.card)
    (hf0:3<=Sf0.card) (hf1:4<=Sf1.card) (hf2:4<=Sf2.card) (hf3:4<=Sf3.card) :
    ∃ ce cf:ℕ->α,
      VCC 4 ce cf /\
      ce 0∈Se0/\ce 1∈Se1/\ce 2∈Se2/\ce 3∈Se3 /\
      cf 0∈Sf0/\cf 1∈Sf1/\cf 2∈Sf2/\cf 3∈Sf3 /\
      cf 0≠cf 3:=by
  have q71:∀ e0∈Se0,∀ f0∈Sf0,e0≠f0 ->
      3<=((Se1 \ {e0,f0})∪(Sf1 \ {e0,f0})).card ->
      ∃ ce cf:ℕ->α,VCC 4 ce cf /\
        ce 0∈Se0/\ce 1∈Se1/\ce 2∈Se2/\ce 3∈Se3 /\
        cf 0∈Sf0/\cf 1∈Sf1/\cf 2∈Sf2/\cf 3∈Sf3/\cf 0≠cf 3:=by
    intro e0 he0m f0 hf0m he0f0 hunion3;let Se':ℕ->Finset α:=fun k =>
      if k=0 then Se1 \ {e0,f0} else if k=1 then Se2 \ {e0,f0} else Se3
    let Sf':ℕ->Finset α:=fun k =>
      if k=0 then Sf1 \ {e0,f0} else if k=1 then Sf2 else Sf3.erase f0
    obtain ⟨ce',cf',hcat',hce'm,hcf'm⟩:=c5b (n:=3) (by decide) Se' Sf'
      (by dsimp only [Se'];rw [if_pos rfl];have:=cSg Se1 {e0,f0};have:=cP2 e0 f0;omega)
      (by dsimp only [Se'];rw [if_neg (by omega),if_pos rfl];have:=cSg Se2 {e0,f0};have:=cP2 e0 f0;omega)
      (by intro k hk2 hk3;dsimp only [Se'];rw [if_neg (by omega),if_neg (by omega)];exact he3)
      (by dsimp only [Sf'];rw [if_pos rfl];have:=cSg Sf1 {e0,f0};have:=cP2 e0 f0;omega)
      (by intro k hk1 hk2;dsimp only [Sf'];rw [if_neg (by omega),if_pos (by omega)];exact hf2)
      (by dsimp only [Sf'];rw [if_neg (by omega),if_neg (by omega)];have:=cEg Sf3 f0;omega)
      (by dsimp only [Se',Sf'];rw [if_pos rfl,if_pos rfl];exact hunion3)
    have hce'0:ce' 0∈Se1 \ {e0,f0}:=by have h:=hce'm 0 (by decide);dsimp only [Se'] at h;simpa only [ite_true] using h
    have hce'1:ce' 1∈Se2 \ {e0,f0}:=by have h:=hce'm 1 (by decide);dsimp only [Se'] at h;rwa [if_neg (by decide),if_pos rfl] at h
    have hce'2:ce' 2∈Se3:=by have h:=hce'm 2 (by decide);dsimp only [Se'] at h;rwa [if_neg (by decide),if_neg (by decide)] at h
    have hcf'0:cf' 0∈Sf1 \ {e0,f0}:=by have h:=hcf'm 0 (by decide);dsimp only [Sf'] at h;simpa only [ite_true] using h
    have hcf'1:cf' 1∈Sf2:=by have h:=hcf'm 1 (by decide);dsimp only [Sf'] at h;rwa [if_neg (by decide),if_pos rfl] at h
    have hcf'2:cf' 2∈Sf3.erase f0:=by have h:=hcf'm 2 (by decide);dsimp only [Sf'] at h;rwa [if_neg (by decide),if_neg (by decide)] at h
    have hce'0:=mem_sdiff.mp hce'0;have hce'1:=mem_sdiff.mp hce'1;have hcf'0:=mem_sdiff.mp hcf'0;have hcf'2:=mem_erase.mp hcf'2;have h1n:=hce'0.2;have h2n:=hce'1.2;have hf1n:=hcf'0.2;simp only [mem_insert,mem_singleton,not_or] at h1n h2n hf1n;let ce:ℕ->α:=fun k=>if k=0 then e0 else ce' (k - 1)
    let cf:ℕ->α:=fun k=>if k=0 then f0 else cf' (k - 1)
    refine ⟨ce,cf,⟨?_,?_,?_⟩,he0m,hce'0.1,hce'1.1,hce'2,hf0m,hcf'0.1,hcf'1,hcf'2.2,Ne.symm hcf'2.1⟩
    . intro i j hi hj hne h1 h2;dsimp only [ce]
      by_cases hi0:i=0
      . subst hi0;rw [if_pos rfl,if_neg (Ne.symm hne)]
        have hj12:j - 1=0\/j - 1=1:=by omega
        rcases hj12 with h|h<;>rw [h];exact Ne.symm h1n.1;exact Ne.symm h2n.1
      . rw [if_neg hi0]
        by_cases hj0:j=0
        . subst hj0;rw [if_pos rfl]
          have hi12:i - 1=0\/i - 1=1:=by omega
          rcases hi12 with h|h<;>rw [h];exact h1n.1;exact h2n.1
        . rw [if_neg hj0];exact hcat'.1 (i - 1) (j - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    . intro i j hi hj had;dsimp only [cf]
      by_cases hi0:i=0
      . subst hi0;rw [if_pos rfl,if_neg (by omega)]
        have hjm:j - 1=0:=(by omega);rw [hjm];exact Ne.symm hf1n.2
      . rw [if_neg hi0]
        by_cases hj0:j=0
        . subst hj0;rw [if_pos rfl]
          have him:i - 1=0:=(by omega);rw [him];exact hf1n.2
        . rw [if_neg hj0];exact hcat'.2.1 (i - 1) (j - 1) (by omega) (by omega) (by omega)
    . intro i j hi hj h1 h2;dsimp only [ce,cf]
      by_cases hi0:i=0
      . subst hi0;rw [if_pos rfl]
        by_cases hj0:j=0
        . subst hj0;rw [if_pos rfl];exact he0f0
        . rw [if_neg hj0];have hjm:j - 1=0:=(by omega);rw [hjm];exact Ne.symm hf1n.1
      . rw [if_neg hi0]
        by_cases hj0:j=0
        . subst hj0;rw [if_pos rfl]
          have hi12:i - 1=0\/i - 1=1:=by omega
          rcases hi12 with h|h<;>rw [h];exact h1n.2;exact h2n.2
        . rw [if_neg hj0];exact hcat'.2.2 (i - 1) (j - 1) (by omega) (by omega) (by omega) (by omega)
  by_cases hU5:5<=(Se1∪Sf1).card
  . obtain ⟨e0,he0m⟩:=card_pos.mp (by omega:0<Se0.card)
    obtain ⟨f0,hf0m,hf0ne⟩:=exSd (s:=Sf0) (t:={e0}) (by simp;omega)
    have hu:(Se1 \ {e0,f0})∪(Sf1 \ {e0,f0})=(Se1∪Sf1) \ {e0,f0}:=(union_sdiff_distrib _ _ _).symm;refine q71 e0 he0m f0 hf0m (fun h=>hf0ne (by simp [h])) ?_
    rw [hu];have:=cSg (Se1∪Sf1) {e0,f0};have:=cP2 e0 f0;omega
  have q108:Se1.card=4:=by
    have:=card_le_card (subset_union_left (s₁:=Se1) (s₂:=Sf1));omega
  have hU_eq:Se1∪Sf1=Se1 :=
    (eq_of_subset_of_card_le subset_union_left (by omega)).symm
  have hSf1_eq:Sf1=Se1 :=
    eq_of_subset_of_card_le (by rw [←hU_eq];exact subset_union_right) (by omega)
  by_cases q57:Se0⊆Se1
  . by_cases q41:Sf0⊆Se1
    ·
      obtain ⟨e0,he0m,f0,hf0m,he0f0,hunion4⟩ :
          ∃ e0∈Se0,∃ f0∈Sf0,e0≠f0/\4<=((Se3 \ (Se1 \ {e0,f0}))∪(Sf3.erase f0)).card:=by
        by_cases q109:Se1⊆Se3
        . obtain ⟨e0,he0m⟩:=card_pos.mp (by omega:0<Se0.card)
          obtain ⟨f0,hf0m,hf0ne⟩:=exSd (s:=Sf0) (t:={e0}) (by simp;omega)
          refine ⟨e0,he0m,f0,hf0m,fun h=>hf0ne (by simp [h]),?_⟩
          have hf0_in:f0∈Se3 \ (Se1 \ {e0,f0}) :=
            mem_sdiff.mpr ⟨q109 (q41 hf0m),by simp⟩
          have q154:Sf3⊆(Se3 \ (Se1 \ {e0,f0}))∪(Sf3.erase f0):=fun z hz=>by
            by_cases hzf:z=f0
            . exact mem_union_left _ (hzf▸hf0_in)
            . exact mem_union_right _ (mem_erase.mpr ⟨hzf,hz⟩)
          exact hf3.trans (card_le_card q154)
        . obtain ⟨c,hcU,q155⟩:=not_subset.mp q109
          have h1:2<=(Se0.erase c).card:=by have:=cEg Se0 c;omega
          have h2:2<=(Sf0.erase c).card:=by have:=cEg Sf0 c;omega
          obtain ⟨e0,he0e⟩:=card_pos.mp (by omega:0<(Se0.erase c).card)
          obtain ⟨f0,hf0e,hf0ne⟩:=exSd (s:=Sf0.erase c) (t:={e0}) (by simp;omega)
          rcases mem_erase.mp he0e with ⟨he0c,he0m⟩;rcases mem_erase.mp hf0e with ⟨hf0c,hf0m⟩;refine ⟨e0,he0m,f0,hf0m,fun h=>hf0ne (by simp [h]),?_⟩
          have q72:(Se1 \ {e0,f0}).card=2:=by
            have hsub:({e0,f0}:Finset α)⊆Se1:=by
              intro z hz;simp only [mem_insert,mem_singleton] at hz;rcases hz with rfl|rfl;exact q57 he0m;exact q41 hf0m
            rw [card_sdiff,inter_eq_left.mpr hsub,q108,
                card_pair (fun h=>hf0ne (by simp [h]))]
          have hcE1:c∈Se1 \ {e0,f0} :=
            mem_sdiff.mpr ⟨hcU,by simp [Ne.symm he0c,Ne.symm hf0c]⟩
          have hinter_le1:(Se3∩(Se1 \ {e0,f0})).card<=1:=by
            have hsub:Se3∩(Se1 \ {e0,f0})⊆(Se1 \ {e0,f0}).erase c:=fun z hz =>
              mem_erase.mpr ⟨fun h=>q155 (h▸(mem_inter.mp hz).1),(mem_inter.mp hz).2⟩
            have hc1:=card_le_card hsub;rw [card_erase_of_mem hcE1,q72] at hc1;exact hc1
          have q156:4<=(Se3 \ (Se1 \ {e0,f0})).card:=by
            have:=card_sdiff_add_card_inter Se3 (Se1 \ {e0,f0});omega
          exact q156.trans (card_le_card subset_union_left)
      let E1:=Se1 \ {e0,f0};have q72:E1.card=2:=by
        have hsub:({e0,f0}:Finset α)⊆Se1:=by
          intro z hz;simp only [mem_insert,mem_singleton] at hz;rcases hz with rfl|rfl;exact q57 he0m;exact q41 hf0m
        dsimp only [E1];rw [card_sdiff,inter_eq_left.mpr hsub,q108,card_pair he0f0]
      obtain ⟨e1,f1,he1f1,hE1_eq⟩:=card_eq_two.mp q72;have he1_in:e1∈E1:=by rw [hE1_eq];simp
      have hf1_in:f1∈E1:=by rw [hE1_eq];simp
      rcases mem_sdiff.mp he1_in with ⟨he1S,he1N⟩;rcases mem_sdiff.mp hf1_in with ⟨hf1S,hf1N⟩;simp only [mem_insert,mem_singleton,not_or] at he1N hf1N;obtain ⟨e2,he2m,f2,hf2m,e3,he3m,f3,hf3m,h2f2,h23,h2f3,hf2e3,hf2f3,h3f3⟩ :=
        sdr4
          (R0:=Se2 \ Se1) (R1:=Sf2 \ E1) (R2:=Se3 \ E1) (R3:=Sf3.erase f0)
          (by have:=cSg Se2 Se1;omega)
          (by have:=cSg Sf2 E1;omega)
          (by have:=cSg Se3 E1;omega)
          (by have:=cEg Sf3 f0;omega)
          hunion4
      rcases mem_sdiff.mp he2m with ⟨he2S,he2N⟩;rcases mem_sdiff.mp hf2m with ⟨hf2S,hf2N⟩;rcases mem_sdiff.mp he3m with ⟨he3S,he3N⟩;rcases mem_erase.mp hf3m with ⟨q157,hf3S⟩;rw [hE1_eq] at hf2N he3N;simp only [mem_insert,mem_singleton,not_or] at hf2N he3N;have q110:e2≠e0:=fun h=>he2N (h▸q57 he0m)
      have q158:e2≠f0:=fun h=>he2N (h▸q41 hf0m)
      have q111:e2≠e1:=fun h=>he2N (h▸he1S)
      have q159:e2≠f1:=fun h=>he2N (h▸hf1S)
      let ce:ℕ->α:=fun k=>if k=0 then e0 else if k=1 then e1 else if k=2 then e2 else e3
      let cf:ℕ->α:=fun k=>if k=0 then f0 else if k=1 then f1 else if k=2 then f2 else f3
      refine ⟨ce,cf,⟨?_,?_,?_⟩,he0m,he1S,he2S,he3S,hf0m,hSf1_eq▸hf1S,hf2S,hf3S,Ne.symm q157⟩
      . intro i j hi hj hne h1 h2
        have:i=0\/i=1\/i=2\/i=3:=by omega
        have:j=0\/j=1\/j=2\/j=3:=by omega
        rcases ‹i=0\/_› with rfl|rfl|rfl|rfl <;> rcases ‹j=0\/_› with rfl|rfl|rfl|rfl <;> first|omega|(dsimp only [ce];exact (Ne.symm he1N.1))|(dsimp only [ce];exact he1N.1) |(dsimp only [ce];exact Ne.symm q110)|(dsimp only [ce];exact q110) |(dsimp only [ce];exact Ne.symm q111)|(dsimp only [ce];exact q111) |(dsimp only [ce];exact (Ne.symm he3N.1))|(dsimp only [ce];exact he3N.1) |(dsimp only [ce];exact h23)|(dsimp only [ce];exact h23.symm)
      . intro i j hi hj had
        have:i=0\/i=1\/i=2\/i=3:=by omega
        have:j=0\/j=1\/j=2\/j=3:=by omega
        rcases ‹i=0\/_› with rfl|rfl|rfl|rfl <;> rcases ‹j=0\/_› with rfl|rfl|rfl|rfl <;> first|omega|(dsimp only [cf];exact (Ne.symm hf1N.2))|(dsimp only [cf];exact hf1N.2) |(dsimp only [cf];exact (Ne.symm hf2N.2))|(dsimp only [cf];exact hf2N.2) |(dsimp only [cf];exact hf2f3)|(dsimp only [cf];exact hf2f3.symm)
      . intro i j hi hj h1 h2
        have:i=0\/i=1\/i=2\/i=3:=by omega
        have:j=0\/j=1\/j=2\/j=3:=by omega
        rcases ‹i=0\/_› with rfl|rfl|rfl|rfl <;> rcases ‹j=0\/_› with rfl|rfl|rfl|rfl <;> first|omega|(dsimp only [ce,cf];exact he0f0)|(dsimp only [ce,cf];exact (Ne.symm hf1N.1)) |(dsimp only [ce,cf];exact he1N.2)|(dsimp only [ce,cf];exact he1f1) |(dsimp only [ce,cf];exact (Ne.symm hf2N.1))|(dsimp only [ce,cf];exact q158) |(dsimp only [ce,cf];exact q159)|(dsimp only [ce,cf];exact h2f2) |(dsimp only [ce,cf];exact h2f3)|(dsimp only [ce,cf];exact he3N.2) |(dsimp only [ce,cf];exact hf2e3.symm)|(dsimp only [ce,cf];exact h3f3)
    ·
      obtain ⟨f0,hf0m,hf0_not⟩:=not_subset.mp q41;obtain ⟨e0,he0m,he0ne⟩:=exSd (s:=Se0) (t:={f0}) (by simp;omega)
      refine q71 e0 he0m f0 hf0m (fun h=>he0ne (by simp [h])) ?_
      have hsub:Se1.erase e0⊆(Se1 \ {e0,f0})∪(Sf1 \ {e0,f0}):=fun z hz=>by
        rcases mem_erase.mp hz with ⟨hne,hm⟩;exact mem_union_left _ (mem_sdiff.mpr ⟨hm,by simp only [mem_insert,mem_singleton,not_or];exact ⟨hne,fun h=>hf0_not (h▸hm)⟩⟩)
      have:=card_le_card hsub;have:=cEg Se1 e0;omega
  ·
    obtain ⟨e0,he0m,he0_not⟩:=not_subset.mp q57;obtain ⟨f0,hf0m,hf0ne⟩:=exSd (s:=Sf0) (t:={e0}) (by simp;omega)
    refine q71 e0 he0m f0 hf0m (fun h=>hf0ne (by simp [h])) ?_
    have hsub:Se1.erase f0⊆(Se1 \ {e0,f0})∪(Sf1 \ {e0,f0}):=fun z hz=>by
      rcases mem_erase.mp hz with ⟨hne,hm⟩;exact mem_union_left _ (mem_sdiff.mpr ⟨hm,by simp only [mem_insert,mem_singleton,not_or];exact ⟨fun h=>he0_not (h▸hm),hne⟩⟩)
    have:=card_le_card hsub;have:=cEg Se1 f0;omega
def HGAL {V:Type*} (G:SimpleGraph V) (n:ℕ):Prop :=
  ∀ (k:ℕ) (_hk:3<=k),k<n ->
    ∀ w:Fin k->V,Function.Injective w ->
      ¬ (∀ i:Fin k,G.Adj (w i) (w ⟨(i.val+1) % k,Nat.mod_lt _ (by omega)⟩))
def cN6 (i:Fin 6):Fin 6:=⟨(i.val+1) % 6,Nat.mod_lt _ (by decide)⟩
def cP6 (i:Fin 6):Fin 6:=⟨(i.val+5) % 6,Nat.mod_lt _ (by decide)⟩
def cO6 (i:Fin 6):Fin 6:=⟨(i.val+3) % 6,Nat.mod_lt _ (by decide)⟩
def rI6 (i:Fin 6):Fin 6:=⟨(9 - i.val) % 6,Nat.mod_lt _ (by decide)⟩
private lemma cycOpp6_invol (i:Fin 6):cO6 (cO6 i)=i:=by fin_cases i<;>decide
private lemma cycNext6_prev (i:Fin 6):cN6 (cP6 i)=i:=by fin_cases i<;>decide
private lemma cycPrev6_next (i:Fin 6):cP6 (cN6 i)=i:=by fin_cases i<;>decide
private lemma revIdx6_invol (i:Fin 6):rI6 (rI6 i)=i:=by fin_cases i<;>decide
private lemma revIdx6_opp (i:Fin 6):rI6 (cO6 i)=cO6 (rI6 i):=by fin_cases i<;>decide
private lemma revIdx6_prev (i:Fin 6):cP6 (rI6 i)=rI6 (cN6 i):=by fin_cases i<;>decide
structure SC6 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (v:Fin 6->V) where
  C:Finset V
  hC_eq:C=univ.image v
  hvC:∀ i:Fin 6,v i∈C
  hv_inj:Function.Injective v
  hv_adj:∀ i:Fin 6,G.Adj (v i) (v (cN6 i))
  hCNA:∀ i j:Fin 6,i≠j->j≠cN6 i->j≠cP6 i->¬ G.Adj (v i) (v j)
  u:Fin 6->V
  hvu:∀ i:Fin 6,G.Adj (v i) (u i)
  huC:∀ i:Fin 6,u i∉C
  huUq:∀ (i:Fin 6) (w:V),G.Adj (v i) w->w∉C->w=u i
  hu_inj:Function.Injective u
  huNO:∀ i j:Fin 6,j≠cO6 i->¬ G.Adj (u i) (u j)
private lemma exA6 (i j:Fin 6) (hne:i≠j) :
    ∃ (a b:Fin 6) (d:ℕ),
      ((a=i/\b=j)\/(a=j/\b=i))/\1<=d/\d<=3 /\
      (a.val+d) % 6=b.val/\(d=3↔j=cO6 i):=by
  fin_cases i<;>fin_cases j<;>first
   |exact absurd rfl hne
   |exact ⟨_,_,1,Or.inl ⟨rfl,rfl⟩,by decide,by decide,by decide,by decide⟩
   |exact ⟨_,_,1,Or.inr ⟨rfl,rfl⟩,by decide,by decide,by decide,by decide⟩
   |exact ⟨_,_,2,Or.inl ⟨rfl,rfl⟩,by decide,by decide,by decide,by decide⟩
   |exact ⟨_,_,2,Or.inr ⟨rfl,rfl⟩,by decide,by decide,by decide,by decide⟩
   |exact ⟨_,_,3,Or.inl ⟨rfl,rfl⟩,by decide,by decide,by decide,by decide⟩
noncomputable def bSC6 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (hrg:∀ x:V,G.degree x=3) (hgirth:HGAL G 6)
    (v:Fin 6->V) (hv_inj:Function.Injective v)
    (hv_adj:∀ i:Fin 6,G.Adj (v i) (v (cN6 i))) :
    SC6 G v:=by
  let C:Finset V:=univ.image v;have hvC:∀ i:Fin 6,v i∈C:=fun i=>mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have q73:∀ {a d x y:ℕ},d<6->x<=d->y<=d->(a+x) % 6=(a+y) % 6->x=y:=by
    intro a d x y hd hx hy h;omega
  have hCNA:∀ i j:Fin 6,i≠j->j≠cN6 i->j≠cP6 i->¬ G.Adj (v i) (v j):=by
    intro i j hne hnext hprev had;obtain ⟨a,b,d,hab_or,hd1,hd3,hab_eq,_⟩:=exA6 i j hne;have hd2:2<=d:=by
      by_contra hlt;have hd1':d=1:=by omega
      subst hd1';rcases hab_or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      . exact hnext (Fin.ext hab_eq.symm)
      . have h1:cP6 (cN6 a)=a:=cycPrev6_next a
        have h2:cN6 a=b:=Fin.ext hab_eq;exact hprev (by rw [←h2,h1])
    have hadj_ab:G.Adj (v a) (v b):=by
      rcases hab_or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact had;exact had.symm
    let w:Fin (d+1)->V:=fun t=>v ⟨(a.val+t.val) % 6,Nat.mod_lt _ (by decide)⟩
    have hw_inj:Function.Injective w:=fun t1 t2 h =>
      Fin.ext (q73 (by omega) (Nat.lt_succ_iff.mp t1.isLt) (Nat.lt_succ_iff.mp t2.isLt) (congrArg Fin.val (hv_inj h)))
    have hw_adj:∀ t:Fin (d+1),G.Adj (w t) (w ⟨(t.val+1) % (d+1),Nat.mod_lt _ (by omega)⟩):=by
      intro t;by_cases hlast:t.val<d
      . have hmod:(t.val+1) % (d+1)=t.val+1:=Nat.mod_eq_of_lt (by omega)
        dsimp only [w];simp only [hmod];have hstep:=hv_adj ⟨(a.val+t.val) % 6,Nat.mod_lt _ (by decide)⟩
        dsimp only [cN6] at hstep;have hEq:((a.val+t.val) % 6+1) % 6=(a.val+(t.val+1)) % 6:=by rw [Nat.mod_add_mod,Nat.add_assoc]
        convert hstep using 2;exact Fin.ext hEq.symm
      . have ht:t.val=d:=by omega
        have hmod:(t.val+1) % (d+1)=0:=by rw [ht];exact Nat.mod_self _
        have h1:w t=v b:=congrArg v (Fin.ext (by rw [ht];exact hab_eq))
        have h2:w ⟨(t.val+1) % (d+1),Nat.mod_lt _ (by omega)⟩=v a :=
          congrArg v (Fin.ext (by simp [hmod,Nat.mod_eq_of_lt a.isLt]))
        rw [h1,h2];exact hadj_ab.symm
    exact hgirth (d+1) (by omega) (by omega) w hw_inj hw_adj
  have hex_u:∀ i:Fin 6,∃! w:V,G.Adj (v i) w/\w∉C:=by
    intro i;have hnb_C:G.neighborFinset (v i)∩C={v (cP6 i),v (cN6 i)}:=by
      ext w;simp only [mem_inter,mem_neighborFinset,mem_insert,mem_singleton]
      constructor
      . rintro ⟨had,hwC⟩
        obtain ⟨j,_,rfl⟩:=mem_image.mp hwC;by_cases h1:j=cP6 i;. exact Or.inl (congrArg v h1)
        by_cases h2:j=cN6 i;. exact Or.inr (congrArg v h2)
        have hne:i≠j:=fun h=>G.loopless.irrefl _ (h▸had)
        exact absurd had (hCNA i j hne h2 h1)
      . rintro (rfl|rfl)
        . exact ⟨(by have:=hv_adj (cP6 i);rw [cycNext6_prev] at this;exact this.symm),hvC _⟩
        . exact ⟨hv_adj i,hvC _⟩
    have hne_pn:v (cP6 i)≠v (cN6 i):=fun h=>by
      have:=hv_inj h;fin_cases i<;>simp [cP6,cN6] at this
    have q74:(G.neighborFinset (v i) \ C).card=1:=by
      have h1:=card_sdiff_add_card_inter (G.neighborFinset (v i)) C;rw [G.card_neighborFinset_eq_degree,hrg (v i),hnb_C,card_pair hne_pn] at h1;omega
    obtain ⟨w,hw_eq⟩:=card_eq_one.mp q74;refine ⟨w,?_,fun w' ⟨ha',hc'⟩=>?_⟩
    . have hm:w∈G.neighborFinset (v i) \ C:=by rw [hw_eq];exact mem_singleton_self w
      rcases mem_sdiff.mp hm with ⟨h1,h2⟩;exact ⟨(G.mem_neighborFinset _ _).mp h1,h2⟩
    . have hm:w'∈G.neighborFinset (v i) \ C:=mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ha',hc'⟩
      rw [hw_eq] at hm;exact mem_singleton.mp hm
  let u:Fin 6->V:=fun i=>Classical.choose (hex_u i)
  have hvu:∀ i,G.Adj (v i) (u i):=fun i=>(Classical.choose_spec (hex_u i)).1.1
  have huC:∀ i,u i∉C:=fun i=>(Classical.choose_spec (hex_u i)).1.2
  have huUq:∀ i w,G.Adj (v i) w->w∉C->w=u i:=fun i w ha hc=>(Classical.choose_spec (hex_u i)).2 w ⟨ha,hc⟩
  have hu_inj:Function.Injective u:=by
    intro i j huij;by_contra hne
    obtain ⟨a,b,d,hab_or,hd1,hd3,hab_eq,_⟩:=exA6 i j hne;have huab:u a=u b:=by rcases hab_or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact huij;exact huij.symm
    let w:Fin (d+2)->V:=fun t =>
      if ht:t.val<=d then v ⟨(a.val+t.val) % 6,Nat.mod_lt _ (by decide)⟩ else u a
    have hw_inj:Function.Injective w:=by
      intro t1 t2 h;dsimp only [w] at h;by_cases h1:t1.val<=d
      . rw [dif_pos h1] at h
        by_cases h2:t2.val<=d
        . rw [dif_pos h2] at h;exact Fin.ext (q73 (by omega) h1 h2 (congrArg Fin.val (hv_inj h)))
        . rw [dif_neg h2] at h;exact absurd (h▸hvC _) (huC a)
      . rw [dif_neg h1] at h
        by_cases h2:t2.val<=d
        . rw [dif_pos h2] at h;exact absurd (h.symm▸hvC _) (huC a)
        . exact Fin.ext (by omega)
    have hw_adj:∀ t:Fin (d+2),G.Adj (w t) (w ⟨(t.val+1) % (d+2),Nat.mod_lt _ (by omega)⟩):=by
      intro t;by_cases ht1:t.val<d
      . have hmod:(t.val+1) % (d+2)=t.val+1:=Nat.mod_eq_of_lt (by omega)
        dsimp only [w];simp only [hmod];rw [dif_pos (by omega),dif_pos (by omega)]
        have hstep:=hv_adj ⟨(a.val+t.val) % 6,Nat.mod_lt _ (by decide)⟩
        dsimp only [cN6] at hstep;have hEq:((a.val+t.val) % 6+1) % 6=(a.val+(t.val+1)) % 6:=by rw [Nat.mod_add_mod,Nat.add_assoc]
        convert hstep using 2;exact Fin.ext hEq.symm
      . by_cases ht2:t.val=d
        . have hmod:(t.val+1) % (d+2)=d+1:=by rw [ht2];exact Nat.mod_eq_of_lt (by omega)
          dsimp only [w];simp only [hmod];rw [dif_pos (by omega),dif_neg (by omega)]
          have hb':(⟨(a.val+t.val) % 6,Nat.mod_lt _ (by decide)⟩:Fin 6)=b:=Fin.ext (by rw [ht2];exact hab_eq)
          rw [hb',huab];exact hvu b
        . have ht3:t.val=d+1:=by omega
          have hmod:(t.val+1) % (d+2)=0:=by rw [ht3];exact Nat.mod_self _
          dsimp only [w];simp only [hmod];rw [dif_neg (by omega),dif_pos (by omega)]
          have ha':(⟨(a.val+0) % 6,Nat.mod_lt _ (by decide)⟩:Fin 6)=a:=Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
          rw [ha'];exact (hvu a).symm
    exact hgirth (d+2) (by omega) (by omega) w hw_inj hw_adj
  have huNO:∀ i j:Fin 6,j≠cO6 i->¬ G.Adj (u i) (u j):=by
    intro i j hne_opp had;have hne:i≠j:=fun h=>G.loopless.irrefl _ (h▸had)
    obtain ⟨a,b,d,hab_or,hd1,hd3,hab_eq,hd3_iff⟩:=exA6 i j hne;have hd2:d<=2:=by have:d≠3:=fun h=>hne_opp (hd3_iff.mp h);omega
    have q75:G.Adj (u a) (u b):=by rcases hab_or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact had;exact had.symm
    have huab_ne:u a≠u b:=fun h=>by
      have:=hu_inj h;rcases hab_or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact hne this;exact hne this.symm
    let w:Fin (d+3)->V:=fun t =>
      if ht1:t.val<=d then v ⟨(a.val+t.val) % 6,Nat.mod_lt _ (by decide)⟩
      else if ht2:t.val=d+1 then u b else u a
    have hw_inj:Function.Injective w:=by
      intro t1 t2 h;dsimp only [w] at h;by_cases h1:t1.val<=d
      . rw [dif_pos h1] at h
        by_cases h2:t2.val<=d
        . rw [dif_pos h2] at h;exact Fin.ext (q73 (by omega) h1 h2 (congrArg Fin.val (hv_inj h)))
        . rw [dif_neg h2] at h;by_cases h2':t2.val=d+1
          . rw [dif_pos h2'] at h;exact absurd (h▸hvC _) (huC b)
          . rw [dif_neg h2'] at h;exact absurd (h▸hvC _) (huC a)
      . rw [dif_neg h1] at h
        by_cases h1':t1.val=d+1
        . rw [dif_pos h1'] at h;by_cases h2:t2.val<=d
          . rw [dif_pos h2] at h;exact absurd (h.symm▸hvC _) (huC b)
          . rw [dif_neg h2] at h;by_cases h2':t2.val=d+1
            . exact Fin.ext (by omega)
            . rw [dif_neg h2'] at h;exact absurd h.symm huab_ne
        . rw [dif_neg h1'] at h;by_cases h2:t2.val<=d
          . rw [dif_pos h2] at h;exact absurd (h.symm▸hvC _) (huC a)
          . rw [dif_neg h2] at h;by_cases h2':t2.val=d+1
            . rw [dif_pos h2'] at h;exact absurd h huab_ne
            . exact Fin.ext (by omega)
    have hw_adj:∀ t:Fin (d+3),G.Adj (w t) (w ⟨(t.val+1) % (d+3),Nat.mod_lt _ (by omega)⟩):=by
      intro t;by_cases ht1:t.val<d
      . have hmod:(t.val+1) % (d+3)=t.val+1:=Nat.mod_eq_of_lt (by omega)
        dsimp only [w];simp only [hmod];rw [dif_pos (by omega),dif_pos (by omega)]
        have hstep:=hv_adj ⟨(a.val+t.val) % 6,Nat.mod_lt _ (by decide)⟩
        dsimp only [cN6] at hstep;have hEq:((a.val+t.val) % 6+1) % 6=(a.val+(t.val+1)) % 6:=by rw [Nat.mod_add_mod,Nat.add_assoc]
        convert hstep using 2;exact Fin.ext hEq.symm
      . by_cases ht2:t.val=d
        . have hmod:(t.val+1) % (d+3)=d+1:=by rw [ht2];exact Nat.mod_eq_of_lt (by omega)
          dsimp only [w];simp only [hmod];rw [dif_pos (by omega),dif_neg (by omega),dif_pos trivial]
          have hb':(⟨(a.val+t.val) % 6,Nat.mod_lt _ (by decide)⟩:Fin 6)=b:=Fin.ext (by rw [ht2];exact hab_eq)
          rw [hb'];exact hvu b
        . by_cases ht3:t.val=d+1
          . have hmod:(t.val+1) % (d+3)=d+2:=by rw [ht3];exact Nat.mod_eq_of_lt (by omega)
            dsimp only [w];simp only [hmod];rw [dif_neg (by omega),dif_pos ht3,dif_neg (by omega),dif_neg (by omega)]
            exact q75.symm
          . have ht4:t.val=d+2:=by omega
            have hmod:(t.val+1) % (d+3)=0:=by rw [ht4];exact Nat.mod_self _
            dsimp only [w];simp only [hmod];rw [dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
            have ha':(⟨(a.val+0) % 6,Nat.mod_lt _ (by decide)⟩:Fin 6)=a:=Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
            rw [ha'];exact (hvu a).symm
    exact hgirth (d+3) (by omega) (by omega) w hw_inj hw_adj
  exact ⟨C,rfl,hvC,hv_inj,hv_adj,hCNA,u,hvu,huC,huUq,hu_inj,huNO⟩
theorem G6aa {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] {v:Fin 6->V} (geom:SC6 G v) :
    ¬ G.Adj (geom.u 0) (geom.u 2)/\¬ G.Adj (geom.u 1) (geom.u 3) :=
  ⟨geom.huNO 0 2 (by decide),geom.huNO 1 3 (by decide)⟩
abbrev G6V {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] {v:Fin 6->V}
    (geom:SC6 G v):={x:V // x∉geom.C}
def GP6 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {v:Fin 6->V}
    (geom:SC6 G v):SimpleGraph (G6V geom) where
  Adj a b :=
    G.Adj a.val b.val \/
    (a.val=geom.u 0/\b.val=geom.u 2)\/(a.val=geom.u 2/\b.val=geom.u 0) \/
    (a.val=geom.u 1/\b.val=geom.u 3)\/(a.val=geom.u 3/\b.val=geom.u 1)
  symm:=⟨by rintro a b (h|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩)<;>[exact Or.inl h.symm;exact Or.inr (Or.inr (Or.inl ⟨h2,h1⟩));exact Or.inr (Or.inl ⟨h2,h1⟩);exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2,h1⟩)));exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2,h1⟩)))]⟩
  loopless:=⟨by
    intro a h;rcases h with h|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
    . exact G.loopless.irrefl _ h
    . exact absurd (geom.hu_inj (h1.symm.trans h2)) (by decide)
    . exact absurd (geom.hu_inj (h1.symm.trans h2)) (by decide)
    . exact absurd (geom.hu_inj (h1.symm.trans h2)) (by decide)
    . exact absurd (geom.hu_inj (h1.symm.trans h2)) (by decide)⟩
instance instDecidableRelGPrime6 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {v:Fin 6->V}
    (geom:SC6 G v):DecidableRel (GP6 G geom).Adj:=by
  intro a b;unfold GP6;dsimp;infer_instance
def g1E6 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {v:Fin 6->V}
    (geom:SC6 G v):(GP6 G geom).edgeSet :=
  ⟨s(⟨geom.u 0,geom.huC 0⟩,⟨geom.u 2,geom.huC 2⟩),Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
def g2E6 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {v:Fin 6->V}
    (geom:SC6 G v):(GP6 G geom).edgeSet :=
  ⟨s(⟨geom.u 1,geom.huC 1⟩,⟨geom.u 3,geom.huC 3⟩),Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩
theorem G6cl {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {v:Fin 6->V}
    (geom:SC6 G v) :
    Fintype.card (G6V geom)<Fintype.card V:=by
  have hlt:Fintype.card {x:V // x∉geom.C}<Fintype.card V:=by
    rw [Fintype.card_subtype_compl];have hpos:0<Fintype.card {x:V // x∈geom.C} :=
      Fintype.card_pos_iff.mpr ⟨⟨v 0,geom.hvC 0⟩⟩
    have hle:Fintype.card {x:V // x∈geom.C}<=Fintype.card V:=Fintype.card_subtype_le _;omega
  exact hlt
theorem G6d3 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (hrg:∀ x:V,G.degree x=3) {v:Fin 6->V}
    (geom:SC6 G v) (a:G6V geom) :
    (GP6 G geom).degree a<=3:=by
  have q160:∀ (i:Fin 6),a.val=geom.u i->(G.neighborFinset a.val \ geom.C).card<=2:=by
    intro i hai;have hvi:v i∈G.neighborFinset a.val∩geom.C :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hai▸(geom.hvu i).symm),geom.hvC i⟩
    have h1:=card_sdiff_add_card_inter (G.neighborFinset a.val) geom.C;have hpos:1<=(G.neighborFinset a.val∩geom.C).card:=one_le_card.mpr ⟨v i,hvi⟩;rw [G.card_neighborFinset_eq_degree,hrg a.val] at h1;omega
  have q58:∀ (i j:Fin 6),a.val=geom.u i ->
      (∀ b:G6V geom,(GP6 G geom).Adj a b->G.Adj a.val b.val\/b.val=geom.u j) ->
      (GP6 G geom).degree a<=3:=by
    intro i j hai hall;let extra:G6V geom:=⟨geom.u j,geom.huC j⟩;have himg:((GP6 G geom).neighborFinset a \ {extra}).image Subtype.val⊆G.neighborFinset a.val \ geom.C:=by
      intro x hx;obtain ⟨b,hb,rfl⟩:=mem_image.mp hx;rcases mem_sdiff.mp hb with ⟨hnb,hne⟩;have had:=hall b ((GP6 G geom).mem_neighborFinset _ _ |>.mp hnb);rcases had with hG|hEq
      . exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hG,b.2⟩
      . exact absurd (mem_singleton.mpr (Subtype.ext hEq)) hne
    have hle1:((GP6 G geom).neighborFinset a \ {extra}).card<=(G.neighborFinset a.val \ geom.C).card:=by
      rw [←card_image_of_injective _ Subtype.val_injective];exact card_le_card himg
    have hle2:=q160 i hai;have h1:=card_sdiff_add_card_inter ((GP6 G geom).neighborFinset a) {extra};have h2:((GP6 G geom).neighborFinset a∩{extra}).card<=1 :=
      (card_le_card inter_subset_right).trans (by simp)
    rw [(GP6 G geom).card_neighborFinset_eq_degree] at h1;omega
  by_cases h0:a.val=geom.u 0
  . refine q58 0 2 h0 (fun b hb=>?_)
    rcases hb with hG|⟨_,h2⟩|⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩
    . exact Or.inl hG
    . exact Or.inr h2
    . exact absurd (geom.hu_inj (h0.symm.trans h1)) (by decide)
    . exact absurd (geom.hu_inj (h0.symm.trans h1)) (by decide)
    . exact absurd (geom.hu_inj (h0.symm.trans h1)) (by decide)
  by_cases h2:a.val=geom.u 2
  . refine q58 2 0 h2 (fun b hb=>?_)
    rcases hb with hG|⟨h1,_⟩|⟨_,h2'⟩|⟨h1,_⟩|⟨h1,_⟩
    . exact Or.inl hG
    . exact absurd (geom.hu_inj (h2.symm.trans h1)) (by decide)
    . exact Or.inr h2'
    . exact absurd (geom.hu_inj (h2.symm.trans h1)) (by decide)
    . exact absurd (geom.hu_inj (h2.symm.trans h1)) (by decide)
  by_cases h1:a.val=geom.u 1
  . refine q58 1 3 h1 (fun b hb=>?_)
    rcases hb with hG|⟨h',_⟩|⟨h',_⟩|⟨_,h3⟩|⟨h',_⟩
    . exact Or.inl hG
    . exact absurd (geom.hu_inj (h1.symm.trans h')) (by decide)
    . exact absurd (geom.hu_inj (h1.symm.trans h')) (by decide)
    . exact Or.inr h3
    . exact absurd (geom.hu_inj (h1.symm.trans h')) (by decide)
  by_cases h3:a.val=geom.u 3
  . refine q58 3 1 h3 (fun b hb=>?_)
    rcases hb with hG|⟨h',_⟩|⟨h',_⟩|⟨h',_⟩|⟨_,h1'⟩
    . exact Or.inl hG
    . exact absurd (geom.hu_inj (h3.symm.trans h')) (by decide)
    . exact absurd (geom.hu_inj (h3.symm.trans h')) (by decide)
    . exact absurd (geom.hu_inj (h3.symm.trans h')) (by decide)
    . exact Or.inr h1'
  have himg:((GP6 G geom).neighborFinset a).image Subtype.val⊆G.neighborFinset a.val:=by
    intro x hx;obtain ⟨b,hb,rfl⟩:=mem_image.mp hx;rcases (GP6 G geom).mem_neighborFinset _ _ |>.mp hb with hG|⟨ha,_⟩|⟨ha,_⟩|⟨ha,_⟩|⟨ha,_⟩
    . exact (G.mem_neighborFinset _ _).mpr hG
    . exact absurd ha h0
    . exact absurd ha h2
    . exact absurd ha h1
    . exact absurd ha h3
  rw [←(GP6 G geom).card_neighborFinset_eq_degree,
      ← card_image_of_injective _ Subtype.val_injective]
  exact (card_le_card himg).trans (by rw [G.card_neighborFinset_eq_degree,hrg a.val])
private noncomputable def lE6 {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] {v:Fin 6->V}
    (geom:SC6 G v) (e:G.edgeSet) (he:∀ x∈geom.C,x∉(e:Sym2 V)) :
    (GP6 G geom).edgeSet:=by
  let p:=(e:Sym2 V).out;have hp:s(p.1,p.2)=(e:Sym2 V):=Quot.out_eq _;have h1:p.1∉geom.C:=fun h=>he p.1 h (hp▸Sym2.mem_mk_left _ _)
  have h2:p.2∉geom.C:=fun h=>he p.2 h (hp▸Sym2.mem_mk_right _ _)
  have had:G.Adj p.1 p.2:=by have:=e.2;rwa [←hp] at this
  exact ⟨s(⟨p.1,h1⟩,⟨p.2,h2⟩),Or.inl had⟩
private lemma lE6m {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] {v:Fin 6->V}
    (geom:SC6 G v) (e:G.edgeSet) (he:∀ x∈geom.C,x∉(e:Sym2 V))
    (z:G6V geom) :
    z∈(lE6 geom e he:Sym2 (G6V geom))↔z.val∈(e:Sym2 V):=by
  dsimp only [lE6];have hp:s((e:Sym2 V).out.1,(e:Sym2 V).out.2)=(e:Sym2 V):=Quot.out_eq _;conv_rhs=>rw [←hp]
  simp only [Sym2.mem_iff,Subtype.ext_iff]
structure C6F {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {v:Fin 6->V}
    (geom:SC6 G v) (ψ0':(GP6 G geom).edgeSet->Fin 10) where
  E_H:Finset G.edgeSet
  hEH:∀ e:G.edgeSet,e∈E_H↔∀ x∈geom.C,x∉(e:Sym2 V)
  c_out:G.edgeSet->Fin 10
  hcOS:∀ e1∈E_H,∀ e2∈E_H,e1≠e2->c_out e1=c_out e2 ->
    ∀ x∈(e1:Sym2 V),∀ y∈(e2:Sym2 V),x≠y/\¬ G.Adj x y
  A:Fin 6->Finset (Fin 10)
  hAM:∀ (i:Fin 6) (e:G.edgeSet),e∈E_H->geom.u i∈(e:Sym2 V)->c_out e∈A i
  hAC:∀ i:Fin 6,(A i).card=2
  hA02:Disjoint (A 0) (A 2)
  hA13:Disjoint (A 1) (A 3)
  ce:Fin 6->G.edgeSet
  sp:Fin 6->G.edgeSet
  hceE:∀ i:Fin 6,(ce i:Sym2 V)=s(v (cP6 i),v i)
  hspE:∀ i:Fin 6,(sp i:Sym2 V)=s(v i,geom.u i)
  Se':Fin 6->Finset (Fin 10)
  Sf':Fin 6->Finset (Fin 10)
  hSeE:∀ i:Fin 6,Se' i=univ \ (A (cP6 i)∪A i)
  hSeC:∀ i:Fin 6,6<=(Se' i).card
  hSfC:∀ i:Fin 6,4<=(Sf' i).card
  hSfH:∀ i:Fin 6,G.Adj (geom.u i) (geom.u (cO6 i))->5<=(Sf' i).card
  q0':∀ i:Fin 6,Disjoint (A i) (Sf' i)
  hg1M:ψ0' (g1E6 G geom)∈Sf' 0∩Sf' 2
  hg2M:ψ0' (g2E6 G geom)∈Sf' 1∩Sf' 3
  hSeV:∀ (i:Fin 6) (col:Fin 10),col∈Se' i->∀ f∈E_H,col=c_out f ->
    ∀ x∈(ce i:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y
  hSfV:∀ (i:Fin 6) (col:Fin 10),col∈Sf' i->∀ f∈E_H,col=c_out f ->
    ∀ x∈(sp i:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y
noncomputable def bC6F {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (hrg:∀ x:V,G.degree x=3) {v:Fin 6->V}
    (geom:SC6 G v)
    (ψ0':(GP6 G geom).edgeSet->Fin 10)
    (hψ0':SEC (GP6 G geom) ψ0') :
    C6F G geom ψ0':=by
  classical
  let E_H:Finset G.edgeSet:=univ.filter (fun e=>∀ x∈geom.C,x∉(e:Sym2 V))
  let c_out:G.edgeSet->Fin 10:=fun e =>
    if he:∀ x∈geom.C,x∉(e:Sym2 V) then ψ0' (lE6 geom e he) else 0
  have q17:∀ (e:G.edgeSet) (he:∀ x∈geom.C,x∉(e:Sym2 V)),
      c_out e=ψ0' (lE6 geom e he):=fun e he=>dif_pos he
  have q31:∀ (e1 e2:G.edgeSet) (h1:∀ x∈geom.C,x∉(e1:Sym2 V)) (h2:∀ x∈geom.C,x∉(e2:Sym2 V)),
      lE6 geom e1 h1=lE6 geom e2 h2->e1=e2:=by
    intro e1 e2 h1 h2 heq;apply Subtype.ext;apply Sym2.ext;intro z
    by_cases hz:z∈geom.C
    . exact iff_of_false (h1 z hz) (h2 z hz)
    . rw [←lE6m geom e1 h1 ⟨z,hz⟩,←lE6m geom e2 h2 ⟨z,hz⟩,heq]
  have hcOS:∀ e1∈E_H,∀ e2∈E_H,e1≠e2->c_out e1=c_out e2 ->
      ∀ x∈(e1:Sym2 V),∀ y∈(e2:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro e1 he1 e2 he2 hne hcq x hx y hy;have h1:=(mem_filter.mp he1).2;have h2:=(mem_filter.mp he2).2;rw [q17 e1 h1,q17 e2 h2] at hcq;have hxC:x∉geom.C:=fun h=>h1 x h hx
    have hyC:y∉geom.C:=fun h=>h2 y h hy
    have hst:=hψ0' _ _ (fun h=>hne (q31 e1 e2 h1 h2 h)) hcq
      ⟨x,hxC⟩ ((lE6m geom e1 h1 _).mpr hx)
      ⟨y,hyC⟩ ((lE6m geom e2 h2 _).mpr hy)
    exact ⟨fun h=>hst.1 (Subtype.ext h),fun h=>hst.2 (Or.inl h)⟩
  let E_inc:V->Finset G.edgeSet:=fun w=>E_H.filter (fun e=>w∈(e:Sym2 V))
  have hEIc:∀ w:V,w∉geom.C->(E_inc w).card=((G.neighborFinset w) \ geom.C).card:=by
    intro w hwC;refine card_bij (fun e he=>(mem_filter.mp he).2 |> Sym2.mem_iff_exists.mp |>.choose)
      (fun e he=>?_) (fun e1 he1 e2 he2 h=>?_) (fun z hz=>?_)
    . have hw:=(mem_filter.mp he).2
      have hspec:=(Sym2.mem_iff_exists.mp hw).choose_spec;have had:G.Adj w (Sym2.mem_iff_exists.mp hw).choose:=by have h:=e.2;rw [hspec] at h;exact h
      have hnotC:(Sym2.mem_iff_exists.mp hw).choose∉geom.C :=
        fun hc=>(mem_filter.mp (mem_filter.mp he).1).2 _ hc
          (Eq.mp (congrArg (fun (s:Sym2 V)=>(Sym2.mem_iff_exists.mp hw).choose∈s) hspec.symm)
            (Sym2.mem_mk_right w (Sym2.mem_iff_exists.mp hw).choose))
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr had,hnotC⟩
    . have h1:=(Sym2.mem_iff_exists.mp (mem_filter.mp he1).2).choose_spec
      have h2:=(Sym2.mem_iff_exists.mp (mem_filter.mp he2).2).choose_spec;exact Subtype.ext (by rw [h1,h2,h])
    . rcases mem_sdiff.mp hz with ⟨hnb,hzC⟩
      have had:G.Adj w z:=(G.mem_neighborFinset _ _).mp hnb;let e:G.edgeSet:=⟨s(w,z),had⟩;have heH:e∈E_H:=mem_filter.mpr ⟨mem_univ _,fun x hxC hx=>by
        rcases Sym2.mem_iff.mp hx with rfl|rfl;exact hwC hxC;exact hzC hxC⟩
      have heI:e∈E_inc w:=mem_filter.mpr ⟨heH,Sym2.mem_mk_left _ _⟩;refine ⟨e,heI,?_⟩
      have hspec:=(Sym2.mem_iff_exists.mp (mem_filter.mp heI).2).choose_spec;have hne:w≠z:=G.ne_of_adj had;rcases Sym2.eq_iff.mp hspec with ⟨_,hEq⟩|⟨_,hEq⟩
      . exact hEq.symm
      . exact absurd hEq.symm hne
  have hduo:∀ i:Fin 6,((G.neighborFinset (geom.u i)) \ geom.C).card=2:=by
    intro i;have hinter:G.neighborFinset (geom.u i)∩geom.C={v i}:=by
      ext w;simp only [mem_inter,mem_neighborFinset,mem_singleton]
      constructor
      . rintro ⟨had,hwC⟩
        obtain ⟨j,_,rfl⟩:=mem_image.mp (geom.hC_eq▸hwC);have:geom.u i=geom.u j:=geom.huUq j (geom.u i) had.symm (geom.huC i)
        exact congrArg v (geom.hu_inj this).symm
      . rintro rfl;exact ⟨(geom.hvu i).symm,geom.hvC i⟩
    have h1:=card_sdiff_add_card_inter (G.neighborFinset (geom.u i)) geom.C;rw [G.card_neighborFinset_eq_degree,hrg (geom.u i),hinter,card_singleton] at h1;omega
  let A:Fin 6->Finset (Fin 10):=fun i=>(E_inc (geom.u i)).image c_out
  have hAC:∀ i:Fin 6,(A i).card=2:=by
    intro i;dsimp only [A];rw [card_image_of_injOn,hEIc (geom.u i) (geom.huC i),hduo i];intro e1 he1 e2 he2 hcq;by_contra hne;exact (hcOS e1 (mem_filter.mp he1).1 e2 (mem_filter.mp he2).1 hne hcq
      (geom.u i) (mem_filter.mp he1).2 (geom.u i) (mem_filter.mp he2).2).1 rfl
  have q42:∀ (i j:Fin 6),i≠j->¬ G.Adj (geom.u i) (geom.u j) ->
      (GP6 G geom).Adj ⟨geom.u i,geom.huC i⟩ ⟨geom.u j,geom.huC j⟩->Disjoint (A i) (A j):=by
    intro i j hne_ij hnoG had';rw [Finset.disjoint_left];intro col h1 h2;obtain ⟨e1,he1,rfl⟩:=mem_image.mp h1;obtain ⟨e2,he2,hcq⟩:=mem_image.mp h2;have hf1:=(mem_filter.mp (mem_filter.mp he1).1).2;have hf2:=(mem_filter.mp (mem_filter.mp he2).1).2;have hne:e1≠e2:=by
      intro heq;subst heq;obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp (mem_filter.mp he1).2;rcases Sym2.mem_iff.mp (hw▸(mem_filter.mp he2).2) with h|rfl
      . exact hne_ij (geom.hu_inj h.symm)
      . exact hnoG (by have h:=e1.2;rw [hw] at h;exact h)
    rw [q17 e1 hf1,q17 e2 hf2] at hcq;exact (hψ0' _ _ (fun h=>hne (q31 e1 e2 hf1 hf2 h)) hcq.symm
      ⟨geom.u i,geom.huC i⟩ ((lE6m geom e1 hf1 _).mpr (mem_filter.mp he1).2)
      ⟨geom.u j,geom.huC j⟩ ((lE6m geom e2 hf2 _).mpr (mem_filter.mp he2).2)).2 had'
  have hA02:Disjoint (A 0) (A 2) :=
    q42 0 2 (by decide) (G6aa geom).1 (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hA13:Disjoint (A 1) (A 3) :=
    q42 1 3 (by decide) (G6aa geom).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  let ce:Fin 6->G.edgeSet:=fun i =>
    ⟨s(v (cP6 i),v i),by have:=geom.hv_adj (cP6 i);rwa [cycNext6_prev] at this⟩
  let sp:Fin 6->G.edgeSet:=fun i=>⟨s(v i,geom.u i),geom.hvu i⟩
  let E_conf:G.edgeSet->Finset G.edgeSet:=fun e =>
    E_H.filter (fun f=>∃ x∈(e:Sym2 V),∃ y∈(f:Sym2 V),x=y\/G.Adj x y)
  let Se':Fin 6->Finset (Fin 10):=fun i=>univ \ (A (cP6 i)∪A i)
  let Sf':Fin 6->Finset (Fin 10):=fun i=>univ \ ((E_conf (sp i)).image c_out)
  have hSeC:∀ i:Fin 6,6<=(Se' i).card:=by
    intro i;dsimp only [Se'];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];have h1:=card_union_le (A (cP6 i)) (A i);rw [hAC,hAC] at h1;omega
  have q112:∀ i:Fin 6,E_conf (sp i)⊆((G.neighborFinset (geom.u i)) \ geom.C).biUnion (fun w=>E_inc w):=by
    intro i f hf;rcases mem_filter.mp hf with ⟨hfH,x,hx,y,hy,hxy⟩;have hyC:y∉geom.C:=fun h=>(mem_filter.mp hfH).2 y h hy
    have q76:geom.u i∈(f:Sym2 V)\/G.Adj (geom.u i) y:=by
      dsimp only [sp] at hx;rcases Sym2.mem_iff.mp hx with rfl|rfl
      . rcases hxy with rfl|had
        . exact absurd (geom.hvC i) hyC
        . left;rwa [←geom.huUq i y had hyC]
      . rcases hxy with rfl|had;exact Or.inl hy;exact Or.inr had
    rcases q76 with huf|had
    . obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp huf
      have huw:G.Adj (geom.u i) w:=by have h:=f.2;rw [hw] at h;exact h
      have hwC:w∉geom.C:=fun h=>(mem_filter.mp hfH).2 w h (hw▸Sym2.mem_mk_right _ _)
      exact mem_biUnion.mpr ⟨w,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr huw,hwC⟩,
        mem_filter.mpr ⟨hfH,hw▸Sym2.mem_mk_right _ _⟩⟩
    . exact mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr had,hyC⟩,
        mem_filter.mpr ⟨hfH,hy⟩⟩
  have hSfC:∀ i:Fin 6,4<=(Sf' i).card:=by
    intro i;have hccf:(E_conf (sp i)).card<=6:=by
      calc (E_conf (sp i)).card
         <=(((G.neighborFinset (geom.u i)) \ geom.C).biUnion (fun w=>E_inc w)).card :=
            card_le_card (q112 i)
        _<=∑ w∈(G.neighborFinset (geom.u i)) \ geom.C,(E_inc w).card:=card_biUnion_le
        _<=∑ _w∈(G.neighborFinset (geom.u i)) \ geom.C,3:=sum_le_sum fun w hw=>by
            rw [hEIc w (mem_sdiff.mp hw).2];have h1:=card_le_card (sdiff_subset (s:=G.neighborFinset w) (t:=geom.C));rw [G.card_neighborFinset_eq_degree,hrg w] at h1;exact h1
        _=((G.neighborFinset (geom.u i)) \ geom.C).card * 3:=by simp
        _=6:=by rw [hduo i]
    have himg:((E_conf (sp i)).image c_out).card<=6:=card_image_le.trans hccf;dsimp only [Sf'];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  have hSfH:∀ i:Fin 6,G.Adj (geom.u i) (geom.u (cO6 i))->5<=(Sf' i).card:=by
    intro i hch;have q113:geom.u (cO6 i)∈(G.neighborFinset (geom.u i)) \ geom.C :=
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hch,geom.huC (cO6 i)⟩
    have hccf:(E_conf (sp i)).card<=5:=by
      calc (E_conf (sp i)).card
         <=(((G.neighborFinset (geom.u i)) \ geom.C).biUnion (fun w=>E_inc w)).card :=
            card_le_card (q112 i)
        _<=∑ w∈(G.neighborFinset (geom.u i)) \ geom.C,(E_inc w).card:=card_biUnion_le
        _=(E_inc (geom.u (cO6 i))).card +
              ∑ w∈((G.neighborFinset (geom.u i)) \ geom.C).erase (geom.u (cO6 i)),(E_inc w).card :=
            (add_sum_erase _ _ q113).symm
        _<=2+(((G.neighborFinset (geom.u i)) \ geom.C).erase (geom.u (cO6 i))).card * 3:=by
            have h1:(E_inc (geom.u (cO6 i))).card=2:=by
              rw [hEIc _ (geom.huC _),hduo]
            have h2:∑ w∈((G.neighborFinset (geom.u i)) \ geom.C).erase (geom.u (cO6 i)),(E_inc w).card <=
                ∑ _w∈((G.neighborFinset (geom.u i)) \ geom.C).erase (geom.u (cO6 i)),3 :=
              sum_le_sum fun w hw=>by
                rw [hEIc w (mem_sdiff.mp (mem_of_mem_erase hw)).2];have h3:=card_le_card (sdiff_subset (s:=G.neighborFinset w) (t:=geom.C));rw [G.card_neighborFinset_eq_degree,hrg w] at h3;exact h3
            rw [sum_const,smul_eq_mul] at h2;omega
        _=5:=by rw [card_erase_of_mem q113,hduo i]
    have himg:((E_conf (sp i)).image c_out).card<=5:=card_image_le.trans hccf;dsimp only [Sf'];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  have q0':∀ i:Fin 6,Disjoint (A i) (Sf' i):=by
    intro i;rw [Finset.disjoint_left];intro col hA hSf;obtain ⟨f,hf,rfl⟩:=mem_image.mp hA;rcases mem_filter.mp hf with ⟨hfH,huf⟩;have hconf:f∈E_conf (sp i) :=
      mem_filter.mpr ⟨hfH,geom.u i,Sym2.mem_mk_right _ _,geom.u i,huf,Or.inl rfl⟩
    exact (mem_sdiff.mp hSf).2 (mem_image.mpr ⟨f,hconf,rfl⟩)
  have q20:∀ (g:(GP6 G geom).edgeSet) (i j:Fin 6),¬ G.Adj (geom.u i) (geom.u j) ->
      (g:Sym2 (G6V geom))=s(⟨geom.u i,geom.huC i⟩,⟨geom.u j,geom.huC j⟩) ->
      ψ0' g∈Sf' i:=by
    intro g i j hnoG hg_eq;refine mem_sdiff.mpr ⟨mem_univ _,fun himg=>?_⟩
    obtain ⟨f,hf,hcq⟩:=mem_image.mp himg;rcases mem_filter.mp hf with ⟨hfH,x,hx,y,hy,hxy⟩;have hfC:=(mem_filter.mp hfH).2;have hyC:y∉geom.C:=fun h=>hfC y h hy
    rw [q17 f hfC] at hcq;have hne':lE6 geom f hfC≠g:=by
      intro heq;have hmi:⟨geom.u i,geom.huC i⟩∈(lE6 geom f hfC:Sym2 (G6V geom)):=by
        rw [heq,hg_eq];exact Sym2.mem_mk_left _ _
      have hmj:⟨geom.u j,geom.huC j⟩∈(lE6 geom f hfC:Sym2 (G6V geom)):=by
        rw [heq,hg_eq];exact Sym2.mem_mk_right _ _
      have hui:=(lE6m geom f hfC _).mp hmi;have huj:=(lE6m geom f hfC _).mp hmj;have hu_ne:geom.u i≠geom.u j:=by
        intro h;have h1:=g.2;rw [hg_eq] at h1;have hsub:(⟨geom.u i,geom.huC i⟩:G6V geom)=⟨geom.u j,geom.huC j⟩:=Subtype.ext h;rw [hsub] at h1;exact (GP6 G geom).loopless.irrefl _ h1
      obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp hui;rcases Sym2.mem_iff.mp (hw▸huj) with h|rfl
      . exact hu_ne h.symm
      . exact hnoG (by have h:=f.2;rw [hw] at h;exact h)
    have hst:=hψ0' _ _ hne' hcq
      ⟨y,hyC⟩ ((lE6m geom f hfC _).mpr hy)
      ⟨geom.u i,geom.huC i⟩ (hg_eq▸Sym2.mem_mk_left _ _)
    dsimp only [sp] at hx;rcases Sym2.mem_iff.mp hx with rfl|rfl
    . rcases hxy with rfl|had
      . exact absurd (geom.hvC i) hyC
      . exact hst.1 (Subtype.ext (geom.huUq i y had hyC))
    . rcases hxy with rfl|had;exact hst.1 rfl;exact hst.2 (Or.inl had.symm)
  have hg1M:ψ0' (g1E6 G geom)∈Sf' 0∩Sf' 2 :=
    mem_inter.mpr ⟨q20 (g1E6 G geom) 0 2 (G6aa geom).1 rfl,
      q20 (g1E6 G geom) 2 0 (fun h=>(G6aa geom).1 h.symm) Sym2.eq_swap⟩
  have hg2M:ψ0' (g2E6 G geom)∈Sf' 1∩Sf' 3 :=
    mem_inter.mpr ⟨q20 (g2E6 G geom) 1 3 (G6aa geom).2 rfl,
      q20 (g2E6 G geom) 3 1 (fun h=>(G6aa geom).2 h.symm) Sym2.eq_swap⟩
  have hSeV:∀ (i:Fin 6) (col:Fin 10),col∈Se' i->∀ f∈E_H,col=c_out f ->
      ∀ x∈(ce i:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i col hcol f hfH hcq x hx y hy;have hyC:y∉geom.C:=fun h=>(mem_filter.mp hfH).2 y h hy
    have hnt:col∉A (cP6 i)∪A i:=(mem_sdiff.mp hcol).2;dsimp only [ce] at hx;rcases Sym2.mem_iff.mp hx with rfl|rfl
    . refine ⟨fun h=>hyC (h▸geom.hvC _),fun had=>?_⟩
      rw [geom.huUq (cP6 i) y had hyC] at hy;exact hnt (mem_union_left _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,hy⟩,hcq.symm⟩))
    . refine ⟨fun h=>hyC (h▸geom.hvC _),fun had=>?_⟩
      rw [geom.huUq i y had hyC] at hy;exact hnt (mem_union_right _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,hy⟩,hcq.symm⟩))
  have hSfV:∀ (i:Fin 6) (col:Fin 10),col∈Sf' i->∀ f∈E_H,col=c_out f ->
      ∀ x∈(sp i:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i col hcol f hfH hcq x hx y hy;have hnt:col∉(E_conf (sp i)).image c_out:=(mem_sdiff.mp hcol).2;refine ⟨fun h=>hnt (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,x,hx,y,hy,Or.inl h⟩,hcq.symm⟩),
            fun h=>hnt (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,x,hx,y,hy,Or.inr h⟩,hcq.symm⟩)⟩
  exact ⟨E_H,fun e=>by simp [E_H],c_out,hcOS,A,
    fun i e he hui=>mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hui⟩,rfl⟩,
    hAC,hA02,hA13,ce,sp,
    fun _=>rfl,fun _=>rfl,Se',Sf',fun _=>rfl,hSeC,hSfC,hSfH,q0',
    hg1M,hg2M,hSeV,hSfV⟩
def VC6 (Se' Sf':Fin 6->Finset (Fin 10)) (ch:Fin 6->Prop)
    (ceC spC:Fin 6->Fin 10):Prop :=
  (∀ i:Fin 6,ceC i∈Se' i) /\
  (∀ i:Fin 6,spC i∈Sf' i) /\
  (∀ i j:Fin 6,i≠j->((i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=2)->ceC i≠ceC j) /\
  (∀ i j:Fin 6,i≠j->((i.val+6 - j.val) % 6<=1\/(j.val+6 - i.val) % 6<=1)->spC i≠spC j) /\
  (∀ i j:Fin 6,((i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=1)->ceC i≠spC j) /\
  (∀ i:Fin 6,ch i->spC i≠spC (cO6 i))
structure C6I where
  A:Fin 6->Finset (Fin 10)
  Se':Fin 6->Finset (Fin 10)
  Sf':Fin 6->Finset (Fin 10)
  ch:Fin 6->Prop
  γ1:Fin 10
  γ2:Fin 10
  hchS:∀ i:Fin 6,ch (cO6 i)↔ch i
  hAC:∀ i:Fin 6,(A i).card=2
  hA02:Disjoint (A 0) (A 2)
  hA13:Disjoint (A 1) (A 3)
  hSeE:∀ i:Fin 6,Se' i=univ \ (A (cP6 i)∪A i)
  hSeC:∀ i:Fin 6,6<=(Se' i).card
  hSfC:∀ i:Fin 6,4<=(Sf' i).card
  hSfH:∀ i:Fin 6,ch i->5<=(Sf' i).card
  q0':∀ i:Fin 6,Disjoint (A i) (Sf' i)
  hg1m:γ1∈Sf' 0∩Sf' 2
  hg2m:γ2∈Sf' 1∩Sf' 3
def C6F.toCycle6ListInput {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] {v:Fin 6->V}
    {geom:SC6 G v} {ψ0':(GP6 G geom).edgeSet->Fin 10}
    (F:C6F G geom ψ0'):C6I where
  A:=F.A;Se':=F.Se';Sf':=F.Sf'
  ch:=fun i=>G.Adj (geom.u i) (geom.u (cO6 i))
  γ1:=ψ0' (g1E6 G geom);γ2:=ψ0' (g2E6 G geom)
  hchS:=fun i=>by rw [cycOpp6_invol];exact ⟨fun h=>h.symm,fun h=>h.symm⟩
  hAC:=F.hAC;hA02:=F.hA02;hA13:=F.hA13
  hSeE:=F.hSeE;hSeC:=F.hSeC;hSfC:=F.hSfC
  hSfH:=F.hSfH;q0':=F.q0'
  hg1m:=F.hg1M;hg2m:=F.hg2M
private lemma f6n1 {i j:Fin 6}
    (h:¬ ((i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=1)):cP6 i≠j:=by
  revert i j h;decide
private lemma f6n2 {i j:Fin 6}
    (h:¬ ((i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=1)):i≠j:=by
  revert i j h;decide
private lemma f6a1 {i j:Fin 6}
    (h:¬ ((i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=1)) :
    j≠cN6 (cP6 i)/\j≠cP6 (cP6 i):=by
  revert i j h;decide
private lemma f6a2 {i j:Fin 6}
    (h:¬ ((i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=1)) :
    j≠cN6 i/\j≠cP6 i:=by
  revert i j h;decide
private lemma f6cf {i j:Fin 6} (hne:i≠j)
    (h:¬ ((i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=2)) :
    cP6 i≠cP6 j/\cP6 i≠j/\i≠cP6 j/\i≠j /\
    cP6 j≠cN6 (cP6 i)/\cP6 j≠cP6 (cP6 i) /\
    j≠cN6 (cP6 i)/\j≠cP6 (cP6 i) /\
    cP6 j≠cN6 i/\cP6 j≠cP6 i /\
    j≠cN6 i/\j≠cP6 i:=by
  revert i j hne h;decide
private lemma f6sf {i j:Fin 6} (hne:i≠j)
    (h:¬ ((i.val+6 - j.val) % 6<=1\/(j.val+6 - i.val) % 6<=1)) :
    j≠cN6 i/\j≠cP6 i:=by
  revert i j hne h;decide
private lemma revIdx6_next (i:Fin 6):cN6 (rI6 i)=rI6 (cP6 i):=by
  fin_cases i<;>decide
private lemma r6cc {i j:Fin 6} (hne:i≠j)
    (h:(i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=2) :
    rI6 (cP6 i)≠rI6 (cP6 j) /\
    (((rI6 (cP6 i)).val+6 - (rI6 (cP6 j)).val) % 6<=2 \/
     ((rI6 (cP6 j)).val+6 - (rI6 (cP6 i)).val) % 6<=2):=by
  revert i j hne h;decide
private lemma r6ss {i j:Fin 6} (hne:i≠j)
    (h:(i.val+6 - j.val) % 6<=1\/(j.val+6 - i.val) % 6<=1) :
    rI6 i≠rI6 j /\
    (((rI6 i).val+6 - (rI6 j).val) % 6<=1 \/
     ((rI6 j).val+6 - (rI6 i).val) % 6<=1):=by
  revert i j hne h;decide
private lemma r6cs {i j:Fin 6}
    (h:(i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=1) :
    ((rI6 (cP6 i)).val+6 - (rI6 j).val) % 6<=2 \/
    ((rI6 j).val+6 - (rI6 (cP6 i)).val) % 6<=1:=by
  revert i j h;decide
theorem lC6G {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] {v:Fin 6->V}
    (geom:SC6 G v)
    {ψ0':(GP6 G geom).edgeSet->Fin 10}
    (F:C6F G geom ψ0')
    {ceC spC:Fin 6->Fin 10}
    (hvalid:VC6 F.Se' F.Sf' (fun i=>G.Adj (geom.u i) (geom.u (cO6 i))) ceC spC) :
    ∃ c:G.edgeSet->Fin 10,SEC G c:=by
  classical
  rcases hvalid with ⟨hce_m,hsp_m,hce_ce,hsp_sp,hce_sp,hsp_opp⟩;have hce_inj:Function.Injective F.ce:=fun i j h=>by
    have heq:s(v (cP6 i),v i)=s(v (cP6 j),v j):=by
      rw [←F.hceE i,←F.hceE j];exact congrArg Subtype.val h
    rcases Sym2.eq_iff.mp heq with ⟨_,h2⟩|⟨h1,h2⟩
    . exact geom.hv_inj h2
    . have hi:=geom.hv_inj h1;have hj:=geom.hv_inj h2
      fin_cases i<;>fin_cases j<;>simp [cP6] at hi hj
  have hsp_inj:Function.Injective F.sp:=fun i j h=>by
    have heq:s(v i,geom.u i)=s(v j,geom.u j):=by
      rw [←F.hspE i,←F.hspE j];exact congrArg Subtype.val h
    rcases Sym2.eq_iff.mp heq with ⟨h1,_⟩|⟨h1,_⟩
    . exact geom.hv_inj h1
    . exact absurd (h1▸geom.hvC i) (geom.huC j)
  have q161:∀ i j:Fin 6,F.ce i≠F.sp j:=fun i j h=>by
    have heq:s(v (cP6 i),v i)=s(v j,geom.u j):=by
      rw [←F.hceE i,←F.hspE j];exact congrArg Subtype.val h
    have hm:geom.u j∈s(v (cP6 i),v i):=heq▸Sym2.mem_mk_right _ _;rcases Sym2.mem_iff.mp hm with h1|h1
    . exact geom.huC j (h1▸geom.hvC _)
    . exact geom.huC j (h1▸geom.hvC _)
  have q39:∀ i:Fin 6,F.ce i∉F.E_H:=fun i hm =>
    (F.hEH (F.ce i)).mp hm (v i) (geom.hvC i) (F.hceE i▸Sym2.mem_mk_right _ _)
  have q40:∀ i:Fin 6,F.sp i∉F.E_H:=fun i hm =>
    (F.hEH (F.sp i)).mp hm (v i) (geom.hvC i) (F.hspE i▸Sym2.mem_mk_left _ _)
  have q114:∀ e:G.edgeSet,e∈F.E_H\/(∃ i:Fin 6,e=F.ce i)\/(∃ i:Fin 6,e=F.sp i):=by
    intro e;by_cases heH:e∈F.E_H
    . exact Or.inl heH
    . right
      have hnt:=(F.hEH e).not.mp heH;push Not at hnt;obtain ⟨x,hxC,hxe⟩:=hnt;obtain ⟨i,_,rfl⟩:=mem_image.mp (geom.hC_eq▸hxC);obtain ⟨y,hy⟩:=Sym2.mem_iff_exists.mp hxe;have had:G.Adj (v i) y:=by have h:=e.2;rw [hy] at h;exact h
      by_cases hyC:y∈geom.C
      . obtain ⟨j,_,rfl⟩:=mem_image.mp (geom.hC_eq▸hyC)
        have hne:i≠j:=fun h=>G.loopless.irrefl _ (h▸had)
        by_cases h1:j=cN6 i
        . subst h1;left;refine ⟨cN6 i,Subtype.ext ?_⟩
          rw [F.hceE,cycPrev6_next,←hy]
        . by_cases h2:j=cP6 i
          . subst h2;left;refine ⟨i,Subtype.ext ?_⟩
            rw [F.hceE,hy,Sym2.eq_swap]
          . exact absurd had (geom.hCNA i j hne h1 h2)
      . right;refine ⟨i,Subtype.ext ?_⟩
        rw [F.hspE,hy,geom.huUq i y had hyC]
  let c:G.edgeSet->Fin 10:=fun e =>
    if h1:∃ i,e=F.ce i then ceC h1.choose
    else if h2:∃ i,e=F.sp i then spC h2.choose
    else F.c_out e
  have hc_ce:∀ i:Fin 6,c (F.ce i)=ceC i:=fun i=>by
    dsimp only [c];rw [dif_pos ⟨i,rfl⟩];exact congrArg ceC (hce_inj (Classical.choose_spec (⟨i,rfl⟩:∃ j,F.ce i=F.ce j)).symm)
  have hc_sp:∀ i:Fin 6,c (F.sp i)=spC i:=fun i=>by
    dsimp only [c];rw [dif_neg (fun ⟨j,hj⟩=>q161 j i hj.symm),dif_pos ⟨i,rfl⟩]
    exact congrArg spC (hsp_inj (Classical.choose_spec (⟨i,rfl⟩:∃ j,F.sp i=F.sp j)).symm)
  have hc_out:∀ e∈F.E_H,c e=F.c_out e:=fun e heH=>by
    dsimp only [c];rw [dif_neg (fun ⟨i,hi⟩=>q39 i (hi▸heH)),dif_neg (fun ⟨i,hi⟩=>q40 i (hi▸heH))]
  have q21:∀ a b:Fin 6,G.Adj (v a) (v b)->b=cN6 a\/b=cP6 a:=by
    intro a b had;by_contra h;push Not at h
    exact geom.hCNA a b (fun h'=>G.loopless.irrefl _ (h'▸had)) h.1 h.2 had
  have q115:∀ i j:Fin 6,ceC i=spC j ->
      ∀ x∈(F.ce i:Sym2 V),∀ y∈(F.sp j:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i j hcq x hx y hy;have hfr:¬ ((i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=1):=fun hd=>hce_sp i j hd hcq
    rw [F.hceE] at hx;rw [F.hspE] at hy;rcases Sym2.mem_iff.mp hx with rfl|rfl<;>rcases Sym2.mem_iff.mp hy with rfl|rfl
    . refine ⟨fun h=>f6n1 hfr (geom.hv_inj h),
        fun had=>by rcases q21 _ _ had with h|h;exact (f6a1 hfr).1 h;exact (f6a1 hfr).2 h⟩
    . refine ⟨fun h=>geom.huC j (h▸geom.hvC _),fun had =>
        f6n1 hfr (geom.hu_inj (geom.huUq (cP6 i) (geom.u j) had (geom.huC j)).symm)⟩
    . refine ⟨fun h=>f6n2 hfr (geom.hv_inj h),
        fun had=>by rcases q21 _ _ had with h|h;exact (f6a2 hfr).1 h;exact (f6a2 hfr).2 h⟩
    . refine ⟨fun h=>geom.huC j (h▸geom.hvC _),fun had =>
        f6n2 hfr (geom.hu_inj (geom.huUq i (geom.u j) had (geom.huC j)).symm)⟩
  refine ⟨c,?_⟩
  intro e1 e2 hne hcq x hx y hy;rcases q114 e1 with h1H|⟨i,rfl⟩|⟨i,rfl⟩<;>rcases q114 e2 with h2H|⟨j,rfl⟩|⟨j,rfl⟩
  . rw [hc_out e1 h1H,hc_out e2 h2H] at hcq;exact F.hcOS e1 h1H e2 h2H hne hcq x hx y hy
  . rw [hc_out e1 h1H,hc_ce j] at hcq
    have h:=F.hSeV j (ceC j) (hce_m j) e1 h1H hcq.symm y hy x hx;exact ⟨h.1.symm,fun h'=>h.2 h'.symm⟩
  . rw [hc_out e1 h1H,hc_sp j] at hcq
    have h:=F.hSfV j (spC j) (hsp_m j) e1 h1H hcq.symm y hy x hx;exact ⟨h.1.symm,fun h'=>h.2 h'.symm⟩
  . rw [hc_ce i,hc_out e2 h2H] at hcq;exact F.hSeV i (ceC i) (hce_m i) e2 h2H hcq x hx y hy
  . rw [hc_ce i,hc_ce j] at hcq
    have hne_ij:i≠j:=fun h=>hne (h▸rfl)
    have hfr:¬ ((i.val+6 - j.val) % 6<=2\/(j.val+6 - i.val) % 6<=2):=fun hd=>hce_ce i j hne_ij hd hcq
    rw [F.hceE] at hx hy;have hF:=f6cf hne_ij hfr;rcases Sym2.mem_iff.mp hx with rfl|rfl<;>rcases Sym2.mem_iff.mp hy with rfl|rfl
    . exact ⟨fun h=>hF.1 (geom.hv_inj h),fun had=>by rcases q21 _ _ had with h|h;exact hF.2.2.2.2.1 h;exact hF.2.2.2.2.2.1 h⟩
    . exact ⟨fun h=>hF.2.1 (geom.hv_inj h),fun had=>by rcases q21 _ _ had with h|h;exact hF.2.2.2.2.2.2.1 h;exact hF.2.2.2.2.2.2.2.1 h⟩
    . exact ⟨fun h=>hF.2.2.1 (geom.hv_inj h),fun had=>by rcases q21 _ _ had with h|h;exact hF.2.2.2.2.2.2.2.2.1 h;exact hF.2.2.2.2.2.2.2.2.2.1 h⟩
    . exact ⟨fun h=>hF.2.2.2.1 (geom.hv_inj h),fun had=>by rcases q21 _ _ had with h|h;exact hF.2.2.2.2.2.2.2.2.2.2.1 h;exact hF.2.2.2.2.2.2.2.2.2.2.2 h⟩
  . rw [hc_ce i,hc_sp j] at hcq;exact q115 i j hcq x hx y hy
  . rw [hc_sp i,hc_out e2 h2H] at hcq;exact F.hSfV i (spC i) (hsp_m i) e2 h2H hcq x hx y hy
  . rw [hc_sp i,hc_ce j] at hcq
    have h:=q115 j i hcq.symm y hy x hx;exact ⟨h.1.symm,fun h'=>h.2 h'.symm⟩
  . rw [hc_sp i,hc_sp j] at hcq
    have hne_ij:i≠j:=fun h=>hne (h▸rfl)
    have hfr:¬ ((i.val+6 - j.val) % 6<=1\/(j.val+6 - i.val) % 6<=1):=fun hd=>hsp_sp i j hne_ij hd hcq
    rw [F.hspE] at hx hy;rcases Sym2.mem_iff.mp hx with rfl|rfl<;>rcases Sym2.mem_iff.mp hy with rfl|rfl
    . refine ⟨fun h=>hne_ij (geom.hv_inj h),fun had=>by
        rcases q21 _ _ had with h|h;exact (f6sf hne_ij hfr).1 h;exact (f6sf hne_ij hfr).2 h⟩
    . refine ⟨fun h=>geom.huC j (h▸geom.hvC i),fun had =>
        hne_ij (geom.hu_inj (geom.huUq i (geom.u j) had (geom.huC j)).symm)⟩
    . refine ⟨fun h=>geom.huC i (h.symm▸geom.hvC j),fun had =>
        hne_ij (geom.hu_inj (geom.huUq j (geom.u i) had.symm (geom.huC i)))⟩
    . refine ⟨fun h=>hne_ij (geom.hu_inj h),fun had=>?_⟩
      by_cases hopp:j=cO6 i
      . subst hopp;exact hsp_opp i had hcq
      . exact geom.huNO i j hopp had
def rC6I (I:C6I):C6I where
  A:=fun i=>I.A (rI6 i)
  Se':=fun i=>I.Se' (cN6 (rI6 i))
  Sf':=fun i=>I.Sf' (rI6 i)
  ch:=fun i=>I.ch (rI6 i)
  γ1:=I.γ2
  γ2:=I.γ1
  hchS:=fun i=>by rw [revIdx6_opp];exact I.hchS (rI6 i)
  hAC:=fun i=>I.hAC (rI6 i)
  hA02:=by change Disjoint (I.A 3) (I.A 1);exact I.hA13.symm
  hA13:=by change Disjoint (I.A 2) (I.A 0);exact I.hA02.symm
  hSeE:=fun i=>by
    rw [I.hSeE,cycPrev6_next,revIdx6_next,union_comm]
  hSeC:=fun i=>I.hSeC _
  hSfC:=fun i=>I.hSfC _
  hSfH:=fun i h=>I.hSfH (rI6 i) h
  q0':=fun i=>I.q0' _
  hg1m:=by change I.γ2∈I.Sf' 3∩I.Sf' 1;rw [inter_comm];exact I.hg2m
  hg2m:=by change I.γ1∈I.Sf' 2∩I.Sf' 0;rw [inter_comm];exact I.hg1m
theorem vR6 (I:C6I) {ce_r sp_r:Fin 6->Fin 10}
    (hv:VC6 (rC6I I).Se' (rC6I I).Sf' (rC6I I).ch ce_r sp_r) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  rcases hv with ⟨hce_m,hsp_m,hce_ce,hsp_sp,hce_sp,hsp_opp⟩;refine ⟨fun i=>ce_r (rI6 (cP6 i)),fun i=>sp_r (rI6 i),?_,?_,?_,?_,?_,?_⟩
  . intro i;have h:=hce_m (rI6 (cP6 i));dsimp [rC6I] at h;rwa [revIdx6_invol,cycNext6_prev] at h
  . intro i;have h:=hsp_m (rI6 i);dsimp [rC6I] at h;rwa [revIdx6_invol] at h
  . intro i j hne hds
    exact hce_ce _ _ (r6cc hne hds).1 (r6cc hne hds).2
  . intro i j hne hds
    exact hsp_sp _ _ (r6ss hne hds).1 (r6ss hne hds).2
  . intro i j hds
    exact hce_sp _ _ (r6cs hds)
  . intro i hch
    have h:=hsp_opp (rI6 i) (by dsimp [rC6I];rwa [revIdx6_invol])
    rwa [←revIdx6_opp] at h
private def vec6 {α:Type*} (a0 a1 a2 a3 a4 a5:α):Fin 6->α :=
  fun i=>match i.val with|0=>a0|1=>a1|2=>a2|3=>a3|4=>a4|_=>a5
private lemma vC6e (I:C6I)
    (e0 e1 e2 e3 e4 e5 f0 f1 f2 f3 f4 f5:Fin 10)
    (he0:e0∈I.Se' 0) (he1:e1∈I.Se' 1) (he2:e2∈I.Se' 2)
    (he3:e3∈I.Se' 3) (he4:e4∈I.Se' 4) (he5:e5∈I.Se' 5)
    (hf0:f0∈I.Sf' 0) (hf1:f1∈I.Sf' 1) (hf2:f2∈I.Sf' 2)
    (hf3:f3∈I.Sf' 3) (hf4:f4∈I.Sf' 4) (hf5:f5∈I.Sf' 5)
    (he01:e0≠e1) (he02:e0≠e2) (he04:e0≠e4) (he05:e0≠e5)
    (he12:e1≠e2) (he13:e1≠e3) (he15:e1≠e5)
    (he23:e2≠e3) (he24:e2≠e4) (he34:e3≠e4) (he35:e3≠e5) (he45:e4≠e5)
    (hf01:f0≠f1) (hf12:f1≠f2) (hf23:f2≠f3) (hf34:f3≠f4) (hf45:f4≠f5) (hf50:f5≠f0)
    (he0f4:e0≠f4) (he0f5:e0≠f5) (he0f0:e0≠f0) (he0f1:e0≠f1)
    (he1f5:e1≠f5) (he1f0:e1≠f0) (he1f1:e1≠f1) (he1f2:e1≠f2)
    (he2f0:e2≠f0) (he2f1:e2≠f1) (he2f2:e2≠f2) (he2f3:e2≠f3)
    (he3f1:e3≠f1) (he3f2:e3≠f2) (he3f3:e3≠f3) (he3f4:e3≠f4)
    (he4f2:e4≠f2) (he4f3:e4≠f3) (he4f4:e4≠f4) (he4f5:e4≠f5)
    (he5f3:e5≠f3) (he5f4:e5≠f4) (he5f5:e5≠f5) (he5f0:e5≠f0)
    (hopp0:I.ch 0->f0≠f3) (hopp1:I.ch 1->f1≠f4) (hopp2:I.ch 2->f2≠f5) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  let ce:Fin 6->Fin 10:=vec6 e0 e1 e2 e3 e4 e5;let sp:Fin 6->Fin 10:=vec6 f0 f1 f2 f3 f4 f5;refine ⟨ce,sp,?_,?_,?_,?_,?_,?_⟩
  . intro i;fin_cases i<;>dsimp [ce,vec6]<;>assumption
  . intro i;fin_cases i<;>dsimp [sp,vec6]<;>assumption
  . intro i j hne hds;fin_cases i<;>fin_cases j<;>dsimp [ce,vec6] <;>
      first|exact absurd rfl hne|exact absurd hds (by decide)|assumption|exact Ne.symm (by assumption)
  . intro i j hne hds;fin_cases i<;>fin_cases j<;>dsimp [sp,vec6] <;>
      first|exact absurd rfl hne|exact absurd hds (by decide)|assumption|exact Ne.symm (by assumption)
  . intro i j hds;fin_cases i<;>fin_cases j<;>dsimp [ce,sp,vec6] <;>
      first|exact absurd hds (by decide)|assumption
  . intro i hch;fin_cases i
    . exact hopp0 hch
    . exact hopp1 hch
    . exact hopp2 hch
    . exact (hopp0 ((I.hchS 0).mp hch)).symm
    . exact (hopp1 ((I.hchS 1).mp hch)).symm
    . exact (hopp2 ((I.hchS 2).mp hch)).symm
private theorem c5ac (I:C6I)
    (h8:(I.Se' 1).card=8\/(I.Se' 2).card=8) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  classical
  let α:=I.γ1;have hα_f0:α∈I.Sf' 0:=(mem_inter.mp I.hg1m).1;have hα_f2:α∈I.Sf' 2:=(mem_inter.mp I.hg1m).2;let Se3:=(I.Se' 3).erase α;let Se4:=(I.Se' 4).erase α;let Se5:=(I.Se' 5).erase α;let Sf3:=(I.Sf' 3).erase α;let Sf5:=(I.Sf' 5).erase α;let Se0:=(I.Se' 0).erase α;let Se1:=(I.Se' 1).erase α;let Se2:=(I.Se' 2).erase α;let Sf1:=(I.Sf' 1).erase α;have hSe0:5<=Se0.card:=by dsimp only [Se0];have:=I.hSeC 0;have:=cEg (I.Se' 0) α;omega
  have hSe1:5<=Se1.card:=by dsimp only [Se1];have:=I.hSeC 1;have:=cEg (I.Se' 1) α;omega
  have hSe2:5<=Se2.card:=by dsimp only [Se2];have:=I.hSeC 2;have:=cEg (I.Se' 2) α;omega
  have hSe3:5<=Se3.card:=by dsimp only [Se3];have:=I.hSeC 3;have:=cEg (I.Se' 3) α;omega
  have hSe4:5<=Se4.card:=by dsimp only [Se4];have:=I.hSeC 4;have:=cEg (I.Se' 4) α;omega
  have hSe5:5<=Se5.card:=by dsimp only [Se5];have:=I.hSeC 5;have:=cEg (I.Se' 5) α;omega
  have hSf1:3<=Sf1.card:=by dsimp only [Sf1];have:=I.hSfC 1;have:=cEg (I.Sf' 1) α;omega
  have hSf3:3<=Sf3.card:=by dsimp only [Sf3];have:=I.hSfC 3;have:=cEg (I.Sf' 3) α;omega
  have hSf5:3<=Sf5.card:=by dsimp only [Sf5];have:=I.hSfC 5;have:=cEg (I.Sf' 5) α;omega
  have hfinish:∀ (P2:Finset (Fin 10)),P2⊆Sf1->(I.ch 1->4<=P2.card)->3<=P2.card ->
      ∀ e3∈Se3 \ P2,∀ f3∈Sf3,∀ e4∈Se4,∀ f4∈I.Sf' 4,∀ e5∈Se5,∀ f5∈Sf5,
      e3≠e4->e3≠e5->e4≠e5->f3≠f4->f4≠f5 ->
      e3≠f3->e3≠f4->e4≠f3->e4≠f4->e4≠f5->e5≠f3->e5≠f4->e5≠f5 ->
      ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
    intro P2 hP2_sub hP2_ch hP2_3 e3 he3m f3 hf3m e4 he4m f4 hf4m e5 he5m f5 hf5m
      he34 he35 he45 hf34 hf45 he3f3 he3f4 he4f3 he4f4 he4f5 he5f3 he5f4 he5f5
    rcases mem_sdiff.mp he3m with ⟨he3S,q116⟩;rcases mem_erase.mp he3S with ⟨he3α,he3_in⟩;rcases mem_erase.mp he4m with ⟨he4α,he4_in⟩;rcases mem_erase.mp he5m with ⟨he5α,he5_in⟩;rcases mem_erase.mp hf3m with ⟨hf3α,hf3_in⟩;rcases mem_erase.mp hf5m with ⟨hf5α,hf5_in⟩;obtain ⟨e0,he0m,he0N⟩:=exSd (s:=Se0) (t:={e4,e5,f4,f5})
      (by have:=cQ4 e4 e5 f4 f5;omega)
    rcases mem_erase.mp he0m with ⟨he0α,he0_in⟩;simp only [mem_insert,mem_singleton,not_or] at he0N;rcases h8 with hSe1_8|hSe2_8;·
      obtain ⟨e2,he2m,he2N⟩:=exSd (s:=Se2) (t:={e3,e4,f3,e0})
        (by have:=cQ4 e3 e4 f3 e0;omega)
      rcases mem_erase.mp he2m with ⟨he2α,he2_in⟩;simp only [mem_insert,mem_singleton,not_or] at he2N;obtain ⟨f1,hf1P2,q77,q162,hf1_opp⟩ :
          ∃ f1∈P2,f1≠e0/\f1≠e2/\(I.ch 1->f1≠f4):=by
        by_cases hch1:I.ch 1
        . obtain ⟨f1,hf1m,hf1N⟩:=exSd (s:=P2) (t:={e0,e2,f4})
            (by have:=hP2_ch hch1;have:=cT3 e0 e2 f4;omega)
          simp only [mem_insert,mem_singleton,not_or] at hf1N;exact ⟨f1,hf1m,hf1N.1,hf1N.2.1,fun _=>hf1N.2.2⟩
        . obtain ⟨f1,hf1m,hf1N⟩:=exSd (s:=P2) (t:={e0,e2})
            (by have:=cP2 e0 e2;omega)
          simp only [mem_insert,mem_singleton,not_or] at hf1N;exact ⟨f1,hf1m,hf1N.1,hf1N.2,fun h=>absurd h hch1⟩
      rcases mem_erase.mp (hP2_sub hf1P2) with ⟨hf1α,hf1_in⟩;have q78:f1≠e3:=fun h=>q116 (h▸hf1P2)
      have hSe1_7:7<=Se1.card:=by dsimp only [Se1];have:=cEg (I.Se' 1) α;omega
      obtain ⟨e1,he1m,he1N⟩:=exSd (s:=Se1) (t:={e3,e5,f5,e0,e2,f1})
        (by have:=cS6 e3 e5 f5 e0 e2 f1;omega)
      rcases mem_erase.mp he1m with ⟨he1α,he1_in⟩;simp only [mem_insert,mem_singleton,not_or] at he1N;exact vC6e I e0 e1 e2 e3 e4 e5 α f1 α f3 f4 f5
        he0_in he1_in he2_in he3_in he4_in he5_in hα_f0 hf1_in hα_f2 hf3_in hf4m hf5_in
        (Ne.symm he1N.2.2.2.1) (Ne.symm he2N.2.2.2) he0N.1 he0N.2.1
        he1N.2.2.2.2.1 he1N.1 he1N.2.1 he2N.1 he2N.2.1 he34 he35 he45
        hf1α.symm hf1α hf3α.symm hf34 hf45 hf5α
        he0N.2.2.1 he0N.2.2.2 he0α q77.symm
        he1N.2.2.1 he1α he1N.2.2.2.2.2 he1α
        he2α q162.symm he2α he2N.2.2.1
        q78.symm he3α he3f3 he3f4
        he4α he4f3 he4f4 he4f5
        he5f3 he5f4 he5f5 he5α
        (fun _=>hf3α.symm) hf1_opp (fun _=>hf5α.symm)
    ·
      obtain ⟨e1,he1m,he1N⟩:=exSd (s:=Se1) (t:={e3,e5,f5,e0})
        (by have:=cQ4 e3 e5 f5 e0;omega)
      rcases mem_erase.mp he1m with ⟨he1α,he1_in⟩;simp only [mem_insert,mem_singleton,not_or] at he1N;obtain ⟨f1,hf1P2,q77,q163,hf1_opp⟩ :
          ∃ f1∈P2,f1≠e0/\f1≠e1/\(I.ch 1->f1≠f4):=by
        by_cases hch1:I.ch 1
        . obtain ⟨f1,hf1m,hf1N⟩:=exSd (s:=P2) (t:={e0,e1,f4})
            (by have:=hP2_ch hch1;have:=cT3 e0 e1 f4;omega)
          simp only [mem_insert,mem_singleton,not_or] at hf1N;exact ⟨f1,hf1m,hf1N.1,hf1N.2.1,fun _=>hf1N.2.2⟩
        . obtain ⟨f1,hf1m,hf1N⟩:=exSd (s:=P2) (t:={e0,e1})
            (by have:=cP2 e0 e1;omega)
          simp only [mem_insert,mem_singleton,not_or] at hf1N;exact ⟨f1,hf1m,hf1N.1,hf1N.2,fun h=>absurd h hch1⟩
      rcases mem_erase.mp (hP2_sub hf1P2) with ⟨hf1α,hf1_in⟩;have q78:f1≠e3:=fun h=>q116 (h▸hf1P2)
      have hSe2_7:7<=Se2.card:=by dsimp only [Se2];have:=cEg (I.Se' 2) α;omega
      obtain ⟨e2,he2m,he2N⟩:=exSd (s:=Se2) (t:={e3,e4,f3,e0,e1,f1})
        (by have:=cS6 e3 e4 f3 e0 e1 f1;omega)
      rcases mem_erase.mp he2m with ⟨he2α,he2_in⟩;simp only [mem_insert,mem_singleton,not_or] at he2N;exact vC6e I e0 e1 e2 e3 e4 e5 α f1 α f3 f4 f5
        he0_in he1_in he2_in he3_in he4_in he5_in hα_f0 hf1_in hα_f2 hf3_in hf4m hf5_in
        (Ne.symm he1N.2.2.2) (Ne.symm he2N.2.2.2.1) he0N.1 he0N.2.1
        (Ne.symm he2N.2.2.2.2.1) he1N.1 he1N.2.1 he2N.1 he2N.2.1 he34 he35 he45
        hf1α.symm hf1α hf3α.symm hf34 hf45 hf5α
        he0N.2.2.1 he0N.2.2.2 he0α q77.symm
        he1N.2.2.1 he1α q163.symm he1α
        he2α he2N.2.2.2.2.2 he2α he2N.2.2.1
        q78.symm he3α he3f3 he3f4
        he4α he4f3 he4f4 he4f5
        he5f3 he5f4 he5f5 he5α
        (fun _=>hf3α.symm) hf1_opp (fun _=>hf5α.symm)
  by_cases hch1:I.ch 1
  . have hSf1_4:4<=Sf1.card:=by dsimp only [Sf1];have:=I.hSfH 1 hch1;have:=cEg (I.Sf' 1) α;omega
    have hSf4_5:5<=(I.Sf' 4).card:=I.hSfH 4 ((I.hchS 1).mpr hch1);obtain ⟨P2,hP2_sub,q79⟩:=exists_subset_card_eq hSf1_4;obtain ⟨e3,he3m,f3,hf3m,e4,he4m,f4,hf4m,e5,he5m,f5,hf5m,
            h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ :=
      ct3 (Se3 \ P2) Se4 Se5 Sf3 (I.Sf' 4) Sf5
        (by have:=cSg Se3 P2;omega) hSf3 hSe4 hSf4_5 hSe5 hSf5
    exact hfinish P2 hP2_sub (fun _=>by omega) (by omega) e3 he3m f3 hf3m e4 he4m f4 hf4m e5 he5m f5 hf5m
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  . obtain ⟨P2,hP2_sub,q79⟩:=exists_subset_card_eq hSf1
    let Se_c:ℕ->Finset (Fin 10):=fun k=>if k=0 then Se3 \ P2 else if k=1 then Se4 else Se5
    let Sf_c:ℕ->Finset (Fin 10):=fun k=>if k=0 then Sf3 else if k=1 then I.Sf' 4 else Sf5
    obtain ⟨ce_c,cf_c,hcat,hce_m,hcf_m⟩:=c5b (n:=3) (by decide) Se_c Sf_c
      (by dsimp only [Se_c];rw [if_pos rfl];have:=cSg Se3 P2;omega)
      (by dsimp only [Se_c];rw [if_neg (by omega),if_pos rfl];omega)
      (by intro k hk2 hk3;dsimp only [Se_c];rw [if_neg (by omega),if_neg (by omega)];exact hSe5)
      (by dsimp only [Sf_c];rw [if_pos rfl];omega)
      (by intro k hk1 hk2;dsimp only [Sf_c];rw [if_neg (by omega),if_pos (by omega)];exact I.hSfC 4)
      (by dsimp only [Sf_c];rw [if_neg (by omega),if_neg (by omega)];exact hSf5)
      (by dsimp only [Se_c,Sf_c];rw [if_pos rfl,if_pos rfl];exact hSf3.trans (card_le_card subset_union_right))
    exact hfinish P2 hP2_sub (fun h=>absurd h hch1) (by omega)
      (ce_c 0) (by have h:=hce_m 0 (by decide);dsimp only [Se_c] at h;rwa [if_pos rfl] at h)
      (cf_c 0) (by have h:=hcf_m 0 (by decide);dsimp only [Sf_c] at h;rwa [if_pos rfl] at h)
      (ce_c 1) (by have h:=hce_m 1 (by decide);dsimp only [Se_c] at h;rwa [if_neg (by decide),if_pos rfl] at h)
      (cf_c 1) (by have h:=hcf_m 1 (by decide);dsimp only [Sf_c] at h;rwa [if_neg (by decide),if_pos rfl] at h)
      (ce_c 2) (by have h:=hce_m 2 (by decide);dsimp only [Se_c] at h;rwa [if_neg (by decide),if_neg (by decide)] at h)
      (cf_c 2) (by have h:=hcf_m 2 (by decide);dsimp only [Sf_c] at h;rwa [if_neg (by decide),if_neg (by decide)] at h)
      (hcat.1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hcat.1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hcat.1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hcat.2.1 0 1 (by decide) (by decide) (by decide))
      (hcat.2.1 1 2 (by decide) (by decide) (by decide))
      (hcat.2.2 0 0 (by decide) (by decide) (by decide) (by decide))
      (hcat.2.2 0 1 (by decide) (by decide) (by decide) (by decide))
      (hcat.2.2 1 0 (by decide) (by decide) (by decide) (by decide))
      (hcat.2.2 1 1 (by decide) (by decide) (by decide) (by decide))
      (hcat.2.2 1 2 (by decide) (by decide) (by decide) (by decide))
      (hcat.2.2 2 0 (by decide) (by decide) (by decide) (by decide))
      (hcat.2.2 2 1 (by decide) (by decide) (by decide) (by decide))
      (hcat.2.2 2 2 (by decide) (by decide) (by decide) (by decide))
theorem c5a (I:C6I) (ht2:(I.A 0∩I.A 1).card=2) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  have hA01:I.A 0=I.A 1:=by
    have h0:=eq_of_subset_of_card_le inter_subset_left (by rw [I.hAC,ht2])
    have h1:=eq_of_subset_of_card_le inter_subset_right (by rw [I.hAC,ht2])
    exact h0.symm.trans h1
  have hSe1_8:(I.Se' 1).card=8:=by
    rw [I.hSeE 1];change (univ \ (I.A 0∪I.A 1)).card=8;rw [hA01,union_idempotent,card_sdiff,inter_univ,card_univ,Fintype.card_fin,I.hAC]
  exact c5ac I (Or.inl hSe1_8)
theorem c5_4b (I:C6I) (ht1:(I.A 0∩I.A 1).card=1) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  classical
  obtain ⟨c_sh,q43⟩:=card_eq_one.mp ht1;have q44:c_sh∈I.A 0∩I.A 1:=by rw [q43];exact mem_singleton_self c_sh
  have q22:c_sh∈I.A 0:=(mem_inter.mp q44).1;have q27:c_sh∈I.A 1:=(mem_inter.mp q44).2;obtain ⟨β1,hβ1_ne,hA0_eq⟩:=exO2 (I.hAC 0) q22;have hβ1_A0:β1∈I.A 0:=by rw [hA0_eq];simp
  have hβ1_notA1:β1∉I.A 1:=fun h=>by
    have hm:β1∈I.A 0∩I.A 1:=mem_inter.mpr ⟨hβ1_A0,h⟩;rw [q43] at hm;exact hβ1_ne (mem_singleton.mp hm)
  have hβ1_notA2:β1∉I.A 2:=disjoint_left.mp I.hA02 hβ1_A0;have q80:c_sh∉I.A 2:=disjoint_left.mp I.hA02 q22;have q81:c_sh∉I.A 3:=disjoint_left.mp I.hA13 q27;have q82:c_sh∈I.Se' 3:=by
    rw [I.hSeE 3];exact mem_sdiff.mpr ⟨mem_univ _,by simp [cP6,q80,q81]⟩
  let γ2:=I.γ2;have hγ2_f1:γ2∈I.Sf' 1:=(mem_inter.mp I.hg2m).1;have hγ2_f3:γ2∈I.Sf' 3:=(mem_inter.mp I.hg2m).2;have hγ2_ne_sh:γ2≠c_sh:=fun h=>disjoint_left.mp (I.q0' 1) q27 (h▸hγ2_f1)
  have q164:(I.Se' 1).card=7:=by
    rw [I.hSeE 1];change (univ \ (I.A 0∪I.A 1)).card=7;rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];have hu:=card_union_add_card_inter (I.A 0) (I.A 1);rw [I.hAC,I.hAC,ht1] at hu;omega
  have q83:c_sh∉I.Se' 1:=by rw [I.hSeE 1];simp [cP6,q22]
  have hβ1_notSe1:β1∉I.Se' 1:=by rw [I.hSeE 1];simp [cP6,hβ1_A0]
  have q84:c_sh∉I.Se' 2:=by rw [I.hSeE 2];simp [cP6,q27]
  have hβ1_inSe2:β1∈I.Se' 2:=by
    rw [I.hSeE 2];exact mem_sdiff.mpr ⟨mem_univ _,by simp [cP6,hβ1_notA1,hβ1_notA2]⟩
  have hβ1_notSe0:β1∉I.Se' 0:=by rw [I.hSeE 0];simp [hβ1_A0]
  have hc_sh_notSe0:c_sh∉I.Se' 0:=by rw [I.hSeE 0];simp [q22]
  have hβ1_notSf0:β1∉I.Sf' 0:=disjoint_left.mp (I.q0' 0) hβ1_A0;have hc_sh_notSf0:c_sh∉I.Sf' 0:=disjoint_left.mp (I.q0' 0) q22;let Se_c:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Se' 4 \ {c_sh,γ2,β1}
    else if k=1 then I.Se' 5 \ {c_sh,γ2}
    else (I.Se' 0).erase γ2
  let Sf_c:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Sf' 4 \ {c_sh,γ2}
    else if k=1 then I.Sf' 5
    else (I.Sf' 0).erase γ2
  have hSe4':3<=(Se_c 0).card:=by
    dsimp only [Se_c];rw [if_pos rfl];have:=I.hSeC 4;have:=cSg (I.Se' 4) {c_sh,γ2,β1};have:=cT3 c_sh γ2 β1;omega
  obtain ⟨ce_c,cf_c,hcat,hce_m,hcf_m⟩:=c5b (n:=3) (by decide) Se_c Sf_c
    (by omega)
    (by dsimp only [Se_c];rw [if_neg (by omega),if_pos rfl];have:=I.hSeC 5;have:=cSg (I.Se' 5) {c_sh,γ2};have:=cP2 c_sh γ2;omega)
    (by intro k hk2 hk3;dsimp only [Se_c];rw [if_neg (by omega),if_neg (by omega)];have:=I.hSeC 0;have:=cEg (I.Se' 0) γ2;omega)
    (by dsimp only [Sf_c];rw [if_pos rfl];have:=I.hSfC 4;have:=cSg (I.Sf' 4) {c_sh,γ2};have:=cP2 c_sh γ2;omega)
    (by intro k hk1 hk2;dsimp only [Sf_c];rw [if_neg (by omega),if_pos (by omega)];exact I.hSfC 5)
    (by dsimp only [Sf_c];rw [if_neg (by omega),if_neg (by omega)];have:=I.hSfC 0;have:=cEg (I.Sf' 0) γ2;omega)
    (hSe4'.trans (card_le_card subset_union_left))
  let e4:=ce_c 0;let e5:=ce_c 1;let e0:=ce_c 2;let f4:=cf_c 0;let f5:=cf_c 1;let f0:=cf_c 2;rcases mem_sdiff.mp (by have h:=hce_m 0 (by decide);dsimp only [Se_c] at h;rwa [if_pos rfl] at h) with ⟨he4_in,he4N⟩
  rcases mem_sdiff.mp (by have h:=hce_m 1 (by decide);dsimp only [Se_c] at h;rwa [if_neg (by decide),if_pos rfl] at h) with ⟨he5_in,he5N⟩
  rcases mem_erase.mp (by have h:=hce_m 2 (by decide);dsimp only [Se_c] at h;rwa [if_neg (by decide),if_neg (by decide)] at h) with ⟨he0_ne_γ2,he0_in⟩
  rcases mem_sdiff.mp (by have h:=hcf_m 0 (by decide);dsimp only [Sf_c] at h;rwa [if_pos rfl] at h) with ⟨hf4_in,hf4N⟩
  have hf5_in:f5∈I.Sf' 5:=by have h:=hcf_m 1 (by decide);dsimp only [Sf_c] at h;rwa [if_neg (by decide),if_pos rfl] at h
  rcases mem_erase.mp (by have h:=hcf_m 2 (by decide);dsimp only [Sf_c] at h;rwa [if_neg (by decide),if_neg (by decide)] at h) with ⟨hf0_ne_γ2,hf0_in⟩
  simp only [mem_insert,mem_singleton,not_or] at he4N he5N hf4N;let S_e1:=I.Se' 1 \ {γ2,e5,e0,f5,f0};let S_e2:=I.Se' 2 \ {γ2,e4,e0,f0};let S_f2:=if I.ch 2 then I.Sf' 2 \ {c_sh,γ2,e4,f5} else I.Sf' 2 \ {c_sh,γ2,e4};have q165:2<=S_e1.card:=by
    dsimp only [S_e1];have:=cSg (I.Se' 1) {γ2,e5,e0,f5,f0};have:=cF5 γ2 e5 e0 f5 f0;omega
  have q166:2<=S_e2.card:=by
    dsimp only [S_e2];have:=I.hSeC 2;have:=cSg (I.Se' 2) {γ2,e4,e0,f0};have:=cQ4 γ2 e4 e0 f0;omega
  have q167:1<=S_f2.card:=by
    dsimp only [S_f2];split_ifs with hch2
    . have:=I.hSfH 2 hch2;have:=cSg (I.Sf' 2) {c_sh,γ2,e4,f5};have:=cQ4 c_sh γ2 e4 f5;omega
    . have:=I.hSfC 2;have:=cSg (I.Sf' 2) {c_sh,γ2,e4};have:=cT3 c_sh γ2 e4;omega
  obtain ⟨e1,he1S,e2,he2S,f2,hf2S,he12,he1f2,he2f2⟩ :
      ∃ e1∈S_e1,∃ e2∈S_e2,∃ f2∈S_f2,e1≠e2/\e1≠f2/\e2≠f2:=by
    by_cases hγ2_eq:γ2=β1
    . have q168:3<=S_e1.card:=by
        have hsub:I.Se' 1 \ {e5,e0,f5,f0}⊆S_e1:=fun z hz=>by
          rcases mem_sdiff.mp hz with ⟨hz1,hzN⟩;exact mem_sdiff.mpr ⟨hz1,by
            simp only [mem_insert,mem_singleton,not_or] at hzN ⊢;exact ⟨fun h=>hβ1_notSe1 (hγ2_eq▸h▸hz1),hzN⟩⟩
        have hc:=card_le_card hsub;have:=cSg (I.Se' 1) {e5,e0,f5,f0};have:=cQ4 e5 e0 f5 f0;omega
      obtain ⟨f2,hf2m⟩:=card_pos.mp (by omega:0<S_f2.card)
      obtain ⟨e2,he2m,he2N⟩:=exSd (s:=S_e2) (t:={f2}) (by simp;omega)
      obtain ⟨e1,he1m,he1N⟩:=exSd (s:=S_e1) (t:={f2,e2})
        (by have:=cP2 f2 e2;omega)
      simp only [mem_insert,mem_singleton,not_or] at he1N he2N;exact ⟨e1,he1m,e2,he2m,f2,hf2m,he1N.2,he1N.1,he2N⟩
    . have hβ1_in_Se2':β1∈S_e2:=mem_sdiff.mpr ⟨hβ1_inSe2,by
        simp only [mem_insert,mem_singleton,not_or];exact ⟨Ne.symm hγ2_eq,(Ne.symm he4N.2.2),fun h=>hβ1_notSe0 (h▸he0_in),fun h=>hβ1_notSf0 (h▸hf0_in)⟩⟩
      obtain ⟨f2,hf2m⟩:=card_pos.mp (by omega:0<S_f2.card)
      by_cases hf2_β1:f2=β1
      . obtain ⟨e2,he2m,he2N⟩:=exSd (s:=S_e2) (t:={f2}) (by simp;omega)
        obtain ⟨e1,he1m,he1N⟩:=exSd (s:=S_e1) (t:={e2}) (by simp;omega)
        have q169:e1≠f2:=fun h=>hβ1_notSe1 (hf2_β1▸h▸(mem_sdiff.mp he1m).1)
        exact ⟨e1,he1m,e2,he2m,f2,hf2m,fun h=>he1N (by simp [h]),q169,fun h=>he2N (by simp [h])⟩
      . obtain ⟨e1,he1m,he1N⟩:=exSd (s:=S_e1) (t:={f2}) (by simp;omega)
        have he1_ne_β1:e1≠β1:=fun h=>hβ1_notSe1 (h▸(mem_sdiff.mp he1m).1)
        exact ⟨e1,he1m,β1,hβ1_in_Se2',f2,hf2m,he1_ne_β1,fun h=>he1N (by simp [h]),Ne.symm hf2_β1⟩
  rcases mem_sdiff.mp he1S with ⟨he1_in,he1N⟩;rcases mem_sdiff.mp he2S with ⟨he2_in,he2N⟩;simp only [mem_insert,mem_singleton,not_or] at he1N he2N;have q34:f2∈I.Sf' 2/\f2≠c_sh/\f2≠γ2/\f2≠e4/\(I.ch 2->f2≠f5):=by
    dsimp only [S_f2] at hf2S;split_ifs at hf2S with hch2
    . rcases mem_sdiff.mp hf2S with ⟨h1,h2⟩
      simp only [mem_insert,mem_singleton,not_or] at h2;exact ⟨h1,h2.1,h2.2.1,h2.2.2.1,fun _=>h2.2.2.2⟩
    . rcases mem_sdiff.mp hf2S with ⟨h1,h2⟩
      simp only [mem_insert,mem_singleton,not_or] at h2;exact ⟨h1,h2.1,h2.2.1,h2.2.2,fun h=>absurd h hch2⟩
  exact vC6e I e0 e1 e2 c_sh e4 e5 f0 γ2 f2 γ2 f4 f5
    he0_in he1_in he2_in q82 he4_in he5_in hf0_in hγ2_f1 q34.1 hγ2_f3 hf4_in hf5_in
    (Ne.symm he1N.2.2.1) (Ne.symm he2N.2.2.1)
    (hcat.1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hcat.1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    he12 (fun h=>q83 (h▸he1_in)) he1N.2.1
    (fun h=>q84 (h▸he2_in)) he2N.2.1
    (Ne.symm he4N.1) (Ne.symm he5N.1)
    (hcat.1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    hf0_ne_γ2 q34.2.2.1.symm q34.2.2.1 (Ne.symm hf4N.2)
    (hcat.2.1 0 1 (by decide) (by decide) (by decide))
    (hcat.2.1 1 2 (by decide) (by decide) (by decide))
    (hcat.2.2 2 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 2 (by decide) (by decide) (by decide) (by decide)) he0_ne_γ2
    he1N.2.2.2.1 he1N.2.2.2.2 he1N.1 he1f2
    he2N.2.2.2 he2N.1 he2f2 he2N.1
    hγ2_ne_sh.symm q34.2.1.symm hγ2_ne_sh.symm (Ne.symm hf4N.1)
    q34.2.2.2.1.symm he4N.2.1
    (hcat.2.2 0 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 0 1 (by decide) (by decide) (by decide) (by decide))
    he5N.2 (hcat.2.2 1 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 1 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 1 2 (by decide) (by decide) (by decide) (by decide))
    (fun _=>hf0_ne_γ2) (fun _=>(Ne.symm hf4N.2)) q34.2.2.2.2
private theorem c5c1 (I:C6I) (h01:Disjoint (I.A 0) (I.A 1))
    (_h23:Disjoint (I.A 2) (I.A 3))
    (α1:Fin 10) (hα1_A0:α1∈I.A 0) (hα1_Sf1:α1∈I.Sf' 1) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  classical
  obtain ⟨β1,hβ1_ne,hA0_eq⟩:=exO2 (I.hAC 0) hα1_A0;have hβ1_A0:β1∈I.A 0:=by rw [hA0_eq];simp
  have hβ1_Se2:β1∈I.Se' 2:=by
    rw [I.hSeE 2];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [cP6,disjoint_left.mp h01 hβ1_A0,disjoint_left.mp I.hA02 hβ1_A0]⟩
  let γ1:=I.γ1;have hγ1_f0:γ1∈I.Sf' 0:=(mem_inter.mp I.hg1m).1;have hγ1_f2:γ1∈I.Sf' 2:=(mem_inter.mp I.hg1m).2;have hγ1_ne_α1:γ1≠α1:=fun h=>disjoint_left.mp (I.q0' 0) hα1_A0 (h▸hγ1_f0)
  have hγ1_ne_β1:γ1≠β1:=fun h=>disjoint_left.mp (I.q0' 0) hβ1_A0 (h▸hγ1_f0)
  have q28:∀ c∈I.A 0,c∉I.Se' 0:=fun c hc=>by rw [I.hSeE 0];simp [hc]
  have q29:∀ c∈I.A 0,c∉I.Se' 1:=fun c hc=>by rw [I.hSeE 1];simp [cP6,hc]
  let Se_c:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Se' 3 \ {α1,β1,γ1}
    else if k=1 then I.Se' 4 \ {β1,γ1}
    else (I.Se' 5).erase γ1
  let Sf_c:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Sf' 3 \ {β1,γ1}
    else if k=1 then (if I.ch 1 then (I.Sf' 4).erase α1 else I.Sf' 4)
    else (I.Sf' 5).erase γ1
  have hSe3':3<=(Se_c 0).card:=by
    dsimp only [Se_c];rw [if_pos rfl];have:=I.hSeC 3;have:=cSg (I.Se' 3) {α1,β1,γ1};have:=cT3 α1 β1 γ1;omega
  obtain ⟨ce_c,cf_c,hcat,hce_m,hcf_m⟩:=c5b (n:=3) (by decide) Se_c Sf_c
    (by omega)
    (by dsimp only [Se_c];rw [if_neg (by omega),if_pos rfl];have:=I.hSeC 4;have:=cSg (I.Se' 4) {β1,γ1};have:=cP2 β1 γ1;omega)
    (by intro k hk2 hk3;dsimp only [Se_c];rw [if_neg (by omega),if_neg (by omega)];have:=I.hSeC 5;have:=cEg (I.Se' 5) γ1;omega)
    (by dsimp only [Sf_c];rw [if_pos rfl];have:=I.hSfC 3;have:=cSg (I.Sf' 3) {β1,γ1};have:=cP2 β1 γ1;omega)
    (by intro k hk1 hk2;dsimp only [Sf_c];rw [if_neg (by omega),if_pos (by omega)]
        split_ifs with hch1
        . have:=I.hSfH 4 ((I.hchS 1).mpr hch1);have:=cEg (I.Sf' 4) α1;omega
        . exact I.hSfC 4)
    (by dsimp only [Sf_c];rw [if_neg (by omega),if_neg (by omega)];have:=I.hSfC 5;have:=cEg (I.Sf' 5) γ1;omega)
    (hSe3'.trans (card_le_card subset_union_left))
  let e3:=ce_c 0;let e4:=ce_c 1;let e5:=ce_c 2;let f3:=cf_c 0;let f4:=cf_c 1;let f5:=cf_c 2;rcases mem_sdiff.mp (by have h:=hce_m 0 (by decide);dsimp only [Se_c] at h;rwa [if_pos rfl] at h) with ⟨he3_in,he3N⟩
  rcases mem_sdiff.mp (by have h:=hce_m 1 (by decide);dsimp only [Se_c] at h;rwa [if_neg (by decide),if_pos rfl] at h) with ⟨he4_in,he4N⟩
  rcases mem_erase.mp (by have h:=hce_m 2 (by decide);dsimp only [Se_c] at h;rwa [if_neg (by decide),if_neg (by decide)] at h) with ⟨he5_γ1,he5_in⟩
  rcases mem_sdiff.mp (by have h:=hcf_m 0 (by decide);dsimp only [Sf_c] at h;rwa [if_pos rfl] at h) with ⟨hf3_in,hf3N⟩
  have q117:f4∈I.Sf' 4/\(I.ch 1->f4≠α1):=by
    have hm:=hcf_m 1 (by decide);dsimp only [Sf_c] at hm;rw [if_neg (by omega),if_pos rfl] at hm
    split_ifs at hm with hch1
    . rcases mem_erase.mp hm with ⟨h1,h2⟩;exact ⟨h2,fun _=>h1⟩
    . exact ⟨hm,fun h=>absurd h hch1⟩
  rcases mem_erase.mp (by have h:=hcf_m 2 (by decide);dsimp only [Sf_c] at h;rwa [if_neg (by decide),if_neg (by decide)] at h) with ⟨hf5_γ1,hf5_in⟩
  simp only [mem_insert,mem_singleton,not_or] at he3N he4N hf3N;obtain ⟨e0,he0_in,he0N⟩:=exSd (s:=I.Se' 0) (t:={γ1,e4,e5,f4,f5})
    (by have:=I.hSeC 0;have:=cF5 γ1 e4 e5 f4 f5;omega)
  obtain ⟨e1,he1_in,he1N⟩:=exSd (s:=I.Se' 1) (t:={γ1,e3,e5,f5,e0})
    (by have:=I.hSeC 1;have:=cF5 γ1 e3 e5 f5 e0;omega)
  simp only [mem_insert,mem_singleton,not_or] at he0N he1N;exact vC6e I e0 e1 β1 e3 e4 e5 γ1 α1 γ1 f3 f4 f5
    he0_in he1_in hβ1_Se2 he3_in he4_in he5_in hγ1_f0 hα1_Sf1 hγ1_f2 hf3_in q117.1 hf5_in
    (Ne.symm he1N.2.2.2.2) (fun h=>q28 β1 hβ1_A0 (h▸he0_in)) he0N.2.1 he0N.2.2.1
    (fun h=>q29 β1 hβ1_A0 (h▸he1_in)) he1N.2.1 he1N.2.2.1
    (Ne.symm he3N.2.1) (Ne.symm he4N.1)
    (hcat.1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hcat.1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hcat.1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    hγ1_ne_α1 hγ1_ne_α1.symm (Ne.symm hf3N.2)
    (hcat.2.1 0 1 (by decide) (by decide) (by decide))
    (hcat.2.1 1 2 (by decide) (by decide) (by decide)) hf5_γ1
    he0N.2.2.2.1 he0N.2.2.2.2 he0N.1 (fun h=>q28 α1 hα1_A0 (h▸he0_in))
    he1N.2.2.2.1 he1N.1 (fun h=>q29 α1 hα1_A0 (h▸he1_in)) he1N.1
    hγ1_ne_β1.symm hβ1_ne hγ1_ne_β1.symm (Ne.symm hf3N.1)
    he3N.1 he3N.2.2 (hcat.2.2 0 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 0 1 (by decide) (by decide) (by decide) (by decide))
    he4N.2 (hcat.2.2 1 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 1 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 1 2 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 2 (by decide) (by decide) (by decide) (by decide)) he5_γ1
    (fun _=>(Ne.symm hf3N.2)) (fun h=>(q117.2 h).symm) (fun _=>hf5_γ1.symm)
private theorem c5c2 (I:C6I) (h01:Disjoint (I.A 0) (I.A 1))
    (hA0_Sf1:Disjoint (I.A 0) (I.Sf' 1))
    (α1:Fin 10) (hα1_A0:α1∈I.A 0) (hα1_Sf2:α1∈I.Sf' 2) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  classical
  obtain ⟨β1,hβ1_ne,hA0_eq⟩:=exO2 (I.hAC 0) hα1_A0;have hβ1_A0:β1∈I.A 0:=by rw [hA0_eq];simp
  have hβ1_Se2:β1∈I.Se' 2:=by
    rw [I.hSeE 2];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [cP6,disjoint_left.mp h01 hβ1_A0,disjoint_left.mp I.hA02 hβ1_A0]⟩
  have q35:(I.Se' 1).card=6:=by
    rw [I.hSeE 1];change (univ \ (I.A 0∪I.A 1)).card=6;rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,
        card_union_of_disjoint h01,I.hAC,I.hAC]
  have hF1E1:I.Sf' 1⊆I.Se' 1:=fun x hx=>by
    rw [I.hSeE 1];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [cP6,disjoint_right.mp hA0_Sf1 hx,disjoint_right.mp (I.q0' 1) hx]⟩
  let Se_c:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Se' 3 \ {α1,β1} else if k=1 then I.Se' 4 \ {α1,β1}
    else if k=2 then I.Se' 5 else univ
  let Sf_c:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Sf' 3 \ {α1,β1}
    else if k=1 then I.Sf' 4
    else if k=2 then (if I.ch 2 then (I.Sf' 5).erase α1 else I.Sf' 5)
    else univ
  have hSe_c0:4<=(Se_c 0).card:=by
    dsimp only [Se_c];rw [if_pos rfl];have:=I.hSeC 3;have:=cSg (I.Se' 3) {α1,β1};have:=cP2 α1 β1;omega
  obtain ⟨ce1,cf1,ce2,cf2,hcat1,hce1_m,hcf1_m,hcat2,hce2_m,hcf2_m,q85⟩ :=
    c2p (n:=5) (by decide) Se_c Sf_c
      (by omega)
      (by dsimp only [Se_c];rw [if_neg (by omega),if_pos rfl];have:=I.hSeC 4;have:=cSg (I.Se' 4) {α1,β1};have:=cP2 α1 β1;omega)
      (by intro k hk2 hk5;dsimp only [Se_c];rw [if_neg (by omega),if_neg (by omega)];split_ifs
          . exact (I.hSeC 5).trans' (by omega)
          . simp)
      (by dsimp only [Sf_c];rw [if_pos rfl];have:=I.hSfC 3;have:=cSg (I.Sf' 3) {α1,β1};have:=cP2 α1 β1;omega)
      (by intro k hk1 hk5;dsimp only [Sf_c];rw [if_neg (by omega)];split_ifs with hk1' hk2' hch2
          . exact I.hSfC 4
          . have:=I.hSfH 5 ((I.hchS 2).mpr hch2);have:=cEg (I.Sf' 5) α1;omega
          . exact I.hSfC 5
          . simp)
      (hSe_c0.trans' (by omega) |>.trans (card_le_card subset_union_left))
      3 (by decide) (by decide)
  let Rf1_of:(ℕ->Fin 10)->(ℕ->Fin 10)->Finset (Fin 10):=fun ce cf =>
    if I.ch 1 then I.Sf' 1 \ {ce 0,cf 1} else I.Sf' 1 \ {ce 0}
  obtain ⟨ce_c,cf_c,hcat,hce_m,hcf_m,hunion4⟩ :
      ∃ ce_c cf_c:ℕ->Fin 10,VCC 3 ce_c cf_c /\
        (∀ k<3,ce_c k∈Se_c k)/\(∀ k<3,cf_c k∈Sf_c k) /\
        4<=((I.Se' 1 \ {ce_c 0,ce_c 2,cf_c 2})∪Rf1_of ce_c cf_c).card:=by
    by_cases hch1:I.ch 1
    ·
      refine ⟨ce1,cf1,hcat1,hce1_m,hcf1_m,?_⟩
      dsimp only [Rf1_of];rw [if_pos hch1];have hSf1_5:5<=(I.Sf' 1).card:=I.hSfH 1 hch1;by_cases hcf1_in:cf1 1∈I.Sf' 1/\cf1 1≠ce1 0
      . have hne_e2:cf1 1≠ce1 2:=(hcat1.2.2 2 1 (by decide) (by decide) (by decide) (by decide)).symm
        have hne_f2:cf1 1≠cf1 2:=hcat1.2.1 1 2 (by decide) (by decide) (by decide)
        have q170:cf1 1∈I.Se' 1 \ {ce1 0,ce1 2,cf1 2} :=
          mem_sdiff.mpr ⟨hF1E1 hcf1_in.1,by simp [hcf1_in.2,hne_e2,hne_f2]⟩
        have q171:cf1 1∉I.Sf' 1 \ {ce1 0,cf1 1}:=by simp
        have hsub:insert (cf1 1) (I.Sf' 1 \ {ce1 0,cf1 1}) ⊆
            (I.Se' 1 \ {ce1 0,ce1 2,cf1 2})∪(I.Sf' 1 \ {ce1 0,cf1 1}) :=
          insert_subset_iff.mpr ⟨mem_union_left _ q170,subset_union_right⟩
        have h1:=card_le_card hsub;rw [card_insert_of_notMem q171] at h1;have h2:=cSg (I.Sf' 1) {ce1 0,cf1 1};have:=cP2 (ce1 0) (cf1 1);omega
      . have hsub:I.Sf' 1 \ {ce1 0}⊆I.Sf' 1 \ {ce1 0,cf1 1}:=fun z hz=>by
          rcases mem_sdiff.mp hz with ⟨hz1,hzn⟩;refine mem_sdiff.mpr ⟨hz1,by simp only [mem_insert,mem_singleton,not_or];exact ⟨by simpa using hzn,fun h=>hcf1_in ⟨h▸hz1,by simpa [h] using hzn⟩⟩⟩
        have h1:4<=(I.Sf' 1 \ {ce1 0,cf1 1}).card:=by
          have:=card_le_card hsub;have:=cSg (I.Sf' 1) {ce1 0};rw [card_singleton] at this;omega
        exact h1.trans (card_le_card subset_union_right)
    ·
      dsimp only [Rf1_of];simp only [if_neg hch1];by_cases hSf5:5<=(I.Sf' 1).card
      . refine ⟨ce1,cf1,hcat1,hce1_m,hcf1_m,?_⟩
        have h1:4<=(I.Sf' 1 \ {ce1 0}).card:=by have:=cSg (I.Sf' 1) {ce1 0};rw [card_singleton] at this;omega
        exact h1.trans (card_le_card subset_union_right)
      . have hSf4:(I.Sf' 1).card=4:=by have:=I.hSfC 1;omega
        have q86:(I.Se' 1 \ I.Sf' 1).card=2:=by
          rw [card_sdiff,inter_eq_left.mpr hF1E1,q35,hSf4]
        have hgood:∀ c0 cL fL:Fin 10,({cL,fL}:Finset (Fin 10))≠I.Se' 1 \ I.Sf' 1 ->
            4<=((I.Se' 1 \ {c0,cL,fL})∪(I.Sf' 1 \ {c0})).card:=by
          intro c0 cL fL hneq;have hex_z:∃ z∈I.Se' 1 \ I.Sf' 1,z∉({cL,fL}:Finset (Fin 10)):=by
            by_contra hall;push Not at hall
            exact hneq (eq_of_subset_of_card_le hall (by rw [q86];exact cP2 cL fL)).symm
          obtain ⟨z,hz,hz_not⟩:=hex_z;rcases mem_sdiff.mp hz with ⟨hz_Se,q45⟩;by_cases hzc0:z=c0
          . have hsub:I.Sf' 1⊆I.Sf' 1 \ {c0}:=fun x hx =>
              mem_sdiff.mpr ⟨hx,by simp;intro h;exact q45 (hzc0▸h▸hx)⟩
            exact (hSf4▸card_le_card hsub).trans (card_le_card subset_union_right)
          . have hz_in:z∈I.Se' 1 \ {c0,cL,fL}:=mem_sdiff.mpr ⟨hz_Se,by
              simp only [mem_insert,mem_singleton,not_or] at hz_not ⊢;exact ⟨hzc0,hz_not.1,hz_not.2⟩⟩
            have hsub:insert z (I.Sf' 1 \ {c0})⊆(I.Se' 1 \ {c0,cL,fL})∪(I.Sf' 1 \ {c0}) :=
              insert_subset_iff.mpr ⟨mem_union_left _ hz_in,subset_union_right⟩
            have h1:=card_le_card hsub;rw [card_insert_of_notMem (fun h=>q45 (mem_sdiff.mp h).1)] at h1
            have:=cSg (I.Sf' 1) {c0};rw [card_singleton] at this;omega
        by_cases h1eq:({ce1 2,cf1 2}:Finset (Fin 10))=I.Se' 1 \ I.Sf' 1
        . exact ⟨ce2,cf2,hcat2,hce2_m,hcf2_m,hgood (ce2 0) (ce2 2) (cf2 2) (fun h2=>q85 (h1eq.trans h2.symm))⟩
        . exact ⟨ce1,cf1,hcat1,hce1_m,hcf1_m,hgood (ce1 0) (ce1 2) (cf1 2) h1eq⟩
  let e3:=ce_c 0;let e4:=ce_c 1;let e5:=ce_c 2;let f3:=cf_c 0;let f4:=cf_c 1;let f5:=cf_c 2;rcases mem_sdiff.mp (by have h:=hce_m 0 (by decide);dsimp only [Se_c] at h;rwa [if_pos rfl] at h) with ⟨he3_in,he3N⟩
  rcases mem_sdiff.mp (by have h:=hce_m 1 (by decide);dsimp only [Se_c] at h;rwa [if_neg (by decide),if_pos rfl] at h) with ⟨he4_in,he4N⟩
  have he5_in:e5∈I.Se' 5:=by have h:=hce_m 2 (by decide);dsimp only [Se_c] at h;rwa [if_neg (by decide),if_neg (by decide),if_pos rfl] at h
  rcases mem_sdiff.mp (by have h:=hcf_m 0 (by decide);dsimp only [Sf_c] at h;rwa [if_pos rfl] at h) with ⟨hf3_in,hf3N⟩
  have hf4_in:f4∈I.Sf' 4:=by have h:=hcf_m 1 (by decide);dsimp only [Sf_c] at h;rwa [if_neg (by decide),if_pos rfl] at h
  have q46:f5∈I.Sf' 5/\(I.ch 2->f5≠α1):=by
    have hm:=hcf_m 2 (by decide);dsimp only [Sf_c] at hm;rw [if_neg (by omega),if_neg (by omega),if_pos rfl] at hm
    split_ifs at hm with hch2
    . rcases mem_erase.mp hm with ⟨h1,h2⟩;exact ⟨h2,fun _=>h1⟩
    . exact ⟨hm,fun h=>absurd h hch2⟩
  simp only [mem_insert,mem_singleton,not_or] at he3N he4N hf3N;let R_e0:=I.Se' 0 \ {e4,e5,f4,f5};let R_f0:=if I.ch 0 then I.Sf' 0 \ {e5,f5,f3} else I.Sf' 0 \ {e5,f5};let R_e1:=I.Se' 1 \ {e3,e5,f5};let R_f1:=Rf1_of ce_c cf_c;obtain ⟨e0,he0R,f0,hf0R,e1,he1R,f1,hf1R,he0f0,he0e1,he0f1,hf0e1,hf0f1,he1f1⟩ :=
    sdr4 (R0:=R_e0) (R1:=R_f0) (R2:=R_e1) (R3:=R_f1)
      (by dsimp only [R_e0];have:=I.hSeC 0;have:=cSg (I.Se' 0) {e4,e5,f4,f5};have:=cQ4 e4 e5 f4 f5;omega)
      (by dsimp only [R_f0];split_ifs with hch0
          . have:=I.hSfH 0 hch0;have:=cSg (I.Sf' 0) {e5,f5,f3};have:=cT3 e5 f5 f3;omega
          . have:=I.hSfC 0;have:=cSg (I.Sf' 0) {e5,f5};have:=cP2 e5 f5;omega)
      (by dsimp only [R_e1];have:=cSg (I.Se' 1) {e3,e5,f5};have:=cT3 e3 e5 f5;omega)
      (by dsimp only [R_f1,Rf1_of];split_ifs with hch1
          . have:=I.hSfH 1 hch1;have:=cSg (I.Sf' 1) {ce_c 0,cf_c 1};have:=cP2 (ce_c 0) (cf_c 1);omega
          . have:=I.hSfC 1;have:=cSg (I.Sf' 1) {ce_c 0};rw [card_singleton] at this;omega)
      hunion4
  rcases mem_sdiff.mp he0R with ⟨he0_in,he0N⟩;rcases mem_sdiff.mp he1R with ⟨he1_in,he1N⟩;simp only [mem_insert,mem_singleton,not_or] at he0N he1N;have q23:f0∈I.Sf' 0/\f0≠e5/\f0≠f5/\(I.ch 0->f0≠f3):=by
    dsimp only [R_f0] at hf0R;split_ifs at hf0R with hch0
    . rcases mem_sdiff.mp hf0R with ⟨h1,h2⟩;simp only [mem_insert,mem_singleton,not_or] at h2
      exact ⟨h1,h2.1,h2.2.1,fun _=>h2.2.2⟩
    . rcases mem_sdiff.mp hf0R with ⟨h1,h2⟩;simp only [mem_insert,mem_singleton,not_or] at h2
      exact ⟨h1,h2.1,h2.2,fun h=>absurd h hch0⟩
  have q47:f1∈I.Sf' 1/\f1≠e3/\(I.ch 1->f1≠f4):=by
    dsimp only [R_f1,Rf1_of] at hf1R;split_ifs at hf1R with hch1
    . rcases mem_sdiff.mp hf1R with ⟨h1,h2⟩;simp only [mem_insert,mem_singleton,not_or] at h2
      exact ⟨h1,h2.1,fun _=>h2.2⟩
    . rcases mem_sdiff.mp hf1R with ⟨h1,h2⟩;exact ⟨h1,by simpa using h2,fun h=>absurd h hch1⟩
  have q28:∀ c∈I.A 0,c∉I.Se' 0:=fun c hc=>by rw [I.hSeE 0];simp [hc]
  have q29:∀ c∈I.A 0,c∉I.Se' 1:=fun c hc=>by rw [I.hSeE 1];simp [cP6,hc]
  have q87:∀ c∈I.A 0,c∉I.Sf' 0:=fun c hc=>disjoint_left.mp (I.q0' 0) hc
  have q118:∀ c∈I.A 0,c∉I.Sf' 1:=fun c hc=>disjoint_left.mp hA0_Sf1 hc
  exact vC6e I e0 e1 β1 e3 e4 e5 f0 f1 α1 f3 f4 f5
    he0_in he1_in hβ1_Se2 he3_in he4_in he5_in q23.1 q47.1 hα1_Sf2 hf3_in hf4_in q46.1
    he0e1 (fun h=>q28 β1 hβ1_A0 (h▸he0_in)) he0N.1 he0N.2.1
    (fun h=>q29 β1 hβ1_A0 (h▸he1_in)) he1N.1 he1N.2.1
    (Ne.symm he3N.2) (Ne.symm he4N.2)
    (hcat.1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hcat.1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hcat.1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    hf0f1 (fun h=>q118 α1 hα1_A0 (h▸q47.1)) (Ne.symm hf3N.1)
    (hcat.2.1 0 1 (by decide) (by decide) (by decide))
    (hcat.2.1 1 2 (by decide) (by decide) (by decide)) q23.2.2.1.symm
    he0N.2.2.1 he0N.2.2.2 he0f0 he0f1
    he1N.2.2 hf0e1.symm he1f1 (fun h=>q29 α1 hα1_A0 (h▸he1_in))
    (Ne.symm (fun h=>q87 β1 hβ1_A0 (h▸q23.1))) (Ne.symm (fun h=>q118 β1 hβ1_A0 (h▸q47.1))) hβ1_ne (Ne.symm hf3N.2)
    q47.2.1.symm he3N.1 (hcat.2.2 0 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 0 1 (by decide) (by decide) (by decide) (by decide))
    he4N.1 (hcat.2.2 1 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 1 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 1 2 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 2 (by decide) (by decide) (by decide) (by decide)) q23.2.1.symm
    q23.2.2.2 q47.2.2 (fun h=>(q46.2 h).symm)
private theorem c5c4 (I:C6I) (h01:Disjoint (I.A 0) (I.A 1))
    (hA0_Sf1:Disjoint (I.A 0) (I.Sf' 1)) (_hA0_Sf2:Disjoint (I.A 0) (I.Sf' 2))
    (α2:Fin 10) (hα2_A1:α2∈I.A 1) (hα2_notA2:α2∉I.A 2)
    (β1:Fin 10) (hβ1_A0:β1∈I.A 0) (hβ1_A3:β1∈I.A 3) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  classical
  have hβ1_Se2:β1∈I.Se' 2:=by
    rw [I.hSeE 2];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [cP6,disjoint_left.mp h01 hβ1_A0,disjoint_left.mp I.hA02 hβ1_A0]⟩
  have hα2_Se3:α2∈I.Se' 3:=by
    rw [I.hSeE 3];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [cP6,hα2_notA2,disjoint_left.mp I.hA13 hα2_A1]⟩
  have hβ1_ne_α2:β1≠α2:=fun h=>disjoint_left.mp h01 hβ1_A0 (h▸hα2_A1)
  have q28:∀ c∈I.A 0,c∉I.Se' 0:=fun c hc=>by rw [I.hSeE 0];simp [hc]
  have q172:∀ c∈I.A 0,c∉I.Se' 1:=fun c hc=>by rw [I.hSeE 1];simp [cP6,hc]
  have q173:∀ c∈I.A 1,c∉I.Se' 1:=fun c hc=>by rw [I.hSeE 1];simp [hc]
  have hβ1_notSe4:β1∉I.Se' 4:=by rw [I.hSeE 4];simp [cP6,hβ1_A3]
  have hβ1_notSf0:β1∉I.Sf' 0:=disjoint_left.mp (I.q0' 0) hβ1_A0;have hβ1_notSf1:β1∉I.Sf' 1:=disjoint_left.mp hA0_Sf1 hβ1_A0;have hα2_notSf1:α2∉I.Sf' 1:=disjoint_left.mp (I.q0' 1) hα2_A1;obtain ⟨f2,hf2_in,hf2N⟩:=exSd (s:=I.Sf' 2) (t:={α2,β1})
    (by have:=I.hSfC 2;have:=cP2 α2 β1;omega)
  obtain ⟨f3,hf3_in,hf3N⟩:=exSd (s:=I.Sf' 3) (t:={f2,α2,β1})
    (by have:=I.hSfC 3;have:=cT3 f2 α2 β1;omega)
  simp only [mem_insert,mem_singleton,not_or] at hf2N hf3N;let Se4:=I.Se' 4 \ {α2,f2,f3};let Se5:=I.Se' 5 \ {α2,f3};let Se0:=I.Se' 0;let Se1:=(I.Se' 1).erase f2;let Sf4:=I.Sf' 4 \ {α2,f3};let Sf5:=if I.ch 2 then (I.Sf' 5).erase f2 else I.Sf' 5;let Sf0:=if I.ch 0 then (I.Sf' 0).erase f3 else I.Sf' 0;let Sf1:=(I.Sf' 1).erase f2;have hSe4:3<=Se4.card:=by dsimp only [Se4];have:=I.hSeC 4;have:=cSg (I.Se' 4) {α2,f2,f3};have:=cT3 α2 f2 f3;omega
  have hSe5:4<=Se5.card:=by dsimp only [Se5];have:=I.hSeC 5;have:=cSg (I.Se' 5) {α2,f3};have:=cP2 α2 f3;omega
  have hSe0:6<=Se0.card:=I.hSeC 0;have hSe1:5<=Se1.card:=by dsimp only [Se1];have:=I.hSeC 1;have:=cEg (I.Se' 1) f2;omega
  have hSf5:4<=Sf5.card:=by
    dsimp only [Sf5];split_ifs with hch2
    . have:=I.hSfH 5 ((I.hchS 2).mpr hch2);have:=cEg (I.Sf' 5) f2;omega
    . exact I.hSfC 5
  have hSf0:4<=Sf0.card:=by
    dsimp only [Sf0];split_ifs with hch0
    . have:=I.hSfH 0 hch0;have:=cEg (I.Sf' 0) f3;omega
    . exact I.hSfC 0
  obtain ⟨ce_c,cf_c,hcat,he4m,he5m,he0m,he1m,hf4m,hf5m,hf0m,hf1m,hopp1⟩ :
      ∃ ce cf:ℕ->Fin 10,VCC 4 ce cf /\
        ce 0∈Se4/\ce 1∈Se5/\ce 2∈Se0/\ce 3∈Se1 /\
        cf 0∈Sf4/\cf 1∈Sf5/\cf 2∈Sf0/\cf 3∈Sf1/\(I.ch 1->cf 0≠cf 3):=by
    by_cases hch1:I.ch 1
    . have hSf4_3:3<=Sf4.card:=by
        dsimp only [Sf4];have:=I.hSfH 4 ((I.hchS 1).mpr hch1);have:=cSg (I.Sf' 4) {α2,f3};have:=cP2 α2 f3;omega
      have hSf1_4:4<=Sf1.card:=by
        dsimp only [Sf1];have:=I.hSfH 1 hch1;have:=cEg (I.Sf' 1) f2;omega
      obtain ⟨ce,cf,hcat,h1,h2,h3,h4,h5,h6,h7,h8,hne⟩ :=
        ct4 Se4 Se5 Se0 Se1 Sf4 Sf5 Sf0 Sf1 hSe4 hSe5 hSe0 hSe1 hSf4_3 hSf5 hSf0 hSf1_4
      exact ⟨ce,cf,hcat,h1,h2,h3,h4,h5,h6,h7,h8,fun _=>hne⟩
    . let Se_f:ℕ->Finset (Fin 10):=fun k=>if k=0 then Se4 else if k=1 then Se5 else if k=2 then Se0 else Se1
      let Sf_f:ℕ->Finset (Fin 10):=fun k=>if k=0 then Sf4 else if k=1 then Sf5 else if k=2 then Sf0 else Sf1
      obtain ⟨ce,cf,hcat,hce_m,hcf_m⟩:=c5b (n:=4) (by decide) Se_f Sf_f
        (by dsimp only [Se_f];rw [if_pos rfl];omega)
        (by dsimp only [Se_f];rw [if_neg (by omega),if_pos rfl];omega)
        (by intro k hk2 hk4;dsimp only [Se_f];rw [if_neg (by omega),if_neg (by omega)];split_ifs;omega;exact hSe1)
        (by dsimp only [Sf_f];rw [if_pos rfl];dsimp only [Sf4];have:=I.hSfC 4;have:=cSg (I.Sf' 4) {α2,f3};have:=cP2 α2 f3;omega)
        (by intro k hk1 hk3;dsimp only [Sf_f];rw [if_neg (by omega)];split_ifs;exact hSf5;exact hSf0;omega)
        (by dsimp only [Sf_f];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)];dsimp only [Sf1];have:=I.hSfC 1;have:=cEg (I.Sf' 1) f2;omega)
        (by dsimp only [Se_f,Sf_f];rw [if_pos rfl,if_pos rfl];exact hSe4.trans (card_le_card subset_union_left))
      exact ⟨ce,cf,hcat,
        by have h:=hce_m 0 (by decide);dsimp only [Se_f] at h;rwa [if_pos rfl] at h,by have h:=hce_m 1 (by decide);dsimp only [Se_f] at h;rwa [if_neg (by decide),if_pos rfl] at h,
        by have h:=hce_m 2 (by decide);dsimp only [Se_f] at h;rwa [if_neg (by decide),if_neg (by decide),if_pos rfl] at h,by have h:=hce_m 3 (by decide);dsimp only [Se_f] at h;rwa [if_neg (by decide),if_neg (by decide),if_neg (by decide)] at h,
        by have h:=hcf_m 0 (by decide);dsimp only [Sf_f] at h;rwa [if_pos rfl] at h,by have h:=hcf_m 1 (by decide);dsimp only [Sf_f] at h;rwa [if_neg (by decide),if_pos rfl] at h,
        by have h:=hcf_m 2 (by decide);dsimp only [Sf_f] at h;rwa [if_neg (by decide),if_neg (by decide),if_pos rfl] at h,by have h:=hcf_m 3 (by decide);dsimp only [Sf_f] at h;rwa [if_neg (by decide),if_neg (by decide),if_neg (by decide)] at h,
        fun h=>absurd h hch1⟩
  let e4:=ce_c 0;let e5:=ce_c 1;let e0:=ce_c 2;let e1:=ce_c 3;let f4:=cf_c 0;let f5:=cf_c 1;let f0:=cf_c 2;let f1:=cf_c 3;rcases mem_sdiff.mp he4m with ⟨he4_in,he4N⟩;rcases mem_sdiff.mp he5m with ⟨he5_in,he5N⟩;rcases mem_erase.mp he1m with ⟨he1_f2,he1_in⟩;rcases mem_sdiff.mp hf4m with ⟨hf4_in,hf4N⟩;rcases mem_erase.mp hf1m with ⟨hf1_f2,hf1_in⟩;simp only [mem_insert,mem_singleton,not_or] at he4N he5N hf4N;have q46:f5∈I.Sf' 5/\(I.ch 2->f5≠f2):=by
    dsimp only [Sf5] at hf5m;split_ifs at hf5m with hch2
    . rcases mem_erase.mp hf5m with ⟨h1,h2⟩;exact ⟨h2,fun _=>h1⟩
    . exact ⟨hf5m,fun h=>absurd h hch2⟩
  have q23:f0∈I.Sf' 0/\(I.ch 0->f0≠f3):=by
    dsimp only [Sf0] at hf0m;split_ifs at hf0m with hch0
    . rcases mem_erase.mp hf0m with ⟨h1,h2⟩;exact ⟨h2,fun _=>h1⟩
    . exact ⟨hf0m,fun h=>absurd h hch0⟩
  exact vC6e I e0 e1 β1 α2 e4 e5 f0 f1 f2 f3 f4 f5
    he0m he1_in hβ1_Se2 hα2_Se3 he4_in he5_in q23.1 hf1_in hf2_in hf3_in hf4_in q46.1
    (hcat.1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun h=>q28 β1 hβ1_A0 (h▸he0m))
    (hcat.1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hcat.1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun h=>q172 β1 hβ1_A0 (h▸he1_in))
    (fun h=>q173 α2 hα2_A1 (h▸he1_in))
    (hcat.1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    hβ1_ne_α2 (Ne.symm (fun h=>hβ1_notSe4 (h▸he4_in)))
    (Ne.symm he4N.1) (Ne.symm he5N.1)
    (hcat.1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hcat.2.1 2 3 (by decide) (by decide) (by decide)) hf1_f2 (Ne.symm hf3N.1) (Ne.symm hf4N.2)
    (hcat.2.1 0 1 (by decide) (by decide) (by decide))
    (hcat.2.1 1 2 (by decide) (by decide) (by decide))
    (hcat.2.2 2 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 2 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 3 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 3 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 3 2 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 3 3 (by decide) (by decide) (by decide) (by decide)) he1_f2
    (Ne.symm (fun h=>hβ1_notSf0 (h▸q23.1))) (Ne.symm (fun h=>hβ1_notSf1 (h▸hf1_in))) (Ne.symm hf2N.2) (Ne.symm hf3N.2.2)
    (Ne.symm (fun h=>hα2_notSf1 (h▸hf1_in))) (Ne.symm hf2N.1) (Ne.symm hf3N.2.1) (Ne.symm hf4N.1)
    he4N.2.1 he4N.2.2
    (hcat.2.2 0 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 0 1 (by decide) (by decide) (by decide) (by decide))
    he5N.2
    (hcat.2.2 1 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 1 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 1 2 (by decide) (by decide) (by decide) (by decide))
    q23.2 (fun h=>(hopp1 h).symm) (fun h=>(q46.2 h).symm)
private theorem c5c5 (I:C6I) (h01:Disjoint (I.A 0) (I.A 1))
    (hA0_Sf1:Disjoint (I.A 0) (I.Sf' 1)) (hA0_Sf2:Disjoint (I.A 0) (I.Sf' 2))
    (hA0_A3:Disjoint (I.A 0) (I.A 3)) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  classical
  obtain ⟨α1,β1,hα1_ne_β1,hA0_eq⟩:=card_eq_two.mp (I.hAC 0);have hα1_A0:α1∈I.A 0:=by rw [hA0_eq];simp
  have hβ1_A0:β1∈I.A 0:=by rw [hA0_eq];simp
  have hα1_Se2:α1∈I.Se' 2:=by
    rw [I.hSeE 2];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [cP6,disjoint_left.mp h01 hα1_A0,disjoint_left.mp I.hA02 hα1_A0]⟩
  have hβ1_Se3:β1∈I.Se' 3:=by
    rw [I.hSeE 3];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [cP6,disjoint_left.mp I.hA02 hβ1_A0,disjoint_left.mp hA0_A3 hβ1_A0]⟩
  let γ2:=I.γ2;have hγ2_f1:γ2∈I.Sf' 1:=(mem_inter.mp I.hg2m).1;have hγ2_f3:γ2∈I.Sf' 3:=(mem_inter.mp I.hg2m).2;have hγ2_ne_α1:γ2≠α1:=fun h=>disjoint_left.mp hA0_Sf1 hα1_A0 (h▸hγ2_f1)
  have hγ2_ne_β1:γ2≠β1:=fun h=>disjoint_left.mp hA0_Sf1 hβ1_A0 (h▸hγ2_f1)
  have q28:∀ c∈I.A 0,c∉I.Se' 0:=fun c hc=>by rw [I.hSeE 0];simp [hc]
  have q29:∀ c∈I.A 0,c∉I.Se' 1:=fun c hc=>by rw [I.hSeE 1];simp [cP6,hc]
  have q87:∀ c∈I.A 0,c∉I.Sf' 0:=fun c hc=>disjoint_left.mp (I.q0' 0) hc
  have q119:∀ c∈I.A 0,c∉I.Sf' 2:=fun c hc=>disjoint_left.mp hA0_Sf2 hc
  let Se_c:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Se' 4 \ {α1,β1,γ2}
    else if k=1 then I.Se' 5 \ {β1,γ2}
    else (I.Se' 0).erase γ2
  let Sf_c:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Sf' 4 \ {β1,γ2}
    else if k=1 then I.Sf' 5
    else (I.Sf' 0).erase γ2
  have hSe4':3<=(Se_c 0).card:=by
    dsimp only [Se_c];rw [if_pos rfl];have:=I.hSeC 4;have:=cSg (I.Se' 4) {α1,β1,γ2};have:=cT3 α1 β1 γ2;omega
  obtain ⟨ce_c,cf_c,hcat,hce_m,hcf_m⟩:=c5b (n:=3) (by decide) Se_c Sf_c
    (by omega)
    (by dsimp only [Se_c];rw [if_neg (by omega),if_pos rfl];have:=I.hSeC 5;have:=cSg (I.Se' 5) {β1,γ2};have:=cP2 β1 γ2;omega)
    (by intro k hk2 hk3;dsimp only [Se_c];rw [if_neg (by omega),if_neg (by omega)];have:=I.hSeC 0;have:=cEg (I.Se' 0) γ2;omega)
    (by dsimp only [Sf_c];rw [if_pos rfl];have:=I.hSfC 4;have:=cSg (I.Sf' 4) {β1,γ2};have:=cP2 β1 γ2;omega)
    (by intro k hk1 hk2;dsimp only [Sf_c];rw [if_neg (by omega),if_pos (by omega)];exact I.hSfC 5)
    (by dsimp only [Sf_c];rw [if_neg (by omega),if_neg (by omega)];have:=I.hSfC 0;have:=cEg (I.Sf' 0) γ2;omega)
    (hSe4'.trans (card_le_card subset_union_left))
  let e4:=ce_c 0;let e5:=ce_c 1;let e0:=ce_c 2;let f4:=cf_c 0;let f5:=cf_c 1;let f0:=cf_c 2;rcases mem_sdiff.mp (by have h:=hce_m 0 (by decide);dsimp only [Se_c] at h;rwa [if_pos rfl] at h) with ⟨he4_in,he4N⟩
  rcases mem_sdiff.mp (by have h:=hce_m 1 (by decide);dsimp only [Se_c] at h;rwa [if_neg (by decide),if_pos rfl] at h) with ⟨he5_in,he5N⟩
  rcases mem_erase.mp (by have h:=hce_m 2 (by decide);dsimp only [Se_c] at h;rwa [if_neg (by decide),if_neg (by decide)] at h) with ⟨he0_γ2,he0_in⟩
  rcases mem_sdiff.mp (by have h:=hcf_m 0 (by decide);dsimp only [Sf_c] at h;rwa [if_pos rfl] at h) with ⟨hf4_in,hf4N⟩
  have hf5_in:f5∈I.Sf' 5:=by have h:=hcf_m 1 (by decide);dsimp only [Sf_c] at h;rwa [if_neg (by decide),if_pos rfl] at h
  rcases mem_erase.mp (by have h:=hcf_m 2 (by decide);dsimp only [Sf_c] at h;rwa [if_neg (by decide),if_neg (by decide)] at h) with ⟨hf0_γ2,hf0_in⟩
  simp only [mem_insert,mem_singleton,not_or] at he4N he5N hf4N;obtain ⟨e1,he1_in,he1N⟩:=exSd (s:=I.Se' 1) (t:={γ2,e5,e0,f5,f0})
    (by have:=I.hSeC 1;have:=cF5 γ2 e5 e0 f5 f0;omega)
  simp only [mem_insert,mem_singleton,not_or] at he1N;obtain ⟨f2,hf2_in,hf2_γ2,hf2_e4,hf2_e1,hf2_opp⟩ :
      ∃ f2∈I.Sf' 2,f2≠γ2/\f2≠e4/\f2≠e1/\(I.ch 2->f2≠f5):=by
    by_cases hch2:I.ch 2
    . obtain ⟨f2,hf2m,hf2N⟩:=exSd (s:=I.Sf' 2) (t:={γ2,e4,e1,f5})
        (by have:=I.hSfH 2 hch2;have:=cQ4 γ2 e4 e1 f5;omega)
      simp only [mem_insert,mem_singleton,not_or] at hf2N;exact ⟨f2,hf2m,hf2N.1,hf2N.2.1,hf2N.2.2.1,fun _=>hf2N.2.2.2⟩
    . obtain ⟨f2,hf2m,hf2N⟩:=exSd (s:=I.Sf' 2) (t:={γ2,e4,e1})
        (by have:=I.hSfC 2;have:=cT3 γ2 e4 e1;omega)
      simp only [mem_insert,mem_singleton,not_or] at hf2N;exact ⟨f2,hf2m,hf2N.1,hf2N.2.1,hf2N.2.2,fun h=>absurd h hch2⟩
  exact vC6e I e0 e1 α1 β1 e4 e5 f0 γ2 f2 γ2 f4 f5
    he0_in he1_in hα1_Se2 hβ1_Se3 he4_in he5_in hf0_in hγ2_f1 hf2_in hγ2_f3 hf4_in hf5_in
    (Ne.symm he1N.2.2.1) (fun h=>q28 α1 hα1_A0 (h▸he0_in))
    (hcat.1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hcat.1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun h=>q29 α1 hα1_A0 (h▸he1_in))
    (fun h=>q29 β1 hβ1_A0 (h▸he1_in)) he1N.2.1
    hα1_ne_β1 (Ne.symm he4N.1) (Ne.symm he4N.2.1) (Ne.symm he5N.1)
    (hcat.1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    hf0_γ2 hf2_γ2.symm hf2_γ2 (Ne.symm hf4N.2)
    (hcat.2.1 0 1 (by decide) (by decide) (by decide))
    (hcat.2.1 1 2 (by decide) (by decide) (by decide))
    (hcat.2.2 2 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 2 2 (by decide) (by decide) (by decide) (by decide)) he0_γ2
    he1N.2.2.2.1 he1N.2.2.2.2 he1N.1 hf2_e1.symm
    (Ne.symm (fun h=>q87 α1 hα1_A0 (h▸hf0_in))) hγ2_ne_α1.symm
    (Ne.symm (fun h=>q119 α1 hα1_A0 (h▸hf2_in))) hγ2_ne_α1.symm
    hγ2_ne_β1.symm (Ne.symm (fun h=>q119 β1 hβ1_A0 (h▸hf2_in))) hγ2_ne_β1.symm (Ne.symm hf4N.1)
    hf2_e4.symm he4N.2.2
    (hcat.2.2 0 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 0 1 (by decide) (by decide) (by decide) (by decide))
    he5N.2 (hcat.2.2 1 0 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 1 1 (by decide) (by decide) (by decide) (by decide))
    (hcat.2.2 1 2 (by decide) (by decide) (by decide) (by decide))
    (fun _=>hf0_γ2) (fun _=>(Ne.symm hf4N.2)) hf2_opp
theorem c5cs (I:C6I) (h01:Disjoint (I.A 0) (I.A 1))
    (h23:Disjoint (I.A 2) (I.A 3)) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  by_cases hb1:(I.A 0∩I.Sf' 1).Nonempty
  . obtain ⟨α1,hα1⟩:=hb1
    exact c5c1 I h01 h23 α1 (mem_inter.mp hα1).1 (mem_inter.mp hα1).2
  have hA0_Sf1:Disjoint (I.A 0) (I.Sf' 1) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hb1)
  by_cases hb2:(I.A 0∩I.Sf' 2).Nonempty
  . obtain ⟨α1,hα1⟩:=hb2
    exact c5c2 I h01 hA0_Sf1 α1 (mem_inter.mp hα1).1 (mem_inter.mp hα1).2
  have hA0_Sf2:Disjoint (I.A 0) (I.Sf' 2) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hb2)
  by_cases hb3:I.A 1=I.A 2
  . have hSe2_8:(I.Se' 2).card=8:=by
      rw [I.hSeE 2];change (univ \ (I.A 1∪I.A 2)).card=8;rw [hb3,union_idempotent,card_sdiff,inter_univ,card_univ,Fintype.card_fin,I.hAC]
    exact c5ac I (Or.inr hSe2_8)
  have hex_α2:∃ α2∈I.A 1,α2∉I.A 2:=by
    by_contra hall;push Not at hall
    exact hb3 (eq_of_subset_of_card_le hall (by rw [I.hAC,I.hAC]))
  obtain ⟨α2,hα2_A1,hα2_notA2⟩:=hex_α2;by_cases hb4:(I.A 0∩I.A 3).Nonempty
  . obtain ⟨β1,hβ1⟩:=hb4
    exact c5c4 I h01 hA0_Sf1 hA0_Sf2 α2 hα2_A1 hα2_notA2 β1 (mem_inter.mp hβ1).1 (mem_inter.mp hβ1).2
  have hA0_A3:Disjoint (I.A 0) (I.A 3) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hb4)
  exact c5c5 I h01 hA0_Sf1 hA0_Sf2 hA0_A3
theorem c5LC (I:C6I) :
    ∃ ce sp:Fin 6->Fin 10,VC6 I.Se' I.Sf' I.ch ce sp:=by
  have hle:(I.A 0∩I.A 1).card<=2 :=
    (card_le_card inter_subset_left).trans (by rw [I.hAC])
  have hcases:(I.A 0∩I.A 1).card=2\/(I.A 0∩I.A 1).card=1\/(I.A 0∩I.A 1).card=0:=by omega
  rcases hcases with ht2|ht1|ht0
  . exact c5a I ht2
  . exact c5_4b I ht1
  . have h01:Disjoint (I.A 0) (I.A 1) :=
      disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ht0)
    have hle23:(I.A 2∩I.A 3).card<=2 :=
      (card_le_card inter_subset_left).trans (by rw [I.hAC])
    have q174:(I.A 2∩I.A 3).card=2\/(I.A 2∩I.A 3).card=1\/(I.A 2∩I.A 3).card=0:=by omega
    rcases q174 with ht2'|ht1'|ht0'
    . have hrev:((rC6I I).A 0∩(rC6I I).A 1).card=2:=by
        change (I.A 3∩I.A 2).card=2;rw [inter_comm];exact ht2'
      obtain ⟨ce_r,sp_r,hv⟩:=c5a (rC6I I) hrev;exact vR6 I hv
    . have hrev:((rC6I I).A 0∩(rC6I I).A 1).card=1:=by
        change (I.A 3∩I.A 2).card=1;rw [inter_comm];exact ht1'
      obtain ⟨ce_r,sp_r,hv⟩:=c5_4b (rC6I I) hrev;exact vR6 I hv
    . exact c5cs I h01 (disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ht0'))
theorem c6Ex {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (hrg:∀ x:V,G.degree x=3) (hgirth:HGAL G 6)
    (v:Fin 6->V) (hv_inj:Function.Injective v)
    (hv_adj:∀ i:Fin 6,G.Adj (v i) (v (cN6 i)))
    (ψ0':(GP6 G (bSC6 G hrg hgirth v hv_inj hv_adj)).edgeSet->Fin 10)
    (hψ0':SEC (GP6 G (bSC6 G hrg hgirth v hv_inj hv_adj)) ψ0') :
    ∃ c:G.edgeSet->Fin 10,SEC G c:=by
  let geom:=bSC6 G hrg hgirth v hv_inj hv_adj;let F:=bC6F G hrg geom ψ0' hψ0';obtain ⟨ceC,spC,hvalid⟩:=c5LC F.toCycle6ListInput;exact lC6G geom F hvalid
theorem c6SI {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (hrg:∀ x:V,G.degree x=3) (hgirth:HGAL G 6)
    (v:Fin 6->V) (hv_inj:Function.Injective v)
    (hv_adj:∀ i:Fin 6,G.Adj (v i) (v (cN6 i)))
    (hIH:∀ (W:Type) [Fintype W] [DecidableEq W] (G':SimpleGraph W) [DecidableRel G'.Adj],
      Fintype.card W<Fintype.card V->(∀ w:W,G'.degree w<=3) ->
      ∃ c':G'.edgeSet->Fin 10,SEC G' c') :
    ∃ c:G.edgeSet->Fin 10,SEC G c:=by
  let geom:=bSC6 G hrg hgirth v hv_inj hv_adj;obtain ⟨ψ0',hψ0'⟩:=hIH (G6V geom) (GP6 G geom)
    (G6cl G geom) (G6d3 G hrg geom)
  exact c6Ex G hrg hgirth v hv_inj hv_adj ψ0' hψ0'
end C6M
end BlockC6
namespace BlockCase4
namespace C7M
open SimpleGraph Finset BlockC6.CatL
def HGAL {V:Type*} (G:SimpleGraph V) (n:ℕ):Prop :=
  ∀ (k:ℕ) (_hk:3<=k),k<n ->
    ∀ w:Fin k->V,Function.Injective w ->
      ¬ (∀ i:Fin k,G.Adj (w i) (w ⟨(i.val+1) % k,Nat.mod_lt _ (by omega)⟩))
def cNx {n:ℕ} (hn:0<n) (i:Fin n):Fin n :=
  ⟨(i.val+1) % n,Nat.mod_lt _ hn⟩
def cPr {n:ℕ} (hn:0<n) (i:Fin n):Fin n :=
  ⟨(i.val+n - 1) % n,Nat.mod_lt _ hn⟩
private lemma cycNext_prev {n:ℕ} (hn:0<n) (i:Fin n) :
    cNx hn (cPr hn i)=i:=by
  apply Fin.ext;dsimp [cNx,cPr]
  rcases eq_or_ne i.val 0 with h0|hpos
  . rw [h0];simp only [Nat.zero_add,Nat.mod_eq_of_lt (by omega:n - 1<n)]
    rw [show n - 1+1=n by omega,Nat.mod_self]
  . have hi:1<=i.val:=Nat.pos_of_ne_zero hpos
    have hlt:i.val<n:=i.isLt;have h1:(i.val+n - 1) % n=i.val - 1:=by
      have:i.val+n - 1=(i.val - 1)+n:=by omega
      rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [h1];have:i.val - 1+1=i.val:=by omega
    rw [this,Nat.mod_eq_of_lt hlt]
private lemma cycPrev_next {n:ℕ} (hn:0<n) (i:Fin n) :
    cPr hn (cNx hn i)=i:=by
  apply Fin.ext;dsimp [cNx,cPr]
  have hlt:i.val<n:=i.isLt;by_cases hlast:i.val+1=n
  . rw [hlast,Nat.mod_self];simp [Nat.mod_eq_of_lt (by omega:n - 1<n)];omega
  . rw [Nat.mod_eq_of_lt (by omega:i.val+1<n)]
    have:i.val+1+n - 1=i.val+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt hlt]
private lemma cycPrev_val {n:ℕ} (hn:0<n) (i:Fin n) :
    (cPr hn i).val=if i.val=0 then n - 1 else i.val - 1:=by
  dsimp [cPr];have hlt:=i.isLt;by_cases h0:i.val=0
  . rw [if_pos h0,h0];simp [Nat.mod_eq_of_lt (by omega:n - 1<n)]
  . rw [if_neg h0]
    have:i.val+n - 1=(i.val - 1)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
private lemma cycNext_val {n:ℕ} (hn:0<n) (i:Fin n) :
    (cNx hn i).val=if i.val+1=n then 0 else i.val+1:=by
  dsimp [cNx];have hlt:=i.isLt;by_cases hlast:i.val+1=n
  . rw [if_pos hlast,hlast,Nat.mod_self]
  . rw [if_neg hlast,Nat.mod_eq_of_lt (by omega)]
private lemma exAr {n:ℕ} (hn:4<=n) (i j:Fin n) (hne:i≠j) :
    ∃ (a b:Fin n) (d:ℕ),
      ((a=i/\b=j)\/(a=j/\b=i)) /\
      1<=d/\d<=n / 2/\(a.val+d) % n=b.val:=by
  have hi:=i.isLt;have hj:=j.isLt;have hne':i.val≠j.val:=fun h=>hne (Fin.ext h)
  by_cases hlt:i.val<j.val
  . by_cases hd:j.val - i.val<=n / 2
    . refine ⟨i,j,j.val - i.val,Or.inl ⟨rfl,rfl⟩,by omega,hd,?_⟩
      have:i.val+(j.val - i.val)=j.val:=by omega
      rw [this,Nat.mod_eq_of_lt hj]
    . refine ⟨j,i,n - (j.val - i.val),Or.inr ⟨rfl,rfl⟩,by omega,by omega,?_⟩
      have:j.val+(n - (j.val - i.val))=i.val+n:=by omega
      rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  . by_cases hd:i.val - j.val<=n / 2
    . refine ⟨j,i,i.val - j.val,Or.inr ⟨rfl,rfl⟩,by omega,hd,?_⟩
      have:j.val+(i.val - j.val)=i.val:=by omega
      rw [this,Nat.mod_eq_of_lt hi]
    . refine ⟨i,j,n - (i.val - j.val),Or.inl ⟨rfl,rfl⟩,by omega,by omega,?_⟩
      have:i.val+(n - (i.val - j.val))=j.val+n:=by omega
      rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
private lemma mod_add_inj {n a t1 t2 d:ℕ} (hd:d<n) (h1:t1<=d) (h2:t2<=d)
    (heq:(a+t1) % n=(a+t2) % n):t1=t2:=by
  have hq:∀ x,x<n->(a+x) % n=if a % n+x<n then a % n+x else a % n+x - n:=by
    intro x hx;rw [←Nat.mod_add_mod];have ha:a % n<n:=Nat.mod_lt a (by omega)
    split_ifs with h
    . exact Nat.mod_eq_of_lt h
    . calc (a % n+x) % n=(a % n+x - n+n) % n:=by congr 1;omega
        _=(a % n+x - n) % n:=Nat.add_mod_right _ _
        _=a % n+x - n:=Nat.mod_eq_of_lt (by omega)
  have h1':=hq t1 (by omega)
  have h2':=hq t2 (by omega)
  rw [h1',h2'] at heq;split_ifs at heq<;>omega
structure SCG {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} (hn:7<=n)
    (v:Fin n->V) where
  C:Finset V
  hC_def:C=univ.image v
  hvC:∀ i:Fin n,v i∈C
  hv_inj:Function.Injective v
  hv_adj:∀ i:Fin n,G.Adj (v i) (v (cNx (by omega) i))
  hCNA:∀ i j:Fin n,G.Adj (v i) (v j) ->
    j=cNx (by omega) i\/j=cPr (by omega) i
  u:Fin n->V
  hvu:∀ i:Fin n,G.Adj (v i) (u i)
  huC:∀ i:Fin n,u i∉C
  huUq:∀ i:Fin n,∀ w:V,G.Adj (v i) w->w∉C->w=u i
  hu_inj:Function.Injective u
  huNA:∀ i j:Fin n,¬ G.Adj (u i) (u j)
noncomputable def bSCG
    {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    {n:ℕ} (hn:7<=n)
    (hrg:∀ x:V,G.degree x=3)
    (hgirth:HGAL G n)
    (v:Fin n->V)
    (hv_inj:Function.Injective v)
    (hv_adj:∀ i:Fin n,G.Adj (v i) (v (cNx (by omega) i))) :
    SCG G hn v:=by
  classical
  have hn0:0<n:=by omega
  let C:Finset V:=univ.image v;have hvC:∀ i:Fin n,v i∈C:=fun i=>mem_image.mpr ⟨i,mem_univ i,rfl⟩
  have hCNA:∀ i j:Fin n,G.Adj (v i) (v j) ->
      j=cNx hn0 i\/j=cPr hn0 i:=by
    intro i j had;by_contra hcon
    push Not at hcon;have hne:i≠j:=fun h=>G.loopless.irrefl _ (h▸had)
    obtain ⟨a,b,d,hab_or,hd1,hd_half,hab_eq⟩:=exAr (by omega) i j hne
    have hab_adj:G.Adj (v a) (v b):=by
      rcases hab_or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      . exact had
      . exact had.symm
    have hd2:2<=d:=by
      by_contra hlt
      have hd_eq1:d=1:=by omega
      rw [hd_eq1] at hab_eq;have hba:b=cNx hn0 a:=Fin.ext hab_eq.symm;rcases hab_or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      . exact hcon.1 hba
      . exact hcon.2 (by rw [←cycPrev_next hn0 a,←hba])
    let w:Fin (d+1)->V:=fun t=>v ⟨(a.val+t.val) % n,Nat.mod_lt _ hn0⟩
    have hw_inj:Function.Injective w:=by
      intro t1 t2 heq;have hfin:=hv_inj heq;have hval:(a.val+t1.val) % n=(a.val+t2.val) % n:=congrArg Fin.val hfin;have ht1:t1.val<=d:=Nat.lt_succ_iff.mp t1.isLt;have ht2:t2.val<=d:=Nat.lt_succ_iff.mp t2.isLt;exact Fin.ext (mod_add_inj (by omega) ht1 ht2 hval)
    have hw_adj:∀ t:Fin (d+1),
        G.Adj (w t) (w ⟨(t.val+1) % (d+1),Nat.mod_lt _ (by omega)⟩):=by
      intro t;by_cases ht:t.val<d
      . have hmod:(t.val+1) % (d+1)=t.val+1:=Nat.mod_eq_of_lt (by omega)
        have hstep:=hv_adj ⟨(a.val+t.val) % n,Nat.mod_lt _ hn0⟩;dsimp only [w,cNx] at hstep ⊢;simp only [hmod];have hEq:((a.val+t.val) % n+1) % n=(a.val+(t.val+1)) % n:=by
          rw [Nat.mod_add_mod,Nat.add_assoc]
        convert hstep using 2
        exact Fin.ext hEq.symm
      . have htd:t.val=d:=by omega
        have hmod:(t.val+1) % (d+1)=0:=by rw [htd];exact Nat.mod_self _
        dsimp only [w];simp only [hmod];have hb':(⟨(a.val+t.val) % n,Nat.mod_lt _ hn0⟩:Fin n)=b:=Fin.ext (by rw [htd];exact hab_eq)
        have ha':(⟨(a.val+0) % n,Nat.mod_lt _ hn0⟩:Fin n)=a :=
          Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
        rw [hb',ha'];exact hab_adj.symm
    exact hgirth (d+1) (by omega) (by omega) w hw_inj hw_adj
  have hex_u:∀ i:Fin n,∃! w:V,G.Adj (v i) w/\w∉C:=by
    intro i;have hnb_C:(G.neighborFinset (v i)∩C)={v (cNx hn0 i),v (cPr hn0 i)}:=by
      ext x
      simp only [mem_inter,G.mem_neighborFinset,mem_insert,mem_singleton];constructor
      . rintro ⟨had,hxC⟩
        obtain ⟨j,_,rfl⟩:=mem_image.mp hxC;rcases hCNA i j had with rfl|rfl
        . exact Or.inl rfl
        . exact Or.inr rfl
      . rintro (rfl|rfl)
        . exact ⟨hv_adj i,hvC _⟩
        . have hprev:=hv_adj (cPr hn0 i)
          rw [cycNext_prev hn0 i] at hprev;exact ⟨hprev.symm,hvC _⟩
    have hnp_ne:v (cNx hn0 i)≠v (cPr hn0 i):=by
      intro h;have h1:=congrArg Fin.val (hv_inj h);rw [cycNext_val hn0 i,cycPrev_val hn0 i] at h1;have hi:=i.isLt;split_ifs at h1<;>omega
    have q74:((G.neighborFinset (v i)) \ C).card=1:=by
      have h1:=card_sdiff_add_card_inter (G.neighborFinset (v i)) C;rw [G.card_neighborFinset_eq_degree,hrg (v i),hnb_C,card_pair hnp_ne] at h1;omega
    obtain ⟨w,hw_eq⟩:=card_eq_one.mp q74;refine ⟨w,?_,?_⟩
    . have hw:w∈(G.neighborFinset (v i)) \ C:=by rw [hw_eq];exact mem_singleton_self w
      rcases mem_sdiff.mp hw with ⟨h1,h2⟩;exact ⟨(G.mem_neighborFinset _ _).mp h1,h2⟩
    . intro y ⟨hy1,hy2⟩
      have hy:y∈(G.neighborFinset (v i)) \ C :=
        mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hy1,hy2⟩
      rw [hw_eq] at hy;exact mem_singleton.mp hy
  let u:Fin n->V:=fun i=>(hex_u i).choose
  have hvu:∀ i:Fin n,G.Adj (v i) (u i):=fun i=>(hex_u i).choose_spec.1.1
  have huC:∀ i:Fin n,u i∉C:=fun i=>(hex_u i).choose_spec.1.2
  have huUq:∀ i:Fin n,∀ w:V,G.Adj (v i) w->w∉C->w=u i :=
    fun i w h1 h2=>(hex_u i).choose_spec.2 w ⟨h1,h2⟩
  have hu_inj:Function.Injective u:=by
    intro i j heq;by_contra hne
    obtain ⟨a,b,d,hab_or,hd1,hd_half,hab_eq⟩:=exAr (by omega) i j hne
    have huab:u a=u b:=by
      rcases hab_or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      . exact heq
      . exact heq.symm
    let w:Fin (d+2)->V:=fun t =>
      if ht:t.val<=d then v ⟨(a.val+t.val) % n,Nat.mod_lt _ hn0⟩ else u a
    have hw_inj:Function.Injective w:=by
      intro t1 t2 h;dsimp only [w] at h;by_cases h1:t1.val<=d<;>by_cases h2:t2.val<=d
      . rw [dif_pos h1,dif_pos h2] at h
        exact Fin.ext (mod_add_inj (by omega) h1 h2 (congrArg Fin.val (hv_inj h)))
      . rw [dif_pos h1,dif_neg h2] at h;exact absurd (h▸hvC _) (huC a)
      . rw [dif_neg h1,dif_pos h2] at h;exact absurd (h.symm▸hvC _) (huC a)
      . exact Fin.ext (by omega)
    have hw_adj:∀ t:Fin (d+2),
        G.Adj (w t) (w ⟨(t.val+1) % (d+2),Nat.mod_lt _ (by omega)⟩):=by
      intro t;by_cases ht1:t.val<d
      . have hmod:(t.val+1) % (d+2)=t.val+1:=Nat.mod_eq_of_lt (by omega)
        dsimp only [w];simp only [hmod];rw [dif_pos (by omega),dif_pos (by omega)]
        have hstep:=hv_adj ⟨(a.val+t.val) % n,Nat.mod_lt _ hn0⟩;dsimp only [cNx] at hstep;have hEq:((a.val+t.val) % n+1) % n=(a.val+(t.val+1)) % n:=by
          rw [Nat.mod_add_mod,Nat.add_assoc]
        convert hstep using 2;exact Fin.ext hEq.symm
      . by_cases ht2:t.val=d
        . have hmod:(t.val+1) % (d+2)=d+1:=by rw [ht2];exact Nat.mod_eq_of_lt (by omega)
          dsimp only [w];simp only [hmod];rw [dif_pos (by omega),dif_neg (by omega)]
          have hb':(⟨(a.val+t.val) % n,Nat.mod_lt _ hn0⟩:Fin n)=b :=
            Fin.ext (by rw [ht2];exact hab_eq)
          rw [hb',huab];exact hvu b
        . have ht3:t.val=d+1:=by omega
          have hmod:(t.val+1) % (d+2)=0:=by rw [ht3];exact Nat.mod_self _
          dsimp only [w];simp only [hmod];rw [dif_neg (by omega),dif_pos (by omega)]
          have ha':(⟨(a.val+0) % n,Nat.mod_lt _ hn0⟩:Fin n)=a :=
            Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
          rw [ha'];exact (hvu a).symm
    exact hgirth (d+2) (by omega) (by omega) w hw_inj hw_adj
  have huNA:∀ i j:Fin n,¬ G.Adj (u i) (u j):=by
    intro i j had;have hne:i≠j:=fun h=>G.loopless.irrefl _ (h▸had)
    obtain ⟨a,b,d,hab_or,hd1,hd_half,hab_eq⟩:=exAr (by omega) i j hne
    have q75:G.Adj (u a) (u b):=by
      rcases hab_or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      . exact had
      . exact had.symm
    have huab_ne:u a≠u b:=fun h=>by
      have:=hu_inj h
      rcases hab_or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      . exact hne this
      . exact hne this.symm
    let w:Fin (d+3)->V:=fun t =>
      if ht1:t.val<=d then v ⟨(a.val+t.val) % n,Nat.mod_lt _ hn0⟩
      else if ht2:t.val=d+1 then u b
      else u a
    have hw_inj:Function.Injective w:=by
      intro t1 t2 h;dsimp only [w] at h;by_cases h1:t1.val<=d
      . rw [dif_pos h1] at h
        by_cases h2:t2.val<=d
        . rw [dif_pos h2] at h
          exact Fin.ext (mod_add_inj (by omega) h1 h2 (congrArg Fin.val (hv_inj h)))
        . rw [dif_neg h2] at h
          by_cases h2':t2.val=d+1
          . rw [dif_pos h2'] at h;exact absurd (h▸hvC _) (huC b)
          . rw [dif_neg h2'] at h;exact absurd (h▸hvC _) (huC a)
      . rw [dif_neg h1] at h
        by_cases h1':t1.val=d+1
        . rw [dif_pos h1'] at h
          by_cases h2:t2.val<=d
          . rw [dif_pos h2] at h;exact absurd (h.symm▸hvC _) (huC b)
          . rw [dif_neg h2] at h
            by_cases h2':t2.val=d+1
            . exact Fin.ext (by omega)
            . rw [dif_neg h2'] at h;exact absurd h.symm huab_ne
        . rw [dif_neg h1'] at h
          by_cases h2:t2.val<=d
          . rw [dif_pos h2] at h;exact absurd (h.symm▸hvC _) (huC a)
          . rw [dif_neg h2] at h
            by_cases h2':t2.val=d+1
            . rw [dif_pos h2'] at h;exact absurd h huab_ne
            . exact Fin.ext (by omega)
    have hw_adj:∀ t:Fin (d+3),
        G.Adj (w t) (w ⟨(t.val+1) % (d+3),Nat.mod_lt _ (by omega)⟩):=by
      intro t;by_cases ht1:t.val<d
      . have hmod:(t.val+1) % (d+3)=t.val+1:=Nat.mod_eq_of_lt (by omega)
        dsimp only [w];simp only [hmod];rw [dif_pos (by omega),dif_pos (by omega)]
        have hstep:=hv_adj ⟨(a.val+t.val) % n,Nat.mod_lt _ hn0⟩;dsimp only [cNx] at hstep;have hEq:((a.val+t.val) % n+1) % n=(a.val+(t.val+1)) % n:=by
          rw [Nat.mod_add_mod,Nat.add_assoc]
        convert hstep using 2;exact Fin.ext hEq.symm
      . by_cases ht2:t.val=d
        . have hmod:(t.val+1) % (d+3)=d+1:=by rw [ht2];exact Nat.mod_eq_of_lt (by omega)
          dsimp only [w];simp only [hmod];rw [dif_pos (by omega),dif_neg (by omega),dif_pos trivial]
          have hb':(⟨(a.val+t.val) % n,Nat.mod_lt _ hn0⟩:Fin n)=b :=
            Fin.ext (by rw [ht2];exact hab_eq)
          rw [hb'];exact hvu b
        . by_cases ht3:t.val=d+1
          . have hmod:(t.val+1) % (d+3)=d+2:=by rw [ht3];exact Nat.mod_eq_of_lt (by omega)
            dsimp only [w];simp only [hmod];rw [dif_neg (by omega),dif_pos ht3,dif_neg (by omega),dif_neg (by omega)]
            exact q75.symm
          . have ht4:t.val=d+2:=by omega
            have hmod:(t.val+1) % (d+3)=0:=by rw [ht4];exact Nat.mod_self _
            dsimp only [w];simp only [hmod];rw [dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
            have ha':(⟨(a.val+0) % n,Nat.mod_lt _ hn0⟩:Fin n)=a :=
              Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
            rw [ha'];exact (hvu a).symm
    exact hgirth (d+3) (by omega) (by omega) w hw_inj hw_adj
  exact ⟨C,rfl,hvC,hv_inj,hv_adj,hCNA,u,hvu,huC,huUq,hu_inj,huNA⟩
abbrev GPV {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v):={x:V // x∉geom.C}
def GP {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v):SimpleGraph (GPV geom) where
  Adj a b :=
    G.Adj a.val b.val \/
    (a.val=geom.u ⟨0,by omega⟩/\b.val=geom.u ⟨2,by omega⟩) \/
    (a.val=geom.u ⟨2,by omega⟩/\b.val=geom.u ⟨0,by omega⟩) \/
    (a.val=geom.u ⟨1,by omega⟩/\b.val=geom.u ⟨3,by omega⟩) \/
    (a.val=geom.u ⟨3,by omega⟩/\b.val=geom.u ⟨1,by omega⟩)
  symm:=⟨fun a b h=>by
    rcases h with h|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
    . exact Or.inl h.symm
    . exact Or.inr (Or.inr (Or.inl ⟨h2,h1⟩))
    . exact Or.inr (Or.inl ⟨h2,h1⟩)
    . exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2,h1⟩)))
    . exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2,h1⟩)))⟩
  loopless:=⟨fun a h=>by
    rcases h with h|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
    . exact G.loopless.irrefl a.val h
    . exact absurd (congrArg Fin.val (geom.hu_inj (h1.symm.trans h2))) (by dsimp;omega)
    . exact absurd (congrArg Fin.val (geom.hu_inj (h1.symm.trans h2))) (by dsimp;omega)
    . exact absurd (congrArg Fin.val (geom.hu_inj (h1.symm.trans h2))) (by dsimp;omega)
    . exact absurd (congrArg Fin.val (geom.hu_inj (h1.symm.trans h2))) (by dsimp;omega)⟩
instance {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v):DecidableRel (GP G geom).Adj:=by
  intro a b;unfold GP;infer_instance
def g1E {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v):(GP G geom).edgeSet :=
  ⟨s(⟨geom.u ⟨0,by omega⟩,geom.huC _⟩,⟨geom.u ⟨2,by omega⟩,geom.huC _⟩),
    Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
def g2E {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v):(GP G geom).edgeSet :=
  ⟨s(⟨geom.u ⟨1,by omega⟩,geom.huC _⟩,⟨geom.u ⟨3,by omega⟩,geom.huC _⟩),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩
theorem GPcl {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v) :
    Fintype.card (GPV geom)<Fintype.card V:=by
  classical
  have hcard_C:geom.C.card=n:=by
    rw [geom.hC_def,card_image_of_injective _ geom.hv_inj,card_univ,Fintype.card_fin]
  have hsub:Fintype.card (GPV geom)=(univ \ geom.C).card:=by
    rw [Fintype.card_subtype];congr 1;ext x;simp
  rw [hsub,card_sdiff,inter_univ,card_univ,hcard_C];have hle:geom.C.card<=Fintype.card V:=Finset.card_le_univ geom.C;rw [hcard_C] at hle;omega
theorem GPd3 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v)
    (hrg:∀ x:V,G.degree x=3) :
    ∀ a:GPV geom,(GP G geom).degree a<=3:=by
  classical
  intro a;have hbase:∀ x:GPV geom,
      ((univ:Finset (GPV geom)).filter (fun b=>G.Adj x.val b.val)).card =
      ((G.neighborFinset x.val) \ geom.C).card:=by
    intro x;refine card_bij (fun b _=>b.val) ?_ ?_ ?_
    . intro b hb
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hb).2,b.2⟩
    . intro b₁ _ b₂ _ h;exact Subtype.ext h
    . intro w hw
      rcases mem_sdiff.mp hw with ⟨hnb,hwC⟩;exact ⟨⟨w,hwC⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hnb⟩,rfl⟩
  have hduo:∀ i:Fin n,((G.neighborFinset (geom.u i)) \ geom.C).card=2:=by
    intro i;have huniq:G.neighborFinset (geom.u i)∩geom.C={v i}:=by
      ext x
      simp only [mem_inter,G.mem_neighborFinset,mem_singleton];constructor
      . rintro ⟨had,hxC⟩
        rw [geom.hC_def] at hxC;obtain ⟨j,_,rfl⟩:=mem_image.mp hxC;rw [geom.hu_inj (geom.huUq j (geom.u i) had.symm (geom.huC i))]
      . rintro rfl;exact ⟨(geom.hvu i).symm,geom.hvC i⟩
    have hsum:=card_sdiff_add_card_inter (G.neighborFinset (geom.u i)) geom.C;rw [G.card_neighborFinset_eq_degree,hrg (geom.u i),huniq,card_singleton] at hsum;omega
  rw [←card_neighborFinset_eq_degree];let baseSet:Finset (GPV geom) :=
    (univ:Finset (GPV geom)).filter (fun b=>G.Adj a.val b.val)
  have q59:∀ (i j:Fin n),a.val=geom.u i ->
      (GP G geom).neighborFinset a⊆insert ⟨geom.u j,geom.huC j⟩ baseSet ->
      ((GP G geom).neighborFinset a).card<=3:=by
    intro i j ha hsub;calc ((GP G geom).neighborFinset a).card
       <=(insert ⟨geom.u j,geom.huC j⟩ baseSet).card:=card_le_card hsub
      _<=baseSet.card+1:=card_insert_le _ _
      _=((G.neighborFinset a.val) \ geom.C).card+1:=by rw [hbase a]
      _=3:=by rw [ha,hduo i]
  have hu_ne:∀ (p q:Fin n),p.val≠q.val->geom.u p≠geom.u q :=
    fun p q hpq h=>hpq (congrArg Fin.val (geom.hu_inj h))
  by_cases ha0:a.val=geom.u ⟨0,by omega⟩
  . refine q59 ⟨0,by omega⟩ ⟨2,by omega⟩ ha0 (fun b hb=>?_)
    rcases ((GP G geom).mem_neighborFinset a b).mp hb with h|⟨_,h2⟩|⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩
    . exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)
    . exact mem_insert.mpr (Or.inl (Subtype.ext h2))
    . exact absurd (ha0.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
    . exact absurd (ha0.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
    . exact absurd (ha0.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
  . by_cases ha2:a.val=geom.u ⟨2,by omega⟩
    . refine q59 ⟨2,by omega⟩ ⟨0,by omega⟩ ha2 (fun b hb=>?_)
      rcases ((GP G geom).mem_neighborFinset a b).mp hb with h|⟨h1,_⟩|⟨_,h2⟩|⟨h1,_⟩|⟨h1,_⟩
      . exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)
      . exact absurd (ha2.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
      . exact mem_insert.mpr (Or.inl (Subtype.ext h2))
      . exact absurd (ha2.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
      . exact absurd (ha2.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
    . by_cases ha1:a.val=geom.u ⟨1,by omega⟩
      . refine q59 ⟨1,by omega⟩ ⟨3,by omega⟩ ha1 (fun b hb=>?_)
        rcases ((GP G geom).mem_neighborFinset a b).mp hb with h|⟨h1,_⟩|⟨h1,_⟩|⟨_,h2⟩|⟨h1,_⟩
        . exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)
        . exact absurd (ha1.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
        . exact absurd (ha1.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
        . exact mem_insert.mpr (Or.inl (Subtype.ext h2))
        . exact absurd (ha1.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
      . by_cases ha3:a.val=geom.u ⟨3,by omega⟩
        . refine q59 ⟨3,by omega⟩ ⟨1,by omega⟩ ha3 (fun b hb=>?_)
          rcases ((GP G geom).mem_neighborFinset a b).mp hb with h|⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩|⟨_,h2⟩
          . exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)
          . exact absurd (ha3.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
          . exact absurd (ha3.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
          . exact absurd (ha3.symm.trans h1) (hu_ne _ _ (by dsimp;omega))
          . exact mem_insert.mpr (Or.inl (Subtype.ext h2))
        . have hsub:(GP G geom).neighborFinset a⊆baseSet:=by
            intro b hb;rcases ((GP G geom).mem_neighborFinset a b).mp hb with h|⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩
            . exact mem_filter.mpr ⟨mem_univ _,h⟩
            . exact absurd h1 ha0
            . exact absurd h1 ha2
            . exact absurd h1 ha1
            . exact absurd h1 ha3
          calc ((GP G geom).neighborFinset a).card
             <=baseSet.card:=card_le_card hsub
            _=((G.neighborFinset a.val) \ geom.C).card:=hbase a
            _<=(G.neighborFinset a.val).card:=card_le_card sdiff_subset
            _=3:=by rw [G.card_neighborFinset_eq_degree,hrg a.val]
noncomputable def lEG {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v)
    (e:G.edgeSet) (he:∀ x∈geom.C,x∉(e:Sym2 V)):(GP G geom).edgeSet:=by
  classical
  let a:=e.val.out.1;let b:=e.val.out.2;have hout:s(a,b)=(e:Sym2 V):=Quot.out_eq e.val;have hab:G.Adj a b:=by have h:=e.2;rw [←hout] at h;exact h
  have haC:a∉geom.C:=fun h=>he a h (hout▸Sym2.mem_mk_left a b)
  have hbC:b∉geom.C:=fun h=>he b h (hout▸Sym2.mem_mk_right a b)
  exact ⟨s(⟨a,haC⟩,⟨b,hbC⟩),Or.inl hab⟩
private lemma lEGm {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v)
    (e:G.edgeSet) (he:∀ x∈geom.C,x∉(e:Sym2 V)) (z:GPV geom) :
    z∈(lEG geom e he:Sym2 (GPV geom))↔z.val∈(e:Sym2 V):=by
  classical
  dsimp only [lEG];have hout:s(e.val.out.1,e.val.out.2)=(e:Sym2 V):=Quot.out_eq e.val;conv_rhs=>rw [←hout]
  simp only [Sym2.mem_iff];constructor
  . rintro (rfl|rfl)
    . exact Or.inl rfl
    . exact Or.inr rfl
  . rintro (h|h)
    . exact Or.inl (Subtype.ext h)
    . exact Or.inr (Subtype.ext h)
structure GPF {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v)
    (ψ0':(GP G geom).edgeSet->Fin 10) where
  E_H:Finset G.edgeSet
  hE_H_mem:∀ e:G.edgeSet,e∈E_H↔∀ x∈geom.C,x∉(e:Sym2 V)
  c_out:G.edgeSet->Fin 10
  hcOS:∀ e f:G.edgeSet,e∈E_H->f∈E_H->e≠f->c_out e=c_out f ->
    ∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y
  A:Fin n->Finset (Fin 10)
  hAM:∀ (i:Fin n) (e:G.edgeSet),e∈E_H->geom.u i∈(e:Sym2 V)->c_out e∈A i
  hAC:∀ i:Fin n,(A i).card=2
  hA02:Disjoint (A ⟨0,by omega⟩) (A ⟨2,by omega⟩)
  hA13:Disjoint (A ⟨1,by omega⟩) (A ⟨3,by omega⟩)
  ce:Fin n->G.edgeSet
  sp:Fin n->G.edgeSet
  hce_val:∀ i:Fin n,(ce i:Sym2 V)=s(v (cPr (by omega) i),v i)
  hsp_val:∀ i:Fin n,(sp i:Sym2 V)=s(v i,geom.u i)
  Se':Fin n->Finset (Fin 10)
  Sf':Fin n->Finset (Fin 10)
  hSeE:∀ i:Fin n,Se' i=univ \ (A (cPr (by omega) i)∪A i)
  hSeC:∀ i:Fin n,6<=(Se' i).card
  hSfC:∀ i:Fin n,4<=(Sf' i).card
  q0':∀ i:Fin n,Disjoint (A i) (Sf' i)
  hg1M:ψ0' (g1E G geom)∈Sf' ⟨0,by omega⟩∩Sf' ⟨2,by omega⟩
  hg2M:ψ0' (g2E G geom)∈Sf' ⟨1,by omega⟩∩Sf' ⟨3,by omega⟩
  hSeV:∀ (i:Fin n) (col:Fin 10),col∈Se' i->∀ f∈E_H,col=c_out f ->
    ∀ x∈(ce i:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y
  hSfV:∀ (i:Fin n) (col:Fin 10),col∈Sf' i->∀ f∈E_H,col=c_out f ->
    ∀ x∈(sp i:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y
noncomputable def bGPF
    {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    (geom:SCG G hn v)
    (hrg:∀ x:V,G.degree x=3)
    (ψ0':(GP G geom).edgeSet->Fin 10)
    (hψ0':SEC (GP G geom) ψ0') :
    GPF G geom ψ0':=by
  classical
  have hn0:0<n:=by omega
  let E_H:Finset G.edgeSet:=univ.filter (fun e=>∀ x∈geom.C,x∉(e:Sym2 V))
  let c_out:G.edgeSet->Fin 10:=fun e =>
    if he:∀ x∈geom.C,x∉(e:Sym2 V) then ψ0' (lEG geom e he) else 0
  have q17:∀ (e:G.edgeSet) (he:∀ x∈geom.C,x∉(e:Sym2 V)),
      c_out e=ψ0' (lEG geom e he):=fun e he=>dif_pos he
  have q31:∀ {e f:G.edgeSet} (he:∀ x∈geom.C,x∉(e:Sym2 V))
      (hf:∀ x∈geom.C,x∉(f:Sym2 V)),
      lEG geom e he=lEG geom f hf->e=f:=by
    intro e f he hf heq;apply Subtype.ext;ext z
    by_cases hzC:z∈geom.C
    . exact ⟨fun h=>absurd h (he z hzC),fun h=>absurd h (hf z hzC)⟩
    . rw [←lEGm geom e he ⟨z,hzC⟩,heq,lEGm geom f hf ⟨z,hzC⟩]
  have hcOS:∀ e f:G.edgeSet,e∈E_H->f∈E_H->e≠f->c_out e=c_out f ->
      ∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro e f heH hfH hne hcq x hx y hy;have he:=(mem_filter.mp heH).2;have hf:=(mem_filter.mp hfH).2;have hxC:x∉geom.C:=fun h=>he x h hx
    have hyC:y∉geom.C:=fun h=>hf y h hy
    rw [q17 e he,q17 f hf] at hcq;have hne':lEG geom e he≠lEG geom f hf :=
      fun h=>hne (q31 he hf h)
    have hst:=hψ0' _ _ hne' hcq ⟨x,hxC⟩ ((lEGm geom e he ⟨x,hxC⟩).mpr hx)
      ⟨y,hyC⟩ ((lEGm geom f hf ⟨y,hyC⟩).mpr hy)
    exact ⟨fun h=>hst.1 (Subtype.ext h),fun had=>hst.2 (Or.inl had)⟩
  let ce:Fin n->G.edgeSet:=fun i =>
    ⟨s(v (cPr hn0 i),v i),by
      have h:=geom.hv_adj (cPr hn0 i);rwa [cycNext_prev hn0 i] at h⟩
  let sp:Fin n->G.edgeSet:=fun i=>⟨s(v i,geom.u i),geom.hvu i⟩
  let E_inc:V->Finset G.edgeSet:=fun x=>E_H.filter (fun f=>x∈(f:Sym2 V))
  have hEIc:∀ x:V,x∉geom.C->(E_inc x).card=((G.neighborFinset x) \ geom.C).card:=by
    intro x hxC;refine card_bij
      (fun f hf=>if h:∃ w,(f:Sym2 V)=s(x,w) then h.choose else x) ?_ ?_ ?_
    . intro f hf
      rcases mem_filter.mp hf with ⟨hfH,hxf⟩;have hex:∃ w,(f:Sym2 V)=s(x,w):=Sym2.mem_iff_exists.mp hxf;rw [dif_pos hex];let w:=hex.choose;have hfw:(f:Sym2 V)=s(x,w):=hex.choose_spec;have had:G.Adj x w:=by have h:=f.2;rw [hfw] at h;exact h
      have hwC:w∉geom.C:=fun h =>
        (mem_filter.mp hfH).2 w h (by rw [hfw];exact Sym2.mem_mk_right x w)
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset x w).mpr had,hwC⟩
    . intro f₁ hf₁ f₂ hf₂ heq
      have hex1:=Sym2.mem_iff_exists.mp (mem_filter.mp hf₁).2;have hex2:=Sym2.mem_iff_exists.mp (mem_filter.mp hf₂).2;rw [dif_pos hex1,dif_pos hex2] at heq;exact Subtype.ext (hex1.choose_spec.trans (heq▸hex2.choose_spec.symm))
    . intro w hw
      rcases mem_sdiff.mp hw with ⟨hnb,hwC⟩;have had:G.Adj x w:=(G.mem_neighborFinset x w).mp hnb;let f:G.edgeSet:=⟨s(x,w),had⟩;have hfH:f∈E_H:=by
        refine mem_filter.mpr ⟨mem_univ _,fun z hzC hzf=>?_⟩
        rcases Sym2.mem_iff.mp hzf with rfl|rfl
        . exact hxC hzC
        . exact hwC hzC
      refine ⟨f,mem_filter.mpr ⟨hfH,Sym2.mem_mk_left x w⟩,?_⟩
      have hex:∃ y,(f:Sym2 V)=s(x,y):=⟨w,rfl⟩;rw [dif_pos hex];have hsw:s(x,w)=s(x,hex.choose):=hex.choose_spec;rcases Sym2.eq_iff.mp hsw with ⟨_,h2⟩|⟨_,h2⟩
      . exact h2.symm
      . exact absurd h2.symm (G.ne_of_adj had)
  have hduo:∀ i:Fin n,((G.neighborFinset (geom.u i)) \ geom.C).card=2:=by
    intro i;have huniq:G.neighborFinset (geom.u i)∩geom.C={v i}:=by
      ext x
      simp only [mem_inter,G.mem_neighborFinset,mem_singleton];constructor
      . rintro ⟨had,hxC⟩
        rw [geom.hC_def] at hxC;obtain ⟨j,_,rfl⟩:=mem_image.mp hxC;rw [geom.hu_inj (geom.huUq j (geom.u i) had.symm (geom.huC i))]
      . rintro rfl;exact ⟨(geom.hvu i).symm,geom.hvC i⟩
    have hsum:=card_sdiff_add_card_inter (G.neighborFinset (geom.u i)) geom.C;rw [G.card_neighborFinset_eq_degree,hrg (geom.u i),huniq,card_singleton] at hsum;omega
  let A:Fin n->Finset (Fin 10):=fun i=>(E_inc (geom.u i)).image c_out
  have hAC:∀ i:Fin n,(A i).card=2:=by
    intro i;have hinj:Set.InjOn c_out (E_inc (geom.u i)):=by
      intro f₁ hf₁ f₂ hf₂ heq;by_contra hne
      rcases mem_filter.mp hf₁ with ⟨hf₁H,hu1⟩;rcases mem_filter.mp hf₂ with ⟨hf₂H,hu2⟩;exact (hcOS f₁ f₂ hf₁H hf₂H hne heq (geom.u i) hu1 (geom.u i) hu2).1 rfl
    rw [card_image_of_injOn hinj,hEIc (geom.u i) (geom.huC i),hduo i]
  have q42:∀ (i j:Fin n),
      (GP G geom).Adj ⟨geom.u i,geom.huC i⟩ ⟨geom.u j,geom.huC j⟩ ->
      Disjoint (A i) (A j):=by
    intro i j had';rw [Finset.disjoint_left];intro col h1 h2;obtain ⟨f₁,hf₁,rfl⟩:=mem_image.mp h1;obtain ⟨f₂,hf₂,hcq⟩:=mem_image.mp h2;rcases mem_filter.mp hf₁ with ⟨hf₁H,hu1⟩;rcases mem_filter.mp hf₂ with ⟨hf₂H,hu2⟩;have he1:=(mem_filter.mp hf₁H).2;have he2:=(mem_filter.mp hf₂H).2;have hne:f₁≠f₂:=by
      rintro rfl
      have hu_ne:geom.u i≠geom.u j:=fun h=>by
        have hsub:(⟨geom.u i,geom.huC i⟩:GPV geom)=⟨geom.u j,geom.huC j⟩:=Subtype.ext h;rw [hsub] at had';exact (GP G geom).loopless.irrefl _ had'
      obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp hu1;have hw2:geom.u j∈(s(geom.u i,w):Sym2 V):=hw▸hu2;rcases Sym2.mem_iff.mp hw2 with h|rfl
      . exact hu_ne h.symm
      . exact geom.huNA i j (by have h:=f₁.2;rw [hw] at h;exact h)
    rw [q17 f₁ he1,q17 f₂ he2] at hcq;have hne':lEG geom f₁ he1≠lEG geom f₂ he2 :=
      fun h=>hne (q31 he1 he2 h)
    have hst:=hψ0' _ _ hne' hcq.symm
      ⟨geom.u i,geom.huC i⟩ ((lEGm geom f₁ he1 _).mpr hu1)
      ⟨geom.u j,geom.huC j⟩ ((lEGm geom f₂ he2 _).mpr hu2)
    exact hst.2 had'
  have hA02:Disjoint (A ⟨0,by omega⟩) (A ⟨2,by omega⟩) :=
    q42 ⟨0,by omega⟩ ⟨2,by omega⟩ (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hA13:Disjoint (A ⟨1,by omega⟩) (A ⟨3,by omega⟩) :=
    q42 ⟨1,by omega⟩ ⟨3,by omega⟩ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  let Se':Fin n->Finset (Fin 10):=fun i=>univ \ (A (cPr hn0 i)∪A i)
  let E_conf:G.edgeSet->Finset G.edgeSet:=fun e =>
    E_H.filter (fun f=>∃ x∈(e:Sym2 V),∃ y∈(f:Sym2 V),x=y\/G.Adj x y)
  let Sf':Fin n->Finset (Fin 10):=fun i=>univ \ ((E_conf (sp i)).image c_out)
  have hSeC:∀ i:Fin n,6<=(Se' i).card:=by
    intro i;dsimp only [Se'];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];have h1:(A (cPr hn0 i)∪A i).card<=(A (cPr hn0 i)).card+(A i).card :=
      card_union_le _ _
    rw [hAC,hAC] at h1;omega
  have hSfC:∀ i:Fin n,4<=(Sf' i).card:=by
    intro i;have hsub:E_conf (sp i)⊆((G.neighborFinset (geom.u i)) \ geom.C).biUnion (fun w=>E_inc w):=by
      intro f hf;rcases mem_filter.mp hf with ⟨hfH,x,hx,y,hy,hxy⟩;have hyC:y∉geom.C:=fun h=>(mem_filter.mp hfH).2 y h hy
      have q76:geom.u i∈(f:Sym2 V)\/G.Adj (geom.u i) y:=by
        dsimp only [sp] at hx;rcases Sym2.mem_iff.mp hx with rfl|rfl
        . rcases hxy with rfl|had
          . exact absurd (geom.hvC i) hyC
          . left;rwa [←geom.huUq i y had hyC]
        . rcases hxy with rfl|had
          . exact Or.inl hy
          . exact Or.inr had
      rcases q76 with huf|had
      . obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp huf
        have huw:G.Adj (geom.u i) w:=by have h:=f.2;rw [hw] at h;exact h
        have hwC:w∉geom.C:=fun h=>(mem_filter.mp hfH).2 w h (hw▸Sym2.mem_mk_right _ _)
        exact mem_biUnion.mpr ⟨w,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr huw,hwC⟩,
          mem_filter.mpr ⟨hfH,hw▸Sym2.mem_mk_right _ _⟩⟩
      . exact mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr had,hyC⟩,
          mem_filter.mpr ⟨hfH,hy⟩⟩
    have hccf:(E_conf (sp i)).card<=6:=by
      calc (E_conf (sp i)).card
         <=(((G.neighborFinset (geom.u i)) \ geom.C).biUnion (fun w=>E_inc w)).card :=
            card_le_card hsub
        _<=∑ w∈(G.neighborFinset (geom.u i)) \ geom.C,(E_inc w).card:=card_biUnion_le
        _<=∑ _w∈(G.neighborFinset (geom.u i)) \ geom.C,3:=by
            refine sum_le_sum fun w hw=>?_
            rw [hEIc w (mem_sdiff.mp hw).2];have h1:=card_le_card (sdiff_subset (s:=G.neighborFinset w) (t:=geom.C));rw [G.card_neighborFinset_eq_degree,hrg w] at h1;exact h1
        _=((G.neighborFinset (geom.u i)) \ geom.C).card * 3:=by simp
        _=6:=by rw [hduo i]
    have himg:((E_conf (sp i)).image c_out).card<=6:=card_image_le.trans hccf;dsimp only [Sf'];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  have q0':∀ i:Fin n,Disjoint (A i) (Sf' i):=by
    intro i;rw [Finset.disjoint_left];intro col hA hSf;obtain ⟨f,hf,rfl⟩:=mem_image.mp hA;rcases mem_filter.mp hf with ⟨hfH,huf⟩;have hconf:f∈E_conf (sp i) :=
      mem_filter.mpr ⟨hfH,geom.u i,Sym2.mem_mk_right _ _,geom.u i,huf,Or.inl rfl⟩
    exact (mem_sdiff.mp hSf).2 (mem_image.mpr ⟨f,hconf,rfl⟩)
  have q20:∀ (g:(GP G geom).edgeSet) (i j:Fin n),
      (g:Sym2 (GPV geom))=s(⟨geom.u i,geom.huC i⟩,⟨geom.u j,geom.huC j⟩) ->
      ψ0' g∈Sf' i:=by
    intro g i j hg_eq;refine mem_sdiff.mpr ⟨mem_univ _,fun himg=>?_⟩
    obtain ⟨f,hf,hcq⟩:=mem_image.mp himg;rcases mem_filter.mp hf with ⟨hfH,x,hx,y,hy,hxy⟩;have hfC:=(mem_filter.mp hfH).2;have hyC:y∉geom.C:=fun h=>hfC y h hy
    rw [q17 f hfC] at hcq;have hne':lEG geom f hfC≠g:=by
      intro heq;have hmi:⟨geom.u i,geom.huC i⟩∈(lEG geom f hfC:Sym2 (GPV geom)):=by
        rw [heq,hg_eq];exact Sym2.mem_mk_left _ _
      have hmj:⟨geom.u j,geom.huC j⟩∈(lEG geom f hfC:Sym2 (GPV geom)):=by
        rw [heq,hg_eq];exact Sym2.mem_mk_right _ _
      have hui:geom.u i∈(f:Sym2 V):=(lEGm geom f hfC _).mp hmi;have huj:geom.u j∈(f:Sym2 V):=(lEGm geom f hfC _).mp hmj;have hu_ne:geom.u i≠geom.u j:=by
        intro h;have h1:=g.2;rw [hg_eq] at h1;have hsub:(⟨geom.u i,geom.huC i⟩:GPV geom)=⟨geom.u j,geom.huC j⟩:=Subtype.ext h;rw [hsub] at h1;exact (GP G geom).loopless.irrefl _ h1
      obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp hui;rcases Sym2.mem_iff.mp (hw▸huj) with h|rfl
      . exact hu_ne h.symm
      . exact geom.huNA i j (by have h:=f.2;rw [hw] at h;exact h)
    have hui_g:⟨geom.u i,geom.huC i⟩∈(g:Sym2 (GPV geom)) :=
      hg_eq▸Sym2.mem_mk_left _ _
    have hy_f:⟨y,hyC⟩∈(lEG geom f hfC:Sym2 (GPV geom)) :=
      (lEGm geom f hfC _).mpr hy
    have hst:=hψ0' _ _ hne' hcq ⟨y,hyC⟩ hy_f ⟨geom.u i,geom.huC i⟩ hui_g;dsimp only [sp] at hx;rcases Sym2.mem_iff.mp hx with rfl|rfl
    . rcases hxy with rfl|had
      . exact absurd (geom.hvC i) hyC
      . exact hst.1 (Subtype.ext (geom.huUq i y had hyC))
    . rcases hxy with rfl|had
      . exact hst.1 rfl
      . exact hst.2 (Or.inl had.symm)
  have hg1M:ψ0' (g1E G geom)∈Sf' ⟨0,by omega⟩∩Sf' ⟨2,by omega⟩ :=
    mem_inter.mpr ⟨q20 (g1E G geom) ⟨0,by omega⟩ ⟨2,by omega⟩ rfl,
      q20 (g1E G geom) ⟨2,by omega⟩ ⟨0,by omega⟩ Sym2.eq_swap⟩
  have hg2M:ψ0' (g2E G geom)∈Sf' ⟨1,by omega⟩∩Sf' ⟨3,by omega⟩ :=
    mem_inter.mpr ⟨q20 (g2E G geom) ⟨1,by omega⟩ ⟨3,by omega⟩ rfl,
      q20 (g2E G geom) ⟨3,by omega⟩ ⟨1,by omega⟩ Sym2.eq_swap⟩
  have hSeV:∀ (i:Fin n) (col:Fin 10),col∈Se' i->∀ f∈E_H,col=c_out f ->
      ∀ x∈(ce i:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i col hcol f hfH hcq x hx y hy;have hyC:y∉geom.C:=fun h=>(mem_filter.mp hfH).2 y h hy
    have hnt:col∉A (cPr hn0 i)∪A i:=(mem_sdiff.mp hcol).2;dsimp only [ce] at hx;rcases Sym2.mem_iff.mp hx with rfl|rfl
    . refine ⟨fun h=>hyC (h▸geom.hvC _),fun had=>?_⟩
      rw [geom.huUq (cPr hn0 i) y had hyC] at hy;exact hnt (mem_union_left _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,hy⟩,hcq.symm⟩))
    . refine ⟨fun h=>hyC (h▸geom.hvC _),fun had=>?_⟩
      rw [geom.huUq i y had hyC] at hy;exact hnt (mem_union_right _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,hy⟩,hcq.symm⟩))
  have hSfV:∀ (i:Fin n) (col:Fin 10),col∈Sf' i->∀ f∈E_H,col=c_out f ->
      ∀ x∈(sp i:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i col hcol f hfH hcq x hx y hy;have hnt:col∉(E_conf (sp i)).image c_out:=(mem_sdiff.mp hcol).2;refine ⟨fun h=>hnt (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,x,hx,y,hy,Or.inl h⟩,hcq.symm⟩),
            fun h=>hnt (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,x,hx,y,hy,Or.inr h⟩,hcq.symm⟩)⟩
  exact ⟨E_H,fun e=>by simp [E_H],c_out,hcOS,A,
    fun i e he hui=>mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hui⟩,rfl⟩,
    hAC,hA02,hA13,ce,sp,
    fun _=>rfl,fun _=>rfl,Se',Sf',fun _=>rfl,hSeC,hSfC,q0',
    hg1M,hg2M,hSeV,hSfV⟩
def VCy {n:ℕ} (_hn:7<=n)
    (Se' Sf':Fin n->Finset (Fin 10)) (ceC spC:Fin n->Fin 10):Prop :=
  (∀ i,ceC i∈Se' i) /\
  (∀ i,spC i∈Sf' i) /\
  (∀ i j:Fin n,i≠j ->
    ((i.val+n - j.val) % n<=2\/(j.val+n - i.val) % n<=2)->ceC i≠ceC j) /\
  (∀ i j:Fin n,i≠j ->
    ((i.val+n - j.val) % n<=1\/(j.val+n - i.val) % n<=1)->spC i≠spC j) /\
  (∀ i j:Fin n,
    ((i.val+n - j.val) % n<=2\/(j.val+n - i.val) % n<=1)->ceC i≠spC j)
structure CLI (n:ℕ) (hn:7<=n) where
  A:Fin n->Finset (Fin 10)
  Se':Fin n->Finset (Fin 10)
  Sf':Fin n->Finset (Fin 10)
  γ1:Fin 10
  γ2:Fin 10
  hAC:∀ i:Fin n,(A i).card=2
  hA02:Disjoint (A ⟨0,by omega⟩) (A ⟨2,by omega⟩)
  hA13:Disjoint (A ⟨1,by omega⟩) (A ⟨3,by omega⟩)
  hSeE:∀ i:Fin n,Se' i=univ \ (A (cPr (by omega) i)∪A i)
  hSfC:∀ i:Fin n,4<=(Sf' i).card
  q0':∀ i:Fin n,Disjoint (A i) (Sf' i)
  hg1m:γ1∈Sf' ⟨0,by omega⟩∩Sf' ⟨2,by omega⟩
  hg2m:γ2∈Sf' ⟨1,by omega⟩∩Sf' ⟨3,by omega⟩
private lemma CLI.hSeC {n:ℕ} {hn:7<=n} (I:CLI n hn) (i:Fin n) :
    6<=(I.Se' i).card:=by
  rw [I.hSeE i,card_sdiff,inter_univ,card_univ,Fintype.card_fin];have h1:=card_union_le (I.A (cPr (by omega) i)) (I.A i)
  rw [I.hAC,I.hAC] at h1;omega
def GPF.toCycleListInput
    {V:Type} [Fintype V] [DecidableEq V]
    {G:SimpleGraph V} [DecidableRel G.Adj] {n:ℕ} {hn:7<=n} {v:Fin n->V}
    {geom:SCG G hn v} {ψ0':(GP G geom).edgeSet->Fin 10}
    (F:GPF G geom ψ0'):CLI n hn where
  A:=F.A
  Se':=F.Se'
  Sf':=F.Sf'
  γ1:=ψ0' (g1E G geom)
  γ2:=ψ0' (g2E G geom)
  hAC:=F.hAC
  hA02:=F.hA02
  hA13:=F.hA13
  hSeE:=F.hSeE
  hSfC:=F.hSfC
  q0':=F.q0'
  hg1m:=F.hg1M
  hg2m:=F.hg2M
private lemma cycSub_val {n:ℕ} (hn:0<n) (a b:Fin n) :
    (a.val+n - b.val) % n=if b.val<=a.val then a.val - b.val else a.val+n - b.val:=by
  have ha:=a.isLt;have hb:=b.isLt;split_ifs with h
  . have:a.val+n - b.val=(a.val - b.val)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  . exact Nat.mod_eq_of_lt (by omega)
theorem lCyG
    {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} (hn:7<=n)
    (v:Fin n->V) (geom:SCG G hn v)
    (ψ0':(GP G geom).edgeSet->Fin 10)
    (F:GPF G geom ψ0')
    (ceC spC:Fin n->Fin 10)
    (hvalid:VCy hn F.Se' F.Sf' ceC spC) :
    ∃ c:G.edgeSet->Fin 10,SEC G c:=by
  classical
  have hn0:0<n:=by omega
  rcases hvalid with ⟨hce_in,hsp_in,hce_ce,hsp_sp,hce_sp⟩;have q21:∀ i j:Fin n,G.Adj (v i) (v j) ->
      (i.val+1) % n=j.val\/(j.val+1) % n=i.val:=by
    intro i j had;rcases geom.hCNA i j had with rfl|rfl
    . exact Or.inl rfl
    . right;exact congrArg Fin.val (cycNext_prev hn0 i)
  have q60:∀ i j:Fin n,G.Adj (v i) (geom.u j)->i=j:=fun i j had =>
    geom.hu_inj (geom.huUq i (geom.u j) had (geom.huC j)).symm
  have q88:∀ a b:Fin n,
      (a.val+n - b.val) % n ≥ 2->(b.val+n - a.val) % n ≥ 2 ->
      a≠b/\¬ G.Adj (v a) (v b):=by
    intro a b h1 h2;rw [cycSub_val hn0 a b] at h1;rw [cycSub_val hn0 b a] at h2;have ha:=a.isLt;have hb:=b.isLt;have hne:a≠b:=fun h=>by subst h;simp at h1
    refine ⟨hne,fun had=>?_⟩
    rcases q21 a b had with h|h
    . by_cases hlast:a.val+1=n
      . rw [hlast,Nat.mod_self] at h;split_ifs at h1 h2<;>omega
      . rw [Nat.mod_eq_of_lt (by omega:a.val+1<n)] at h;split_ifs at h1 h2<;>omega
    . by_cases hlast:b.val+1=n
      . rw [hlast,Nat.mod_self] at h;split_ifs at h1 h2<;>omega
      . rw [Nat.mod_eq_of_lt (by omega:b.val+1<n)] at h;split_ifs at h1 h2<;>omega
  have q175:∀ i j:Fin n,i≠j->ceC i=ceC j ->
      ∀ x∈(F.ce i:Sym2 V),∀ y∈(F.ce j:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i j hne hcq x hx y hy;have hnt:¬ ((i.val+n - j.val) % n<=2\/(j.val+n - i.val) % n<=2) :=
      fun h=>hce_ce i j hne h hcq
    push Not at hnt;have h1:=hnt.1;have h2:=hnt.2
    rw [cycSub_val hn0 i j] at h1;rw [cycSub_val hn0 j i] at h2;have hi:=i.isLt;have hj:=j.isLt;rw [F.hce_val i] at hx;rw [F.hce_val j] at hy;have hpair:∀ a b:Fin n,(a=cPr hn0 i\/a=i)->(b=cPr hn0 j\/b=j) ->
        a≠b/\¬ G.Adj (v a) (v b):=by
      intro a b ha hb;refine q88 a b ?_ ?_<;>(
        rw [cycSub_val hn0];have ha_v:a.val=(cPr hn0 i).val\/a.val=i.val:=ha.imp (congrArg Fin.val) (congrArg Fin.val);have hb_v:b.val=(cPr hn0 j).val\/b.val=j.val:=hb.imp (congrArg Fin.val) (congrArg Fin.val);rw [cycPrev_val hn0 i] at ha_v;rw [cycPrev_val hn0 j] at hb_v;rcases ha_v with ha_v|ha_v<;>rcases hb_v with hb_v|hb_v<;>split_ifs at h1 h2 ha_v hb_v ⊢<;>omega)
    rcases Sym2.mem_iff.mp hx with rfl|rfl<;>rcases Sym2.mem_iff.mp hy with rfl|rfl
    . have hp:=hpair (cPr hn0 i) (cPr hn0 j) (Or.inl rfl) (Or.inl rfl)
      exact ⟨fun h=>hp.1 (geom.hv_inj h),hp.2⟩
    . have hp:=hpair (cPr hn0 i) j (Or.inl rfl) (Or.inr rfl)
      exact ⟨fun h=>hp.1 (geom.hv_inj h),hp.2⟩
    . have hp:=hpair i (cPr hn0 j) (Or.inr rfl) (Or.inl rfl)
      exact ⟨fun h=>hp.1 (geom.hv_inj h),hp.2⟩
    . have hp:=hpair i j (Or.inr rfl) (Or.inr rfl)
      exact ⟨fun h=>hp.1 (geom.hv_inj h),hp.2⟩
  have q176:∀ i j:Fin n,i≠j->spC i=spC j ->
      ∀ x∈(F.sp i:Sym2 V),∀ y∈(F.sp j:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i j hne hcq x hx y hy;have hnt:¬ ((i.val+n - j.val) % n<=1\/(j.val+n - i.val) % n<=1) :=
      fun h=>hsp_sp i j hne h hcq
    push Not at hnt;have hp:=q88 i j (by omega) (by omega)
    rw [F.hsp_val i] at hx;rw [F.hsp_val j] at hy;rcases Sym2.mem_iff.mp hx with rfl|rfl<;>rcases Sym2.mem_iff.mp hy with rfl|rfl
    . exact ⟨fun h=>hp.1 (geom.hv_inj h),hp.2⟩
    . exact ⟨fun h=>geom.huC j (h▸geom.hvC i),fun had=>hp.1 (q60 i j had)⟩
    . exact ⟨fun h=>geom.huC i (h.symm▸geom.hvC j),fun had=>hp.1 (q60 j i had.symm).symm⟩
    . exact ⟨fun h=>hp.1 (geom.hu_inj h),geom.huNA i j⟩
  have q120:∀ i j:Fin n,ceC i=spC j ->
      ∀ x∈(F.ce i:Sym2 V),∀ y∈(F.sp j:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro i j hcq x hx y hy;have hnt:¬ ((i.val+n - j.val) % n<=2\/(j.val+n - i.val) % n<=1) :=
      fun h=>hce_sp i j h hcq
    push Not at hnt;have h1:=hnt.1;have h2:=hnt.2
    rw [cycSub_val hn0 i j] at h1;rw [cycSub_val hn0 j i] at h2;have hi:=i.isLt;have hj:=j.isLt;have hpair:∀ a:Fin n,(a=cPr hn0 i\/a=i)->a≠j/\¬ G.Adj (v a) (v j):=by
      intro a ha;refine q88 a j ?_ ?_<;>(
        rw [cycSub_val hn0];have ha_v:a.val=(cPr hn0 i).val\/a.val=i.val:=ha.imp (congrArg Fin.val) (congrArg Fin.val);rw [cycPrev_val hn0 i] at ha_v;rcases ha_v with ha_v|ha_v<;>split_ifs at h1 h2 ha_v ⊢<;>omega)
    rw [F.hce_val i] at hx;rw [F.hsp_val j] at hy;rcases Sym2.mem_iff.mp hx with rfl|rfl<;>rcases Sym2.mem_iff.mp hy with rfl|rfl
    . have hp:=hpair (cPr hn0 i) (Or.inl rfl);exact ⟨fun h=>hp.1 (geom.hv_inj h),hp.2⟩
    . have hp:=hpair (cPr hn0 i) (Or.inl rfl)
      exact ⟨fun h=>geom.huC j (h▸geom.hvC _),fun had=>hp.1 (q60 _ j had)⟩
    . have hp:=hpair i (Or.inr rfl);exact ⟨fun h=>hp.1 (geom.hv_inj h),hp.2⟩
    . have hp:=hpair i (Or.inr rfl)
      exact ⟨fun h=>geom.huC j (h▸geom.hvC _),fun had=>hp.1 (q60 _ j had)⟩
  have q66:Function.Injective F.ce:=by
    intro i j h;have h1:(s(v (cPr hn0 i),v i):Sym2 V)=s(v (cPr hn0 j),v j):=by
      rw [←F.hce_val i,←F.hce_val j];exact congrArg Subtype.val h
    rcases Sym2.eq_iff.mp h1 with ⟨_,hb⟩|⟨ha,hb⟩
    . exact geom.hv_inj hb
    . have h3:cPr hn0 (cPr hn0 i)=i:=by rw [geom.hv_inj ha,geom.hv_inj hb]
      have h4:=congrArg Fin.val h3;rw [cycPrev_val hn0,cycPrev_val hn0] at h4;have hi:=i.isLt;split_ifs at h4<;>omega
  have q67:Function.Injective F.sp:=by
    intro i j h;have h1:(s(v i,geom.u i):Sym2 V)=s(v j,geom.u j):=by
      rw [←F.hsp_val i,←F.hsp_val j];exact congrArg Subtype.val h
    rcases Sym2.eq_iff.mp h1 with ⟨ha,_⟩|⟨ha,_⟩
    . exact geom.hv_inj ha
    . exact absurd (ha▸geom.hvC i) (geom.huC j)
  have q68:∀ i j,F.ce i≠F.sp j:=by
    intro i j h;have h0:(s(v (cPr hn0 i),v i):Sym2 V)=s(v j,geom.u j):=by
      rw [←F.hce_val i,←F.hsp_val j];exact congrArg Subtype.val h
    have h1:geom.u j∈(s(v (cPr hn0 i),v i):Sym2 V):=h0.symm▸Sym2.mem_mk_right _ _;rcases Sym2.mem_iff.mp h1 with h'|h'
    . exact geom.huC j (h'▸geom.hvC _)
    . exact geom.huC j (h'▸geom.hvC _)
  have q39:∀ i,F.ce i∉F.E_H:=fun i hH =>
    (F.hE_H_mem (F.ce i)).mp hH (v i) (geom.hvC i) (F.hce_val i▸Sym2.mem_mk_right _ _)
  have q40:∀ i,F.sp i∉F.E_H:=fun i hH =>
    (F.hE_H_mem (F.sp i)).mp hH (v i) (geom.hvC i) (F.hsp_val i▸Sym2.mem_mk_left _ _)
  have h_part:∀ e:G.edgeSet,(∃ i:Fin n,e=F.ce i)\/(∃ i:Fin n,e=F.sp i)\/e∈F.E_H:=by
    intro e;by_cases hH:e∈F.E_H
    . exact Or.inr (Or.inr hH)
    . have hexC:∃ z∈geom.C,z∈(e:Sym2 V):=by
        by_contra hall;push Not at hall
        exact hH ((F.hE_H_mem e).mpr hall)
      obtain ⟨z,hzC,hze⟩:=hexC;rw [geom.hC_def] at hzC;obtain ⟨i,_,rfl⟩:=mem_image.mp hzC;obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp hze;have hvw:G.Adj (v i) w:=by have h2:=e.2;rw [hw] at h2;exact h2
      by_cases hwC:w∈geom.C
      . rw [geom.hC_def] at hwC
        obtain ⟨j,_,rfl⟩:=mem_image.mp hwC;rcases geom.hCNA i j hvw with rfl|rfl
        . left;refine ⟨cNx hn0 i,Subtype.ext ?_⟩
          rw [F.hce_val,cycPrev_next hn0 i,hw]
        . left;refine ⟨i,Subtype.ext ?_⟩
          rw [F.hce_val,hw,Sym2.eq_swap]
      . rw [geom.huUq i w hvw hwC] at hw
        exact Or.inr (Or.inl ⟨i,Subtype.ext (hw.trans (F.hsp_val i).symm)⟩)
  let c:G.edgeSet->Fin 10:=fun e =>
    if h:∃ i:Fin n,e=F.ce i then ceC h.choose
    else if h2:∃ i:Fin n,e=F.sp i then spC h2.choose
    else F.c_out e
  have hc_ce:∀ i,c (F.ce i)=ceC i:=by
    intro i;have hex:∃ k,F.ce i=F.ce k:=⟨i,rfl⟩;dsimp only [c];rw [dif_pos hex];exact congrArg ceC (q66 hex.choose_spec).symm
  have hc_sp:∀ i,c (F.sp i)=spC i:=by
    intro i;have hnc:¬ ∃ k,F.sp i=F.ce k:=fun ⟨k,hk⟩=>q68 k i hk.symm
    have hex:∃ k,F.sp i=F.sp k:=⟨i,rfl⟩;dsimp only [c];rw [dif_neg hnc,dif_pos hex];exact congrArg spC (q67 hex.choose_spec).symm
  have hc_H:∀ f∈F.E_H,c f=F.c_out f:=by
    intro f hfH;have hnc:¬ ∃ k,f=F.ce k:=fun ⟨k,hk⟩=>q39 k (hk▸hfH)
    have hns:¬ ∃ k,f=F.sp k:=fun ⟨k,hk⟩=>q40 k (hk▸hfH)
    dsimp only [c];rw [dif_neg hnc,dif_neg hns]
  have flip:∀ {e f:G.edgeSet},
      (∀ x∈(f:Sym2 V),∀ y∈(e:Sym2 V),x≠y/\¬ G.Adj x y) ->
      (∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y) :=
    fun h x hx y hy=>⟨(h y hy x hx).1.symm,fun had=>(h y hy x hx).2 had.symm⟩
  refine ⟨c,fun e f hne hcq=>?_⟩
  rcases h_part e with ⟨i,rfl⟩|⟨i,rfl⟩|heH <;> rcases h_part f with ⟨j,rfl⟩|⟨j,rfl⟩|hfH
  . rw [hc_ce,hc_ce] at hcq;exact q175 i j (fun h=>hne (congrArg F.ce h)) hcq
  . rw [hc_ce,hc_sp] at hcq;exact q120 i j hcq
  . rw [hc_ce,hc_H f hfH] at hcq;exact F.hSeV i (ceC i) (hce_in i) f hfH hcq
  . rw [hc_sp,hc_ce] at hcq;exact flip (q120 j i hcq.symm)
  . rw [hc_sp,hc_sp] at hcq;exact q176 i j (fun h=>hne (congrArg F.sp h)) hcq
  . rw [hc_sp,hc_H f hfH] at hcq;exact F.hSfV i (spC i) (hsp_in i) f hfH hcq
  . rw [hc_H e heH,hc_ce] at hcq;exact flip (F.hSeV j (ceC j) (hce_in j) e heH hcq.symm)
  . rw [hc_H e heH,hc_sp] at hcq;exact flip (F.hSfV j (spC j) (hsp_in j) e heH hcq.symm)
  . rw [hc_H e heH,hc_H f hfH] at hcq;exact F.hcOS e f heH hfH hne hcq
def rIx {n:ℕ} (hn:7<=n) (i:Fin n):Fin n :=
  ⟨(3+n - i.val) % n,Nat.mod_lt _ (by omega)⟩
private lemma revIdx_val {n:ℕ} (hn:7<=n) (i:Fin n) :
    (rIx hn i).val=if i.val<=3 then 3 - i.val else 3+n - i.val:=by
  dsimp [rIx];have hi:=i.isLt;split_ifs with h
  . have:3+n - i.val=(3 - i.val)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  . exact Nat.mod_eq_of_lt (by omega)
private lemma revIdx_invol {n:ℕ} (hn:7<=n) (i:Fin n) :
    rIx hn (rIx hn i)=i:=by
  apply Fin.ext;rw [revIdx_val,revIdx_val];have hi:=i.isLt
  split_ifs<;>omega
private lemma revIdx_prev {n:ℕ} (hn:7<=n) (i:Fin n) :
    rIx hn (cPr (by omega) i)=cNx (by omega) (rIx hn i):=by
  apply Fin.ext;rw [revIdx_val,cycNext_val,cycPrev_val,revIdx_val];have hi:=i.isLt
  split_ifs<;>omega
private lemma revIdx_next {n:ℕ} (hn:7<=n) (i:Fin n) :
    rIx hn (cNx (by omega) i)=cPr (by omega) (rIx hn i):=by
  apply Fin.ext;rw [revIdx_val,cycPrev_val,cycNext_val,revIdx_val];have hi:=i.isLt
  split_ifs<;>omega
def rCI {n:ℕ} {hn:7<=n} (I:CLI n hn):CLI n hn where
  A:=fun i=>I.A (rIx hn i)
  Se':=fun i=>I.Se' (cNx (by omega) (rIx hn i))
  Sf':=fun i=>I.Sf' (rIx hn i)
  γ1:=I.γ2
  γ2:=I.γ1
  hAC:=fun i=>I.hAC (rIx hn i)
  hA02:=by
    have h0:rIx hn ⟨0,by omega⟩=⟨3,by omega⟩:=Fin.ext (by rw [revIdx_val];simp)
    have h2:rIx hn ⟨2,by omega⟩=⟨1,by omega⟩:=Fin.ext (by rw [revIdx_val];simp)
    rw [h0,h2];exact I.hA13.symm
  hA13:=by
    have h1:rIx hn ⟨1,by omega⟩=⟨2,by omega⟩:=Fin.ext (by rw [revIdx_val];simp)
    have h3:rIx hn ⟨3,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [revIdx_val];simp)
    rw [h1,h3];exact I.hA02.symm
  hSeE:=fun i=>by
    rw [I.hSeE,cycPrev_next (by omega),revIdx_prev hn i,union_comm]
  hSfC:=fun i=>I.hSfC (rIx hn i)
  q0':=fun i=>I.q0' (rIx hn i)
  hg1m:=by
    have h0:rIx hn ⟨0,by omega⟩=⟨3,by omega⟩:=Fin.ext (by rw [revIdx_val];simp)
    have h2:rIx hn ⟨2,by omega⟩=⟨1,by omega⟩:=Fin.ext (by rw [revIdx_val];simp)
    rw [h0,h2,inter_comm];exact I.hg2m
  hg2m:=by
    have h1:rIx hn ⟨1,by omega⟩=⟨2,by omega⟩:=Fin.ext (by rw [revIdx_val];simp)
    have h3:rIx hn ⟨3,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [revIdx_val];simp)
    rw [h1,h3,inter_comm];exact I.hg1m
theorem vR {n:ℕ} {hn:7<=n} (I:CLI n hn)
    {ce_r sp_r:Fin n->Fin 10}
    (h:VCy hn (rCI I).Se' (rCI I).Sf' ce_r sp_r) :
    ∃ ceC spC:Fin n->Fin 10,VCy hn I.Se' I.Sf' ceC spC:=by
  have hn0:0<n:=by omega
  rcases h with ⟨hce_in,hsp_in,hce_ce,hsp_sp,hce_sp⟩;refine ⟨fun i=>ce_r (rIx hn (cPr hn0 i)),fun i=>sp_r (rIx hn i),?_,?_,?_,?_,?_⟩
  . intro i
    have hm:=hce_in (rIx hn (cPr hn0 i));dsimp only [rCI] at hm;rwa [revIdx_invol,cycNext_prev] at hm
  . intro i
    have hm:=hsp_in (rIx hn i);dsimp only [rCI] at hm;rwa [revIdx_invol] at hm
  . intro i j hne hds
    refine hce_ce (rIx hn (cPr hn0 i)) (rIx hn (cPr hn0 j)) ?_ ?_
    . intro heq
      have h1:=congrArg (rIx hn) heq;rw [revIdx_invol,revIdx_invol] at h1;have h2:=congrArg (cNx hn0) h1;rw [cycNext_prev,cycNext_prev] at h2;exact hne h2
    . rw [cycSub_val hn0,cycSub_val hn0] at hds ⊢
      rw [revIdx_val,revIdx_val,cycPrev_val,cycPrev_val];have hi:=i.isLt;have hj:=j.isLt;rcases hds with h1|h1<;>[right;left]<;>split_ifs at h1 ⊢<;>omega
  . intro i j hne hds
    refine hsp_sp (rIx hn i) (rIx hn j) ?_ ?_
    . intro heq;have h1:=congrArg (rIx hn) heq;rw [revIdx_invol,revIdx_invol] at h1;exact hne h1
    . rw [cycSub_val hn0,cycSub_val hn0] at hds ⊢
      rw [revIdx_val,revIdx_val];have hi:=i.isLt;have hj:=j.isLt;rcases hds with h1|h1<;>[right;left]<;>split_ifs at h1 ⊢<;>omega
  . intro i j hds
    refine hce_sp (rIx hn (cPr hn0 i)) (rIx hn j) ?_
    rw [cycSub_val hn0,cycSub_val hn0] at hds ⊢;rw [revIdx_val,revIdx_val,cycPrev_val];have hi:=i.isLt;have hj:=j.isLt;rcases hds with h1|h1<;>split_ifs at h1 ⊢<;>omega
private lemma cEg {α:Type*} [DecidableEq α] (S:Finset α) (x:α) :
    S.card - 1<=(S.erase x).card:=by
  by_cases h:x∈S
  . rw [card_erase_of_mem h]
  . rw [erase_eq_of_notMem h];omega
private lemma cSg {α:Type*} [DecidableEq α] (S T:Finset α) :
    S.card - T.card<=(S \ T).card:=by
  have h1:=card_sdiff_add_card_inter S T;have h2:(S∩T).card<=T.card:=card_le_card inter_subset_right;omega
private lemma exSd {α:Type*} [DecidableEq α] {s t:Finset α} (h:t.card<s.card):∃ x∈s,x∉t:=by have h0:0<(s \ t).card:=(by have:=cSg s t;omega);obtain ⟨x,hx⟩:=card_pos.mp h0;exact ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
private lemma cP2 {α:Type*} [DecidableEq α] (a b:α) :
    ({a,b}:Finset α).card<=2:=by
  have:=card_insert_le a {b};rw [card_singleton] at this;exact this
private lemma cT3 {α:Type*} [DecidableEq α] (a b c:α) :
    ({a,b,c}:Finset α).card<=3:=by
  have h1:=card_insert_le a {b,c};have h2:=cP2 b c;omega
private lemma cQ4 {α:Type*} [DecidableEq α] (a b c d:α) :
    ({a,b,c,d}:Finset α).card<=4:=by
  have h1:=card_insert_le a {b,c,d};have h2:=cT3 b c d;omega
private lemma cF5 {α:Type*} [DecidableEq α] (a b c d e:α) :
    ({a,b,c,d,e}:Finset α).card<=5:=by
  have h1:=card_insert_le a {b,c,d,e};have h2:=cQ4 b c d e;omega
private lemma cS6 {α:Type*} [DecidableEq α] (a b c d e f:α) :
    ({a,b,c,d,e,f}:Finset α).card<=6:=by
  have h1:=card_insert_le a {b,c,d,e,f};have h2:=cF5 b c d e f;omega
private lemma exP2 {α:Type*} [DecidableEq α] {S:Finset α}
    (hS:S.card=2):∃ a b:α,a≠b/\S={a,b}:=card_eq_two.mp hS
private lemma exO2 {α:Type*} [DecidableEq α] {S:Finset α} {a:α}
    (hS:S.card=2) (ha:a∈S):∃ b:α,b≠a/\S={a,b}:=by
  obtain ⟨x,y,hxy,rfl⟩:=card_eq_two.mp hS;rcases mem_insert.mp ha with rfl|hy
  . exact ⟨y,hxy.symm,rfl⟩
  . rw [mem_singleton.mp hy];exact ⟨x,hxy,pair_comm x y⟩
private lemma sdr4 {α:Type*} [DecidableEq α] {R0 R1 R2 R3:Finset α}
    (h0:2<=R0.card) (h1:2<=R1.card) (h2:3<=R2.card) (h3:3<=R3.card)
    (h23:4<=(R2∪R3).card) :
    ∃ x0∈R0,∃ x1∈R1,∃ x2∈R2,∃ x3∈R3,
      x0≠x1/\x0≠x2/\x0≠x3/\x1≠x2/\x1≠x3/\x2≠x3:=by
  obtain ⟨x0,hx0⟩:=card_pos.mp (by omega:0<R0.card)
  obtain ⟨x1,hx1,hx1_ne⟩:=exSd (s:=R1) (t:={x0}) (by simp;omega)
  have hx01:x0≠x1:=fun h=>hx1_ne (by simp [h])
  let B2:=R2 \ {x0,x1};let B3:=R3 \ {x0,x1};have hB2:1<=B2.card:=by dsimp only [B2];have:=cSg R2 {x0,x1};have:=cP2 x0 x1;omega
  have hB3:1<=B3.card:=by dsimp only [B3];have:=cSg R3 {x0,x1};have:=cP2 x0 x1;omega
  have hB23:2<=(B2∪B3).card:=by
    have heq:B2∪B3=(R2∪R3) \ {x0,x1}:=(union_sdiff_distrib R2 R3 {x0,x1}).symm;rw [heq];have:=cSg (R2∪R3) {x0,x1};have:=cP2 x0 x1;omega
  obtain ⟨x2,hx2B,x3,hx3B,hx23⟩:∃ a∈B2,∃ b∈B3,a≠b:=by
    by_cases hgt:2<=B2.card
    . obtain ⟨b,hb⟩:=card_pos.mp (by omega:0<B3.card)
      obtain ⟨a,ha,hab⟩:=exSd (s:=B2) (t:={b}) (by simp;omega)
      exact ⟨a,ha,b,hb,fun h=>hab (by simp [h])⟩
    . have hB2_1:B2.card=1:=by omega
      obtain ⟨a,ha_eq⟩:=card_eq_one.mp hB2_1;have ha:a∈B2:=by rw [ha_eq];exact mem_singleton_self a
      have hB3_sub:¬ B3⊆{a}:=fun hsub=>by
        have hle:(B2∪B3).card<=1:=by
          rw [ha_eq];have:({a}∪B3)⊆{a}:=union_subset (Finset.Subset.refl _) hsub;exact (card_le_card this).trans (by simp)
        omega
      obtain ⟨b,hb,hba⟩:=not_subset.mp hB3_sub;exact ⟨a,ha,b,hb,fun h=>hba (by simp [h])⟩
  rcases mem_sdiff.mp hx2B with ⟨hx2,hx2_n⟩;rcases mem_sdiff.mp hx3B with ⟨hx3,hx3_n⟩;simp only [mem_insert,mem_singleton,not_or] at hx2_n hx3_n;exact ⟨x0,hx0,x1,hx1,x2,hx2,x3,hx3,hx01,Ne.symm hx2_n.1,Ne.symm hx3_n.1,Ne.symm hx2_n.2,Ne.symm hx3_n.2,hx23⟩
private def cSh {n:ℕ} (hn:0<n) (s k:ℕ):Fin n :=
  ⟨(s+k) % n,Nat.mod_lt _ hn⟩
private def cOf {n:ℕ} (s:ℕ) (i:Fin n):ℕ:=(i.val+n - s) % n
private lemma cSo {n:ℕ} (hn:0<n) {s:ℕ} (hs:s<n) (i:Fin n) :
    cSh hn s (cOf s i)=i:=by
  apply Fin.ext;dsimp [cSh,cOf];have hi:=i.isLt
  by_cases h:s<=i.val
  . have h1:(i.val+n - s) % n=i.val - s:=by
      have:i.val+n - s=(i.val - s)+n:=by omega
      rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [h1];have:s+(i.val - s)=i.val:=by omega
    rw [this,Nat.mod_eq_of_lt hi]
  . rw [Nat.mod_eq_of_lt (by omega:i.val+n - s<n)]
    have:s+(i.val+n - s)=i.val+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
private lemma cycOff_shift {n:ℕ} (hn:0<n) {s k:ℕ} (hs:s<n) (hk:k<n) :
    cOf s (cSh hn s k)=k:=by
  dsimp [cOf,cSh];by_cases h:s+k<n
  . rw [Nat.mod_eq_of_lt h]
    have:s+k+n - s=k+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt hk]
  . have h1:(s+k) % n=s+k - n:=by
      calc (s+k) % n=(s+k - n+n) % n:=by congr 1;omega
        _=(s+k - n) % n:=Nat.add_mod_right _ _
        _=s+k - n:=Nat.mod_eq_of_lt (by omega)
    rw [h1];have:s+k - n+n - s=k:=by omega
    rw [this,Nat.mod_eq_of_lt hk]
private lemma cycOff_diff_le2 {n:ℕ} (hn:7<=n) {s m:ℕ} (hs:s<n) (hm:m<=n - 2)
    (i j:Fin n) (hi:cOf s i < m) (hj:cOf s j < m)
    (hdiff:(i.val+n - j.val) % n<=2) :
    cOf s j<=cOf s i/\cOf s i<=cOf s j+2:=by
  have hn0:0<n:=by omega
  have hi_eq:=congrArg Fin.val (cSo hn0 hs i);have hj_eq:=congrArg Fin.val (cSo hn0 hs j);dsimp [cSh] at hi_eq hj_eq;rw [cycSub_val hn0 i j] at hdiff;set a:=cOf s i;set b:=cOf s j;have hmod_a:i.val=if s+a<n then s+a else s+a - n:=by
    rw [←hi_eq];split_ifs with h
    . exact Nat.mod_eq_of_lt h
    . calc (s+a) % n=(s+a - n+n) % n:=by congr 1;omega
        _=(s+a - n) % n:=Nat.add_mod_right _ _
        _=s+a - n:=Nat.mod_eq_of_lt (by omega)
  have hmod_b:j.val=if s+b<n then s+b else s+b - n:=by
    rw [←hj_eq];split_ifs with h
    . exact Nat.mod_eq_of_lt h
    . calc (s+b) % n=(s+b - n+n) % n:=by congr 1;omega
        _=(s+b - n) % n:=Nat.add_mod_right _ _
        _=s+b - n:=Nat.mod_eq_of_lt (by omega)
  rw [hmod_a,hmod_b] at hdiff;split_ifs at hdiff<;>omega
private lemma cycOff_diff_le1 {n:ℕ} (hn:7<=n) {s m:ℕ} (hs:s<n) (hm:m<=n - 2)
    (i j:Fin n) (hi:cOf s i < m) (hj:cOf s j < m)
    (hdiff:(i.val+n - j.val) % n<=1) :
    cOf s j<=cOf s i/\cOf s i<=cOf s j+1:=by
  have hn0:0<n:=by omega
  have hi_eq:=congrArg Fin.val (cSo hn0 hs i);have hj_eq:=congrArg Fin.val (cSo hn0 hs j);dsimp [cSh] at hi_eq hj_eq;rw [cycSub_val hn0 i j] at hdiff;set a:=cOf s i;set b:=cOf s j;have hmod_a:i.val=if s+a<n then s+a else s+a - n:=by
    rw [←hi_eq];split_ifs with h
    . exact Nat.mod_eq_of_lt h
    . calc (s+a) % n=(s+a - n+n) % n:=by congr 1;omega
        _=(s+a - n) % n:=Nat.add_mod_right _ _
        _=s+a - n:=Nat.mod_eq_of_lt (by omega)
  have hmod_b:j.val=if s+b<n then s+b else s+b - n:=by
    rw [←hj_eq];split_ifs with h
    . exact Nat.mod_eq_of_lt h
    . calc (s+b) % n=(s+b - n+n) % n:=by congr 1;omega
        _=(s+b - n) % n:=Nat.add_mod_right _ _
        _=s+b - n:=Nat.mod_eq_of_lt (by omega)
  rw [hmod_a,hmod_b] at hdiff;split_ifs at hdiff<;>omega
private lemma s3l {n a:ℕ} (ha:a<n) (h0:a≠0) (h1:a≠1) (h2:a≠2):a - 3<n - 3:=by omega
private lemma g3n {a:ℕ} (h0:a≠0) (h1:a≠1) (h2:a≠2):3<=a:=by omega
private lemma lt_four_n {n:ℕ} (hn:7<=n):4<n:=by omega
private lemma lt_three_n {n:ℕ} (hn:7<=n):3<n:=by omega
private lemma s35 {n a:ℕ} (h:a=n - 2):a - 3=(n - 3) - 2:=by omega
private lemma s34 {n a:ℕ} (h:a=n - 1):a - 3=(n - 3) - 1:=by omega
private lemma s30 {a:ℕ} (h:a=3):a - 3=0:=by omega
private lemma s31 {a:ℕ} (h:a=4):a - 3=1:=by omega
private lemma s3i {a b:ℕ} (ha:3<=a) (hb:3<=b) (h:a - 3=b - 3):a=b:=by omega
private lemma hoff4_lt_top {n:ℕ} (hn:7<=n) (i:Fin n) (h1:i.val≠1) (h2:i.val≠2) (h3:i.val≠3) :
    cOf 4 i<n - 3:=by
  dsimp [cOf];have hi:=i.isLt;by_cases h0:i.val=0
  . rw [h0];simp [Nat.mod_eq_of_lt (by omega:n - 4<n)];omega
  . have:i.val+n - 4=(i.val - 4)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega
private lemma hoff4_0_top {n:ℕ} (hn:7<=n):cOf 4 (⟨0,by omega⟩:Fin n)=(n - 3) - 1:=by
  dsimp [cOf];simp [Nat.mod_eq_of_lt (by omega:n - 4<n)];omega
private lemma hoff4_last_top {n:ℕ} (hn:7<=n):cOf 4 (⟨n - 1,by omega⟩:Fin n)=(n - 3) - 2:=by
  dsimp [cOf];have:n - 1+n - 4=(n - 5)+n:=by omega
  rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega
private lemma hoff4_4_top {n:ℕ} (hn:7<=n):cOf 4 (⟨4,by omega⟩:Fin n)=0:=by
  dsimp [cOf];have:4+n - 4=n:=(by omega);rw [this,Nat.mod_self]
private lemma hoff4_5_top {n:ℕ} (hn:7<=n):cOf 4 (⟨5,by omega⟩:Fin n)=1:=by
  dsimp [cOf];have:5+n - 4=1+n:=by omega
  rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
private lemma f30 {n a b:ℕ} (hn:7<=n) (ha:a=0) (hb:b<n)
    (h0:b≠0) (h1:b≠1) (h2:b≠2) (h3:b≠n - 2) (h4:b≠n - 1) :
    (a+3<=b/\b+3<=a+n)\/(b+3<=a/\a+3<=b+n):=by omega
private lemma f31 {n a b:ℕ} (hn:7<=n) (ha:a=1) (hb:b<n)
    (h0:b≠0) (h1:b≠1) (h2:b≠2) (h3:b≠3) (h4:b≠n - 1) :
    (a+3<=b/\b+3<=a+n)\/(b+3<=a/\a+3<=b+n):=by omega
private lemma f32 {n a b:ℕ} (hn:7<=n) (ha:a=2) (hb:b<n)
    (h0:b≠0) (h1:b≠1) (h2:b≠2) (h3:b≠3) (h4:b≠4) :
    (a+3<=b/\b+3<=a+n)\/(b+3<=a/\a+3<=b+n):=by omega
private lemma f3s {n a b:ℕ}
    (h:(b+3<=a/\a+3<=b+n)\/(a+3<=b/\b+3<=a+n)) :
    (a+3<=b/\b+3<=a+n)\/(b+3<=a/\a+3<=b+n):=h.symm
private lemma f3c {n a b:ℕ} (hn:7<=n) (ha:a<n) (hb:b<n)
    (ha0:a≠0) (ha1:a≠1) (ha2:a≠2) (hb0:b≠0) (hb1:b≠1) (hb2:b≠2)
    (hnt:¬ (a - 3<=b - 3+2/\b - 3<=a - 3+2)) :
    (a+3<=b/\b+3<=a+n)\/(b+3<=a/\a+3<=b+n):=by omega
private lemma f20 {n a b:ℕ} (hn:7<=n) (ha:a=0) (hb:b<n)
    (h0:b≠0) (h1:b≠1) (hL:b≠n - 1) :
    (a+2<=b/\b+2<=a+n)\/(b+2<=a/\a+2<=b+n):=by omega
private lemma f21 {n a b:ℕ} (hn:7<=n) (ha:a=1) (hb:b<n)
    (h0:b≠0) (h1:b≠1) (h2:b≠2) :
    (a+2<=b/\b+2<=a+n)\/(b+2<=a/\a+2<=b+n):=by omega
private lemma f22 {n a b:ℕ} (hn:7<=n) (ha:a=2) (hb:b<n)
    (h1:b≠1) (h2:b≠2) (h3:b≠3) :
    (a+2<=b/\b+2<=a+n)\/(b+2<=a/\a+2<=b+n):=by omega
private lemma f2s {n a b:ℕ}
    (h:(b+2<=a/\a+2<=b+n)\/(a+2<=b/\b+2<=a+n)) :
    (a+2<=b/\b+2<=a+n)\/(b+2<=a/\a+2<=b+n):=h.symm
private lemma f2c {n a b:ℕ} (hn:7<=n) (ha:a<n) (hb:b<n)
    (ha0:a≠0) (ha1:a≠1) (ha2:a≠2) (hb0:b≠0) (hb1:b≠1) (hb2:b≠2)
    (hne:a≠b) (hnt:¬ (a - 3+1=b - 3\/b - 3+1=a - 3)) :
    (a+2<=b/\b+2<=a+n)\/(b+2<=a/\a+2<=b+n):=by omega
private lemma fcj0 {n a b:ℕ} (hn:7<=n) (ha:a<n) (hb:b=0)
    (h0:a≠0) (h1:a≠1) (h2:a≠2) (hL:a≠n - 1) :
    (a+2<=b/\b+3<=a+n)\/(b+3<=a/\a+2<=b+n):=by omega
private lemma fcj1 {n a b:ℕ} (hn:7<=n) (ha:a<n) (hb:b=1)
    (h0:a≠0) (h1:a≠1) (h2:a≠2) (h3:a≠3) :
    (a+2<=b/\b+3<=a+n)\/(b+3<=a/\a+2<=b+n):=by omega
private lemma fcj2 {n a b:ℕ} (hn:7<=n) (ha:a<n) (hb:b=2)
    (h1:a≠1) (h2:a≠2) (h3:a≠3) (h4:a≠4) :
    (a+2<=b/\b+3<=a+n)\/(b+3<=a/\a+2<=b+n):=by omega
private lemma fci0 {n a b:ℕ} (hn:7<=n) (ha:a=0) (hb:b<n)
    (h0:b≠0) (h1:b≠1) (h2:b≠2) (h3:b≠n - 2) (h4:b≠n - 1) :
    (a+2<=b/\b+3<=a+n)\/(b+3<=a/\a+2<=b+n):=by omega
private lemma fci1 {n a b:ℕ} (hn:7<=n) (ha:a=1) (hb:b<n)
    (h0:b≠0) (h1:b≠1) (h2:b≠2) (h4:b≠n - 1) :
    (a+2<=b/\b+3<=a+n)\/(b+3<=a/\a+2<=b+n):=by omega
private lemma fci2 {n a b:ℕ} (hn:7<=n) (ha:a=2) (hb:b<n)
    (h0:b≠0) (h1:b≠1) (h2:b≠2) (h3:b≠3) :
    (a+2<=b/\b+3<=a+n)\/(b+3<=a/\a+2<=b+n):=by omega
private lemma fcc {n a b:ℕ} (hn:7<=n) (ha:a<n) (hb:b<n)
    (ha0:a≠0) (ha1:a≠1) (ha2:a≠2) (hb0:b≠0) (hb1:b≠1) (hb2:b≠2)
    (hnt:¬ (a - 3<=b - 3+2/\b - 3<=a - 3+1)) :
    (a+2<=b/\b+3<=a+n)\/(b+3<=a/\a+2<=b+n):=by omega
private lemma nc3 {n a b:ℕ} (ha:a<n) (hb:b<n)
    (hds:(if b<=a then a - b else a+n - b)<=2\/(if a<=b then b - a else b+n - a)<=2)
    (hfr:(a+3<=b/\b+3<=a+n)\/(b+3<=a/\a+3<=b+n)):False:=by
  rcases hds with h|h<;>split_ifs at h<;>omega
private lemma nc2 {n a b:ℕ} (ha:a<n) (hb:b<n)
    (hds:(if b<=a then a - b else a+n - b)<=1\/(if a<=b then b - a else b+n - a)<=1)
    (hfr:(a+2<=b/\b+2<=a+n)\/(b+2<=a/\a+2<=b+n)):False:=by
  rcases hds with h|h<;>split_ifs at h<;>omega
private lemma ncc {n a b:ℕ} (ha:a<n) (hb:b<n)
    (hds:(if b<=a then a - b else a+n - b)<=2\/(if a<=b then b - a else b+n - a)<=1)
    (hfr:(a+2<=b/\b+3<=a+n)\/(b+3<=a/\a+2<=b+n)):False:=by
  rcases hds with h|h<;>split_ifs at h<;>omega
theorem c4a {n:ℕ} {hn:7<=n} (I:CLI n hn)
    (ht2:(I.A ⟨0,by omega⟩∩I.A ⟨1,by omega⟩).card=2) :
    ∃ ceC spC:Fin n->Fin 10,VCy hn I.Se' I.Sf' ceC spC:=by
  have hn0:0<n:=by omega
  have hA01:I.A ⟨0,by omega⟩=I.A ⟨1,by omega⟩:=by
    have h0:=eq_of_subset_of_card_le inter_subset_left (by rw [I.hAC,ht2])
    have h1:=eq_of_subset_of_card_le inter_subset_right (by rw [I.hAC,ht2])
    exact h0.symm.trans h1
  have hSe1_8:(I.Se' ⟨1,by omega⟩).card=8:=by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp,hA01,union_idempotent,
        card_sdiff,inter_univ,card_univ,Fintype.card_fin,I.hAC]
  let α:=I.γ1;have hα_f0:α∈I.Sf' ⟨0,by omega⟩:=(mem_inter.mp I.hg1m).1
  have hα_f2:α∈I.Sf' ⟨2,by omega⟩:=(mem_inter.mp I.hg1m).2
  let Se'':Fin n->Finset (Fin 10):=fun i =>
    if i.val<=4\/i.val=n - 1 then (I.Se' i).erase α else I.Se' i
  let Sf'':Fin n->Finset (Fin 10):=fun i =>
    if i.val=1\/i.val=3\/i.val=n - 1 then (I.Sf' i).erase α else I.Sf' i
  have hSf''1:3<=(Sf'' ⟨1,by omega⟩).card:=by
    dsimp only [Sf''];rw [if_pos (Or.inl rfl)];have:=I.hSfC ⟨1,by omega⟩;have:=cEg (I.Sf' ⟨1,by omega⟩) α;omega
  obtain ⟨P2,hP2_sub,q79⟩:=exists_subset_card_eq hSf''1;let m:=n - 3;have hm:3<=m:=by omega
  let SeT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then Se'' (cSh hn0 3 0) \ P2 else Se'' (cSh hn0 3 k)
  let SfT:ℕ->Finset (Fin 10):=fun k=>Sf'' (cSh hn0 3 k)
  have hshift3:∀ k,k < m->(cSh hn0 3 k).val=k+3:=fun k hk=>by
    dsimp [cSh];rw [Nat.add_comm];exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨ceT,cfT,hcat,hce_m,hcf_m⟩:=c5b hm SeT SfT
    (by dsimp only [SeT];rw [if_pos rfl]
        have h3:(cSh hn0 3 0).val=3:=hshift3 0 (by omega)
        have:5<=(Se'' (cSh hn0 3 0)).card:=by
          dsimp only [Se''];rw [if_pos (Or.inl (by omega))]
          have:=I.hSeC (cSh hn0 3 0);have:=cEg (I.Se' (cSh hn0 3 0)) α;omega
        have:=cSg (Se'' (cSh hn0 3 0)) P2;omega)
    (by dsimp only [SeT];rw [if_neg (by omega)]
        have h4:(cSh hn0 3 1).val=4:=hshift3 1 (by omega)
        dsimp only [Se''];rw [if_pos (Or.inl (by omega))]
        have:=I.hSeC (cSh hn0 3 1);have:=cEg (I.Se' (cSh hn0 3 1)) α;omega)
    (by intro k hk2 hkm;dsimp only [SeT];rw [if_neg (by omega)];dsimp only [Se''];split_ifs
        . have:=I.hSeC (cSh hn0 3 k);have:=cEg (I.Se' (cSh hn0 3 k)) α;omega
        . exact (I.hSeC (cSh hn0 3 k)).trans' (by omega))
    (by dsimp only [SfT,Sf''];have h3:(cSh hn0 3 0).val=3:=hshift3 0 (by omega)
        rw [if_pos (Or.inr (Or.inl h3))];have:=I.hSfC (cSh hn0 3 0);have:=cEg (I.Sf' (cSh hn0 3 0)) α;omega)
    (by intro k hk1 hkm;dsimp only [SfT,Sf''];have hk:(cSh hn0 3 k).val=k+3:=hshift3 k (by omega)
        rw [if_neg (by omega)];exact I.hSfC _)
    (by dsimp only [SfT,Sf''];split_ifs
        . have:=I.hSfC (cSh hn0 3 (m - 1));have:=cEg (I.Sf' (cSh hn0 3 (m - 1))) α;omega
        . have:=I.hSfC (cSh hn0 3 (m - 1));omega)
    (by have hsf0:3<=(SfT 0).card:=by
          dsimp only [SfT,Sf''];have h3:(cSh hn0 3 0).val=3:=hshift3 0 (by omega)
          rw [if_pos (Or.inr (Or.inl h3))];have:=I.hSfC (cSh hn0 3 0);have:=cEg (I.Sf' (cSh hn0 3 0)) α;omega
        exact hsf0.trans (card_le_card subset_union_right))
  have hSe''0:5<=(Se'' ⟨0,by omega⟩).card:=by
    dsimp only [Se''];rw [if_pos (Or.inl (by decide))]
    have:=I.hSeC ⟨0,by omega⟩;have:=cEg (I.Se' ⟨0,by omega⟩) α;omega
  obtain ⟨c_e0,hc_e0_m,hc_e0_f⟩:=exSd (s:=Se'' ⟨0,by omega⟩)
    (t:={ceT (m - 2),ceT (m - 1),cfT (m - 2),cfT (m - 1)})
    (by have:=cQ4 (ceT (m - 2)) (ceT (m - 1)) (cfT (m - 2)) (cfT (m - 1));omega)
  have hSe''2:5<=(Se'' ⟨2,by omega⟩).card:=by
    dsimp only [Se''];rw [if_pos (Or.inl (by decide))]
    have:=I.hSeC ⟨2,by omega⟩;have:=cEg (I.Se' ⟨2,by omega⟩) α;omega
  obtain ⟨c_e2,hc_e2_m,hc_e2_f⟩:=exSd (s:=Se'' ⟨2,by omega⟩)
    (t:={ceT 0,ceT 1,cfT 0,c_e0})
    (by have:=cQ4 (ceT 0) (ceT 1) (cfT 0) c_e0;omega)
  obtain ⟨c_f1,q48,hc_f1_f⟩:=exSd (s:=P2) (t:={c_e0,c_e2})
    (by have:=cP2 c_e0 c_e2;omega)
  have hc_f1_m:c_f1∈Sf'' ⟨1,by omega⟩:=hP2_sub q48
  have hf1c0:c_f1≠ceT 0:=fun h=>by
    have hm0:=hce_m 0 (by omega);dsimp only [SeT] at hm0;rw [if_pos rfl] at hm0
    exact (mem_sdiff.mp hm0).2 (h▸q48)
  have hSe''1:7<=(Se'' ⟨1,by omega⟩).card:=by
    dsimp only [Se''];rw [if_pos (Or.inl (by decide))]
    have:=cEg (I.Se' ⟨1,by omega⟩) α;omega
  obtain ⟨c_e1,hc_e1_m,hc_e1_f⟩:=exSd (s:=Se'' ⟨1,by omega⟩)
    (t:={ceT 0,ceT (m - 1),cfT (m - 1),c_e0,c_e2,c_f1})
    (by have:=cS6 (ceT 0) (ceT (m - 1)) (cfT (m - 1)) c_e0 c_e2 c_f1;omega)
  let ceC:Fin n->Fin 10:=fun i =>
    if i.val=0 then c_e0 else if i.val=1 then c_e1 else if i.val=2 then c_e2
    else ceT (cOf 3 i)
  let spC:Fin n->Fin 10:=fun i =>
    if i.val=0 then α else if i.val=1 then c_f1 else if i.val=2 then α
    else cfT (cOf 3 i)
  have hoff3:∀ i:Fin n,3<=i.val->cOf 3 i=i.val - 3:=fun i hi=>by
    dsimp [cOf];have hlt:=i.isLt;have:i.val+n - 3=(i.val - 3)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have q14'':∀ i:Fin n,ceC i∈Se'' i:=by
    intro i;have hlt:=i.isLt;dsimp only [ceC];by_cases h0:i.val=0
    . rw [if_pos h0];exact (Fin.ext h0:i=⟨0,by omega⟩)▸hc_e0_m
    . rw [if_neg h0]
      by_cases h1:i.val=1
      . rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸hc_e1_m
      . rw [if_neg h1]
        by_cases h2:i.val=2
        . rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸hc_e2_m
        . rw [if_neg h2]
          have ho:cOf 3 i=i.val - 3:=hoff3 i (g3n h0 h1 h2);have hm_mem:=hce_m (cOf 3 i) (by omega)
          dsimp only [SeT] at hm_mem;split_ifs at hm_mem with hk0
          . rw [(congrArg (cSh hn0 3) hk0.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm_mem;exact (mem_sdiff.mp hm_mem).1
          . rwa [cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i] at hm_mem
  have q49'':∀ i:Fin n,i.val≠0->i.val≠2->spC i∈Sf'' i:=by
    intro i h0 h2;have hlt:=i.isLt;dsimp only [spC];rw [if_neg h0];by_cases h1:i.val=1
    . rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸hc_f1_m
    . rw [if_neg h1,if_neg h2]
      have ho:cOf 3 i=i.val - 3:=hoff3 i (g3n h0 h1 h2);have hm_mem:=hcf_m (cOf 3 i) (by omega)
      dsimp only [SfT] at hm_mem;rwa [cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i] at hm_mem
  have heNa:∀ i:Fin n,i.val<=4\/i.val=n - 1->ceC i≠α:=fun i hi=>by
    have hm:=q14'' i;dsimp only [Se''] at hm;rw [if_pos hi] at hm;exact (mem_erase.mp hm).1
  have hsNa:∀ i:Fin n,i.val=1\/i.val=3\/i.val=n - 1->spC i≠α:=fun i hi=>by
    have hm:=q49'' i (by omega) (by omega);dsimp only [Sf''] at hm;rw [if_pos hi] at hm
    exact (mem_erase.mp hm).1
  refine ⟨ceC,spC,?_,?_,?_,?_,?_⟩
  . intro i;have hm:=q14'' i;dsimp only [Se''] at hm;split_ifs at hm
    . exact erase_subset _ _ hm
    . exact hm
  . intro i
    by_cases h0:i.val=0
    . dsimp [spC];rw [if_pos h0];exact (Fin.ext h0:i=⟨0,by omega⟩)▸hα_f0
    . by_cases h2:i.val=2
      . dsimp [spC];rw [if_neg h0,if_neg (by omega),if_pos h2]
        exact (Fin.ext h2:i=⟨2,by omega⟩)▸hα_f2
      . have hm:=q49'' i h0 h2;dsimp only [Sf''] at hm;split_ifs at hm
        . exact erase_subset _ _ hm
        . exact hm
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+3<=j.val/\j.val+3<=i.val+n)\/(j.val+3<=i.val/\i.val+3<=j.val+n):=by
      dsimp only [ceC] at hcq;by_cases hi0:i.val=0
      . rw [if_pos hi0] at hcq
        by_cases hj0:j.val=0;. omega
        rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd (by simp [hcq]) hc_e1_f
        rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact absurd (by simp [hcq]) hc_e2_f
        rw [if_neg hj2,hoff3 j (by omega)] at hcq
        have h1:j.val≠n - 2:=fun h=>hc_e0_f (by have:j.val - 3=m - 2:=s35 h;rw [this] at hcq;simp [hcq])
        have h2:j.val≠n - 1:=fun h=>hc_e0_f (by have:j.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
        omega
      . rw [if_neg hi0] at hcq
        by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          by_cases hj0:j.val=0;. rw [if_pos hj0] at hcq;exact absurd (by simp [hcq]) hc_e1_f
          rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. omega
          rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact absurd (by simp [hcq]) hc_e1_f
          rw [if_neg hj2,hoff3 j (by omega)] at hcq
          have h1:j.val≠3:=fun h=>hc_e1_f (by have:j.val - 3=0:=s30 h;rw [this] at hcq;simp [hcq])
          have h2:j.val≠n - 1:=fun h=>hc_e1_f (by have:j.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
          omega
        . rw [if_neg hi1] at hcq
          by_cases hi2:i.val=2
          . rw [if_pos hi2] at hcq
            by_cases hj0:j.val=0;. rw [if_pos hj0] at hcq;exact absurd (by simp [hcq]) hc_e2_f
            rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd (by simp [hcq]) hc_e1_f
            rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. omega
            rw [if_neg hj2,hoff3 j (by omega)] at hcq
            have h1:j.val≠3:=fun h=>hc_e2_f (by have:j.val - 3=0:=s30 h;rw [this] at hcq;simp [hcq])
            have h2:j.val≠4:=fun h=>hc_e2_f (by have:j.val - 3=1:=s31 h;rw [this] at hcq;simp [hcq])
            omega
          . rw [if_neg hi2,hoff3 i (g3n hi0 hi1 hi2)] at hcq
            by_cases hj0:j.val=0
            . rw [if_pos hj0] at hcq
              have h1:i.val≠n - 2:=fun h=>hc_e0_f (by have:i.val - 3=m - 2:=s35 h;rw [this] at hcq;simp [hcq])
              have h2:i.val≠n - 1:=fun h=>hc_e0_f (by have:i.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
              omega
            . rw [if_neg hj0] at hcq
              by_cases hj1:j.val=1
              . rw [if_pos hj1] at hcq
                have h1:i.val≠3:=fun h=>hc_e1_f (by have:i.val - 3=0:=s30 h;rw [this] at hcq;simp [hcq])
                have h2:i.val≠n - 1:=fun h=>hc_e1_f (by have:i.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
                omega
              . rw [if_neg hj1] at hcq
                by_cases hj2:j.val=2
                . rw [if_pos hj2] at hcq
                  have h1:i.val≠3:=fun h=>hc_e2_f (by have:i.val - 3=0:=s30 h;rw [this] at hcq;simp [hcq])
                  have h2:i.val≠4:=fun h=>hc_e2_f (by have:i.val - 3=1:=s31 h;rw [this] at hcq;simp [hcq])
                  omega
                . rw [if_neg hj2,hoff3 j (by omega)] at hcq
                  have hnt:¬ (i.val - 3<=j.val - 3+2/\j.val - 3<=i.val - 3+2):=fun hd =>
                    hcat.1 (i.val - 3) (j.val - 3) (by omega) (by omega) (by omega) hd.1 hd.2 hcq
                  omega
    rcases hds with h1|h1<;>split_ifs at h1<;>omega
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+2<=j.val/\j.val+2<=i.val+n)\/(j.val+2<=i.val/\i.val+2<=j.val+n):=by
      by_cases hi0:i.val=0
      . have hci:spC i=α:=by dsimp [spC];rw [if_pos hi0]
        rw [hci] at hcq;have h1:j.val≠1:=fun h=>hsNa j (Or.inl h) hcq.symm
        have h2:j.val≠n - 1:=fun h=>hsNa j (Or.inr (Or.inr h)) hcq.symm
        omega
      . by_cases hi2:i.val=2
        . have hci:spC i=α:=by dsimp [spC];rw [if_neg hi0,if_neg (by omega),if_pos hi2]
          rw [hci] at hcq;have h1:j.val≠1:=fun h=>hsNa j (Or.inl h) hcq.symm
          have h2:j.val≠3:=fun h=>hsNa j (Or.inr (Or.inl h)) hcq.symm
          omega
        . by_cases hj0:j.val=0
          . have hcj:spC j=α:=by dsimp [spC];rw [if_pos hj0]
            rw [hcj] at hcq;have h1:i.val≠1:=fun h=>hsNa i (Or.inl h) hcq
            have h2:i.val≠n - 1:=fun h=>hsNa i (Or.inr (Or.inr h)) hcq
            omega
          . by_cases hj2:j.val=2
            . have hcj:spC j=α:=by dsimp [spC];rw [if_neg hj0,if_neg (by omega),if_pos hj2]
              rw [hcj] at hcq;have h1:i.val≠1:=fun h=>hsNa i (Or.inl h) hcq
              have h2:i.val≠3:=fun h=>hsNa i (Or.inr (Or.inl h)) hcq
              omega
            . by_cases hi1:i.val=1;. omega
              by_cases hj1:j.val=1;. omega
              dsimp only [spC] at hcq;rw [if_neg hi0,if_neg hi1,if_neg hi2,if_neg hj0,if_neg hj1,if_neg hj2,
                  hoff3 i (g3n hi0 hi1 hi2),hoff3 j (g3n hj0 hj1 hj2)] at hcq
              have hnt:¬ (i.val - 3+1=j.val - 3\/j.val - 3+1=i.val - 3):=fun hd =>
                hcat.2.1 (i.val - 3) (j.val - 3) (by omega) (by omega) hd hcq
              omega
    rcases hds with h1|h1<;>split_ifs at h1<;>omega
  ·
    intro i j hds hcq;have hi:=i.isLt;have hj:=j.isLt;rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+2<=j.val/\j.val+3<=i.val+n)\/(j.val+3<=i.val/\i.val+2<=j.val+n):=by
      by_cases hj0:j.val=0
      . have hcj:spC j=α:=by dsimp [spC];rw [if_pos hj0]
        rw [hcj] at hcq;have:¬ (i.val<=4\/i.val=n - 1):=fun h=>heNa i h hcq;omega
      . by_cases hj2:j.val=2
        . have hcj:spC j=α:=by dsimp [spC];rw [if_neg hj0,if_neg (by omega),if_pos hj2]
          rw [hcj] at hcq;have:¬ (i.val<=4\/i.val=n - 1):=fun h=>heNa i h hcq;omega
        . by_cases hj1:j.val=1
          . have hcj:spC j=c_f1:=by dsimp [spC];rw [if_neg hj0,if_pos hj1]
            rw [hcj] at hcq;dsimp only [ceC] at hcq;by_cases hi0:i.val=0;. rw [if_pos hi0] at hcq;exact absurd (by simp [hcq]) hc_f1_f
            rw [if_neg hi0] at hcq;by_cases hi1:i.val=1;. rw [if_pos hi1] at hcq;exact absurd (by simp [hcq]) hc_e1_f
            rw [if_neg hi1] at hcq;by_cases hi2:i.val=2;. rw [if_pos hi2] at hcq;exact absurd (by simp [hcq]) hc_f1_f
            rw [if_neg hi2,hoff3 i (g3n hi0 hi1 hi2)] at hcq;have h3:i.val≠3:=fun h=>hf1c0 (by have:i.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
            omega
          . have hcj:spC j=cfT (j.val - 3):=by
              dsimp [spC];rw [if_neg hj0,if_neg hj1,if_neg hj2,hoff3 j (by omega)]
            rw [hcj] at hcq;dsimp only [ceC] at hcq;by_cases hi0:i.val=0
            . rw [if_pos hi0] at hcq
              have h1:j.val≠n - 2:=fun h=>hc_e0_f (by have:j.val - 3=m - 2:=s35 h;rw [this] at hcq;simp [hcq])
              have h2:j.val≠n - 1:=fun h=>hc_e0_f (by have:j.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
              omega
            . rw [if_neg hi0] at hcq
              by_cases hi1:i.val=1
              . rw [if_pos hi1] at hcq
                have h1:j.val≠n - 1:=fun h=>hc_e1_f (by have:j.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
                omega
              . rw [if_neg hi1] at hcq
                by_cases hi2:i.val=2
                . rw [if_pos hi2] at hcq
                  have h1:j.val≠3:=fun h=>hc_e2_f (by have:j.val - 3=0:=s30 h;rw [this] at hcq;simp [hcq])
                  omega
                . rw [if_neg hi2,hoff3 i (g3n hi0 hi1 hi2)] at hcq
                  have hnt:¬ (i.val - 3<=j.val - 3+2/\j.val - 3<=i.val - 3+1):=fun hd =>
                    hcat.2.2 (i.val - 3) (j.val - 3) (by omega) (by omega) hd.1 hd.2 hcq
                  omega
    rcases hds with h1|h1<;>split_ifs at h1<;>omega
theorem c4b {n:ℕ} {hn:7<=n} (I:CLI n hn)
    (ht1:(I.A ⟨0,by omega⟩∩I.A ⟨1,by omega⟩).card=1) :
    ∃ ceC spC:Fin n->Fin 10,VCy hn I.Se' I.Sf' ceC spC:=by
  have hn0:0<n:=by omega
  obtain ⟨c_sh,q43⟩:=card_eq_one.mp ht1;have q44:c_sh∈I.A ⟨0,by omega⟩∩I.A ⟨1,by omega⟩:=by
    rw [q43];exact mem_singleton_self c_sh
  have q22:c_sh∈I.A ⟨0,by omega⟩:=(mem_inter.mp q44).1
  have q27:c_sh∈I.A ⟨1,by omega⟩:=(mem_inter.mp q44).2
  obtain ⟨β1,hβ1_ne,hA0_eq⟩:=exO2 (I.hAC ⟨0,by omega⟩) q22
  obtain ⟨β2,hβ2_ne,hA1_eq⟩:=exO2 (I.hAC ⟨1,by omega⟩) q27
  have hβ1_A0:β1∈I.A ⟨0,by omega⟩:=by rw [hA0_eq];simp
  have hβ1_notA1:β1∉I.A ⟨1,by omega⟩:=fun h=>by
    have hm:β1∈I.A ⟨0,by omega⟩∩I.A ⟨1,by omega⟩:=mem_inter.mpr ⟨hβ1_A0,h⟩
    rw [q43] at hm;exact hβ1_ne (mem_singleton.mp hm)
  have hβ1_notA2:β1∉I.A ⟨2,by omega⟩:=disjoint_left.mp I.hA02 hβ1_A0
  have q80:c_sh∉I.A ⟨2,by omega⟩:=disjoint_left.mp I.hA02 q22
  have q81:c_sh∉I.A ⟨3,by omega⟩:=disjoint_left.mp I.hA13 q27
  have q82:c_sh∈I.Se' ⟨3,by omega⟩:=by
    rw [I.hSeE];have hp:cPr hn0 ⟨3,by omega⟩=⟨2,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [hp];exact mem_sdiff.mpr ⟨mem_univ _,by simp [q80,q81]⟩
  let γ2:=I.γ2;have hγ2_f1:γ2∈I.Sf' ⟨1,by omega⟩:=(mem_inter.mp I.hg2m).1
  have hγ2_f3:γ2∈I.Sf' ⟨3,by omega⟩:=(mem_inter.mp I.hg2m).2
  have hγ2_ne_sh:γ2≠c_sh:=fun h=>disjoint_left.mp (I.q0' ⟨1,by omega⟩) q27 (h▸hγ2_f1)
  have q164:(I.Se' ⟨1,by omega⟩).card=7:=by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp,card_sdiff,inter_univ,card_univ,Fintype.card_fin];have hu:=card_union_add_card_inter (I.A ⟨0,by omega⟩) (I.A ⟨1,by omega⟩)
    rw [I.hAC,I.hAC,ht1] at hu;omega
  have q83:c_sh∉I.Se' ⟨1,by omega⟩:=by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];simp [q22]
  have hβ1_notSe1:β1∉I.Se' ⟨1,by omega⟩:=by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];simp [hβ1_A0]
  have q84:c_sh∉I.Se' ⟨2,by omega⟩:=by
    have hp:cPr hn0 ⟨2,by omega⟩=⟨1,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];simp [q27]
  have hβ1_inSe2:β1∈I.Se' ⟨2,by omega⟩:=by
    have hp:cPr hn0 ⟨2,by omega⟩=⟨1,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];exact mem_sdiff.mpr ⟨mem_univ _,by simp [hβ1_notA1,hβ1_notA2]⟩
  let m:=n - 3;have hm:3<=m:=by omega
  let SeT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then ((I.Se' (cSh hn0 4 0)).erase c_sh |>.erase γ2).erase β1
    else if k=1 then (I.Se' (cSh hn0 4 1)).erase c_sh |>.erase γ2
    else if k=m - 1 then (I.Se' (cSh hn0 4 (m - 1))).erase γ2
    else I.Se' (cSh hn0 4 k)
  let SfT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then (I.Sf' (cSh hn0 4 0)).erase c_sh |>.erase γ2
    else if k=m - 1 then (I.Sf' (cSh hn0 4 (m - 1))).erase γ2
    else I.Sf' (cSh hn0 4 k)
  have q177:3<=(SeT 0).card:=by
    dsimp only [SeT];rw [if_pos rfl];have h0:=I.hSeC (cSh hn0 4 0);have h1:=cEg (I.Se' (cSh hn0 4 0)) c_sh;have h2:=cEg ((I.Se' (cSh hn0 4 0)).erase c_sh) γ2;have h3:=cEg (((I.Se' (cSh hn0 4 0)).erase c_sh).erase γ2) β1;omega
  obtain ⟨ceT,cfT,hcat,hce_m,hcf_m⟩:=c5b hm SeT SfT
    (by omega)
    (by dsimp only [SeT];rw [if_neg (by omega),if_pos rfl]
        have h0:=I.hSeC (cSh hn0 4 1);have h1:=cEg (I.Se' (cSh hn0 4 1)) c_sh;have h2:=cEg ((I.Se' (cSh hn0 4 1)).erase c_sh) γ2;omega)
    (by intro k hk2 hkm;dsimp only [SeT];rw [if_neg (by omega),if_neg (by omega)]
        split_ifs
        . have:=I.hSeC (cSh hn0 4 (m - 1));have:=cEg (I.Se' (cSh hn0 4 (m - 1))) γ2;omega
        . have:=I.hSeC (cSh hn0 4 k);omega)
    (by dsimp only [SfT];rw [if_pos rfl]
        have h0:=I.hSfC (cSh hn0 4 0);have h1:=cEg (I.Sf' (cSh hn0 4 0)) c_sh;have h2:=cEg ((I.Sf' (cSh hn0 4 0)).erase c_sh) γ2;omega)
    (by intro k hk1 hkm;dsimp only [SfT];rw [if_neg (by omega),if_neg (by omega)];exact I.hSfC _)
    (by dsimp only [SfT];rw [if_neg (by omega),if_pos rfl]
        have:=I.hSfC (cSh hn0 4 (m - 1));have:=cEg (I.Sf' (cSh hn0 4 (m - 1))) γ2;omega)
    (q177.trans (card_le_card subset_union_left))
  let S_e1:Finset (Fin 10):=I.Se' ⟨1,by omega⟩ \ {γ2,ceT (m - 2),ceT (m - 1),cfT (m - 2),cfT (m - 1)}
  let S_e2:Finset (Fin 10):=I.Se' ⟨2,by omega⟩ \ {γ2,ceT 0,ceT (m - 1),cfT (m - 1)}
  let S_f2:Finset (Fin 10):=I.Sf' ⟨2,by omega⟩ \ {c_sh,γ2,ceT 0}
  have q165:2<=S_e1.card:=by
    dsimp only [S_e1];have h1:=cSg (I.Se' ⟨1,by omega⟩) {γ2,ceT (m - 2),ceT (m - 1),cfT (m - 2),cfT (m - 1)}
    have h2:=cF5 γ2 (ceT (m - 2)) (ceT (m - 1)) (cfT (m - 2)) (cfT (m - 1));omega
  have q166:2<=S_e2.card:=by
    dsimp only [S_e2];have h0:=I.hSeC ⟨2,by omega⟩
    have h1:=cSg (I.Se' ⟨2,by omega⟩) {γ2,ceT 0,ceT (m - 1),cfT (m - 1)}
    have h2:=cQ4 γ2 (ceT 0) (ceT (m - 1)) (cfT (m - 1));omega
  have q167:1<=S_f2.card:=by
    dsimp only [S_f2];have h0:=I.hSfC ⟨2,by omega⟩
    have h1:=cSg (I.Sf' ⟨2,by omega⟩) {c_sh,γ2,ceT 0}
    have h2:=cT3 c_sh γ2 (ceT 0);omega
  obtain ⟨c_e1,hc_e1_S,c_e2,hc_e2_S,c_f2,hc_f2_S,h12,h1f,h2f⟩ :
      ∃ c1∈S_e1,∃ c2∈S_e2,∃ cf∈S_f2,c1≠c2/\c1≠cf/\c2≠cf:=by
    by_cases hγβ:γ2=β1
    ·
      have q168:3<=S_e1.card:=by
        have heq:S_e1=I.Se' ⟨1,by omega⟩ \ {ceT (m - 2),ceT (m - 1),cfT (m - 2),cfT (m - 1)}:=by
          ext x;simp only [S_e1,mem_sdiff,mem_insert,mem_singleton,not_or]
          exact ⟨fun ⟨hx,_,h2⟩=>⟨hx,h2⟩,fun ⟨hx,h2⟩=>⟨hx,fun he=>hβ1_notSe1 (hγβ▸he▸hx),h2⟩⟩
        rw [heq];have h1:=cSg (I.Se' ⟨1,by omega⟩) {ceT (m - 2),ceT (m - 1),cfT (m - 2),cfT (m - 1)}
        have h2:=cQ4 (ceT (m - 2)) (ceT (m - 1)) (cfT (m - 2)) (cfT (m - 1));omega
      obtain ⟨cf,hcf⟩:=card_pos.mp (by omega:0<S_f2.card)
      obtain ⟨c2,hc2,hc2_ne⟩:=exSd (s:=S_e2) (t:={cf}) (by simp;omega)
      obtain ⟨c1,hc1,hc1_ne⟩:=exSd (s:=S_e1) (t:={cf,c2})
        (by have:=cP2 cf c2;omega)
      simp only [mem_insert,mem_singleton,not_or] at hc2_ne hc1_ne;exact ⟨c1,hc1,c2,hc2,cf,hcf,hc1_ne.2,hc1_ne.1,hc2_ne⟩
    ·
      have hβ1_not_S1:β1∉S_e1:=fun h=>hβ1_notSe1 (mem_sdiff.mp h).1
      have hβ1_ne_cat0:β1≠ceT 0:=fun h=>by
        have hm0:=hce_m 0 (by omega);dsimp only [SeT] at hm0;rw [if_pos rfl] at hm0
        exact (mem_erase.mp hm0).1 h.symm
      have q121:cSh hn0 4 (m - 1)=⟨0,by omega⟩:=by
        apply Fin.ext;dsimp [cSh];have:4+(m - 1)=n:=(by omega);rw [this,Nat.mod_self]
      have hβ1_ne_catLast:β1≠ceT (m - 1):=fun h=>by
        have hmL:=hce_m (m - 1) (by omega);dsimp only [SeT] at hmL
        rw [if_neg (by omega),if_neg (by omega),if_pos rfl,q121] at hmL
        have hmem:=erase_subset _ _ hmL;rw [I.hSeE] at hmem;exact (mem_sdiff.mp hmem).2 (mem_union_right _ (h▸hβ1_A0))
      have hβ1_ne_cfLast:β1≠cfT (m - 1):=fun h=>by
        have hmL:=hcf_m (m - 1) (by omega);dsimp only [SfT] at hmL
        rw [if_neg (by omega),if_pos rfl,q121] at hmL
        have hmem:=erase_subset _ _ hmL;exact disjoint_left.mp (I.q0' ⟨0,by omega⟩) hβ1_A0 (h▸hmem)
      have hβ1_in_S2:β1∈S_e2:=by
        refine mem_sdiff.mpr ⟨hβ1_inSe2,?_⟩
        simp only [mem_insert,mem_singleton,not_or];exact ⟨Ne.symm hγβ,hβ1_ne_cat0,hβ1_ne_catLast,hβ1_ne_cfLast⟩
      obtain ⟨cf,hcf⟩:=card_pos.mp (by omega:0<S_f2.card)
      by_cases hcfβ:cf=β1
      . obtain ⟨c2,hc2,hc2_ne⟩:=exSd (s:=S_e2) (t:={cf}) (by simp;omega)
        obtain ⟨c1,hc1,hc1_ne⟩:=exSd (s:=S_e1) (t:={c2}) (by simp;omega)
        have q178:c1≠cf:=fun h=>hβ1_not_S1 (hcfβ▸h▸hc1)
        exact ⟨c1,hc1,c2,hc2,cf,hcf,fun h=>hc1_ne (by simp [h]),q178,fun h=>hc2_ne (by simp [h])⟩
      . obtain ⟨c1,hc1,hc1_ne⟩:=exSd (s:=S_e1) (t:={cf}) (by simp;omega)
        have hc1_ne_β1:c1≠β1:=fun h=>hβ1_not_S1 (h▸hc1)
        exact ⟨c1,hc1,β1,hβ1_in_S2,cf,hcf,hc1_ne_β1,fun h=>hc1_ne (by simp [h]),Ne.symm hcfβ⟩
  let ceC:Fin n->Fin 10:=fun i =>
    if i.val=1 then c_e1 else if i.val=2 then c_e2 else if i.val=3 then c_sh
    else ceT (cOf 4 i)
  let spC:Fin n->Fin 10:=fun i =>
    if i.val=1 then γ2 else if i.val=2 then c_f2 else if i.val=3 then γ2
    else cfT (cOf 4 i)
  have q1:∀ i:Fin n,i.val≠1->i.val≠2->i.val≠3->cOf 4 i < m:=fun i h1 h2 h3=>by
    dsimp [cOf];have hi:=i.isLt;by_cases h0:i.val=0
    . rw [h0];simp [Nat.mod_eq_of_lt (by omega:n - 4<n)];omega
    . have:i.val+n - 4=(i.val - 4)+n:=by omega
      rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega
  have hoff4_0:cOf 4 (⟨0,by omega⟩:Fin n)=m - 1:=by
    dsimp [cOf];simp [Nat.mod_eq_of_lt (by omega:n - 4<n)];omega
  have q32:cOf 4 (⟨n - 1,by omega⟩:Fin n)=m - 2:=by
    dsimp [cOf];have:n - 1+n - 4=(n - 5)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega
  have hoff4_4:cOf 4 (⟨4,by omega⟩:Fin n)=0:=by
    dsimp [cOf];have:4+n - 4=n:=(by omega);rw [this,Nat.mod_self]
  have hoff4_5:cOf 4 (⟨5,by omega⟩:Fin n)=1:=by
    dsimp [cOf];have:5+n - 4=1+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have q179':∀ i:Fin n,∀ hlt:cOf 4 i < m,ceT (cOf 4 i)∈I.Se' i:=by
    intro i hlt;have hm':=hce_m (cOf 4 i) hlt;dsimp only [SeT] at hm';split_ifs at hm' with h0 h1 hL
    . rw [(congrArg (cSh hn0 4) h0.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hm'))
    . rw [(congrArg (cSh hn0 4) h1.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact erase_subset _ _ (erase_subset _ _ hm')
    . rw [(congrArg (cSh hn0 4) hL.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact erase_subset _ _ hm'
    . rwa [cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i] at hm'
  have q180':∀ i:Fin n,∀ hlt:cOf 4 i < m,cfT (cOf 4 i)∈I.Sf' i:=by
    intro i hlt;have hm':=hcf_m (cOf 4 i) hlt;dsimp only [SfT] at hm';split_ifs at hm' with h0 hL
    . rw [(congrArg (cSh hn0 4) h0.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact erase_subset _ _ (erase_subset _ _ hm')
    . rw [(congrArg (cSh hn0 4) hL.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact erase_subset _ _ hm'
    . rwa [cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i] at hm'
  have q61:∀ i:Fin n,i.val=4\/i.val=5->ceT (cOf 4 i)≠c_sh:=by
    intro i hi;rcases hi with h4|h5
    . have hi':i=⟨4,by omega⟩:=Fin.ext h4;rw [hi',hoff4_4]
      have hm':=hce_m 0 (by omega);dsimp only [SeT] at hm';rw [if_pos rfl] at hm'
      exact (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hm'))).1
    . have hi':i=⟨5,by omega⟩:=Fin.ext h5;rw [hi',hoff4_5]
      have hm':=hce_m 1 (by omega);dsimp only [SeT] at hm';rw [if_neg (by omega),if_pos rfl] at hm'
      exact (mem_erase.mp (erase_subset _ _ hm')).1
  have hce_ne_γ2_450:∀ i:Fin n,i.val=4\/i.val=5\/i.val=0->ceT (cOf 4 i)≠γ2:=by
    intro i hi;rcases hi with h4|h5|h0
    . have hi':i=⟨4,by omega⟩:=Fin.ext h4;rw [hi',hoff4_4]
      have hm':=hce_m 0 (by omega);dsimp only [SeT] at hm';rw [if_pos rfl] at hm'
      exact (mem_erase.mp (erase_subset _ _ hm')).1
    . have hi':i=⟨5,by omega⟩:=Fin.ext h5;rw [hi',hoff4_5]
      have hm':=hce_m 1 (by omega);dsimp only [SeT] at hm';rw [if_neg (by omega),if_pos rfl] at hm'
      exact (mem_erase.mp hm').1
    . have hi':i=⟨0,by omega⟩:=Fin.ext h0;rw [hi',hoff4_0]
      have hm':=hce_m (m - 1) (by omega);dsimp only [SeT] at hm'
      rw [if_neg (by omega),if_neg (by omega),if_pos rfl] at hm'
      exact (mem_erase.mp hm').1
  have q181:cfT 0≠c_sh:=by
    have hm':=hcf_m 0 (by omega);dsimp only [SfT] at hm';rw [if_pos rfl] at hm'
    exact (mem_erase.mp (erase_subset _ _ hm')).1
  have hcf_ne_γ2_40:∀ i:Fin n,i.val=4\/i.val=0->cfT (cOf 4 i)≠γ2:=by
    intro i hi;rcases hi with h4|h0
    . have hi':i=⟨4,by omega⟩:=Fin.ext h4;rw [hi',hoff4_4]
      have hm':=hcf_m 0 (by omega);dsimp only [SfT] at hm';rw [if_pos rfl] at hm'
      exact (mem_erase.mp hm').1
    . have hi':i=⟨0,by omega⟩:=Fin.ext h0;rw [hi',hoff4_0]
      have hm':=hcf_m (m - 1) (by omega);dsimp only [SfT] at hm'
      rw [if_neg (by omega),if_pos rfl] at hm'
      exact (mem_erase.mp hm').1
  rcases mem_sdiff.mp hc_e1_S with ⟨he1S',he1N⟩;rcases mem_sdiff.mp hc_e2_S with ⟨q122',q30⟩;rcases mem_sdiff.mp hc_f2_S with ⟨q33',q2⟩;simp only [mem_insert,mem_singleton,not_or] at he1N q30 q2;have q123:c_e1≠c_sh:=fun h=>q83 (h▸he1S')
  have q124:c_e2≠c_sh:=fun h=>q84 (h▸q122')
  refine ⟨ceC,spC,?_,?_,?_,?_,?_⟩
  . intro i;dsimp only [ceC]
    by_cases h1:i.val=1;. rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸he1S'
    rw [if_neg h1];by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸q122'
    rw [if_neg h2];by_cases h3:i.val=3;. rw [if_pos h3];exact (Fin.ext h3:i=⟨3,by omega⟩)▸q82
    rw [if_neg h3];exact q179' i (q1 i h1 h2 h3)
  . intro i;dsimp only [spC]
    by_cases h1:i.val=1;. rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸hγ2_f1
    rw [if_neg h1];by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸q33'
    rw [if_neg h2];by_cases h3:i.val=3;. rw [if_pos h3];exact (Fin.ext h3:i=⟨3,by omega⟩)▸hγ2_f3
    rw [if_neg h3];exact q180' i (q1 i h1 h2 h3)
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    by_cases hiW:i.val≠1/\i.val≠2/\i.val≠3
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      . dsimp only [ceC] at hcq
        rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2,if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;have hi_lt:=q1 i hiW.1 hiW.2.1 hiW.2.2;have hj_lt:=q1 j hjW.1 hjW.2.1 hjW.2.2;have hne_o:cOf 4 i≠cOf 4 j:=fun h=>hne ((cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i).symm.trans ((congrArg (cSh hn0 4) h).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) j)))
        have hd:cOf 4 i<=cOf 4 j+2/\cOf 4 j<=cOf 4 i+2:=by
          rcases hds with h1|h1
          . have:=cycOff_diff_le2 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) i j hi_lt hj_lt h1;omega
          . have:=cycOff_diff_le2 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) j i hj_lt hi_lt h1;omega
        exact hcat.1 (cOf 4 i) (cOf 4 j) hi_lt hj_lt hne_o hd.1 hd.2 hcq
      ·
        rw [cycSub_val hn0,cycSub_val hn0] at hds;dsimp only [ceC] at hcq;rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2] at hcq;by_cases hj1:j.val=1
        . rw [if_pos hj1] at hcq
          have h0:i.val≠0:=fun h=>he1N.2.2.1 (by have hi':i=⟨0,by omega⟩:=Fin.ext h;rw [hi',hoff4_0] at hcq;exact hcq.symm)
          have hL:i.val≠n - 1:=fun h=>he1N.2.1 (by have hi':i=⟨n - 1,by omega⟩:=Fin.ext h;rw [hi',q32] at hcq;exact hcq.symm)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hj2:j.val=2
          . rw [if_neg hj1,if_pos hj2] at hcq
            have h0:i.val≠0:=fun h=>q30.2.2.1 (by have hi':i=⟨0,by omega⟩:=Fin.ext h;rw [hi',hoff4_0] at hcq;exact hcq.symm)
            have h4:i.val≠4:=fun h=>q30.2.1 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rw [hi',hoff4_4] at hcq;exact hcq.symm)
            rcases hds with h|h<;>split_ifs at h<;>omega
          . have hj3:j.val=3:=by omega
            rw [if_neg hj1,if_neg hj2,if_pos hj3] at hcq;have h4:i.val≠4:=fun h=>q61 i (Or.inl h) hcq
            have h5:i.val≠5:=fun h=>q61 i (Or.inr h) hcq
            rcases hds with h|h<;>split_ifs at h<;>omega
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      ·
        rw [cycSub_val hn0,cycSub_val hn0] at hds;dsimp only [ceC] at hcq;rw [if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          have h0:j.val≠0:=fun h=>he1N.2.2.1 (by have hj':j=⟨0,by omega⟩:=Fin.ext h;rw [hj',hoff4_0] at hcq;exact hcq)
          have hL:j.val≠n - 1:=fun h=>he1N.2.1 (by have hj':j=⟨n - 1,by omega⟩:=Fin.ext h;rw [hj',q32] at hcq;exact hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hi2:i.val=2
          . rw [if_neg hi1,if_pos hi2] at hcq
            have h0:j.val≠0:=fun h=>q30.2.2.1 (by have hj':j=⟨0,by omega⟩:=Fin.ext h;rw [hj',hoff4_0] at hcq;exact hcq)
            have h4:j.val≠4:=fun h=>q30.2.1 (by have hj':j=⟨4,by omega⟩:=Fin.ext h;rw [hj',hoff4_4] at hcq;exact hcq)
            rcases hds with h|h<;>split_ifs at h<;>omega
          . have hi3:i.val=3:=by omega
            rw [if_neg hi1,if_neg hi2,if_pos hi3] at hcq;have h4:j.val≠4:=fun h=>q61 j (Or.inl h) hcq.symm
            have h5:j.val≠5:=fun h=>q61 j (Or.inr h) hcq.symm
            rcases hds with h|h<;>split_ifs at h<;>omega
      ·
        dsimp only [ceC] at hcq;by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          by_cases hj2:j.val=2
          . rw [if_neg (by omega),if_pos hj2] at hcq;exact h12 hcq
          . have hj3:j.val=3:=by omega
            rw [if_neg (by omega),if_neg hj2,if_pos hj3] at hcq;exact q123 hcq
        . by_cases hi2:i.val=2
          . rw [if_neg hi1,if_pos hi2] at hcq
            by_cases hj1:j.val=1
            . rw [if_pos hj1] at hcq;exact h12 hcq.symm
            . have hj3:j.val=3:=by omega
              rw [if_neg hj1,if_neg (by omega),if_pos hj3] at hcq;exact q124 hcq
          . have hi3:i.val=3:=by omega
            rw [if_neg hi1,if_neg hi2,if_pos hi3] at hcq;by_cases hj1:j.val=1
            . rw [if_pos hj1] at hcq;exact q123 hcq.symm
            . have hj2:j.val=2:=by omega
              rw [if_neg hj1,if_pos hj2] at hcq;exact q124 hcq.symm
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    by_cases hiW:i.val≠1/\i.val≠2/\i.val≠3
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      . dsimp only [spC] at hcq
        rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2,if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;have hi_lt:=q1 i hiW.1 hiW.2.1 hiW.2.2;have hj_lt:=q1 j hjW.1 hjW.2.1 hjW.2.2;have hne_o:cOf 4 i≠cOf 4 j:=fun h=>hne ((cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i).symm.trans ((congrArg (cSh hn0 4) h).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) j)))
        have hd:cOf 4 i+1=cOf 4 j\/cOf 4 j+1=cOf 4 i:=by
          rcases hds with h1|h1
          . have:=cycOff_diff_le1 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) i j hi_lt hj_lt h1;omega
          . have:=cycOff_diff_le1 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) j i hj_lt hi_lt h1;omega
        exact hcat.2.1 (cOf 4 i) (cOf 4 j) hi_lt hj_lt hd hcq
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [spC] at hcq;rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2] at hcq;by_cases hj1:j.val=1
        . rw [if_pos hj1] at hcq
          have h0:i.val≠0:=fun h=>hcf_ne_γ2_40 i (Or.inr h) hcq
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hj2:j.val=2
          . rcases hds with h|h<;>split_ifs at h<;>omega
          . have hj3:j.val=3:=by omega
            rw [if_neg hj1,if_neg hj2,if_pos hj3] at hcq;have h4:i.val≠4:=fun h=>hcf_ne_γ2_40 i (Or.inl h) hcq
            rcases hds with h|h<;>split_ifs at h<;>omega
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [spC] at hcq;rw [if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          have h0:j.val≠0:=fun h=>hcf_ne_γ2_40 j (Or.inr h) hcq.symm
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hi2:i.val=2
          . rcases hds with h|h<;>split_ifs at h<;>omega
          . have hi3:i.val=3:=by omega
            rw [if_neg hi1,if_neg hi2,if_pos hi3] at hcq;have h4:j.val≠4:=fun h=>hcf_ne_γ2_40 j (Or.inl h) hcq.symm
            rcases hds with h|h<;>split_ifs at h<;>omega
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [spC] at hcq;by_cases hi2:i.val=2
        . rw [if_neg (by omega),if_pos hi2] at hcq
          by_cases hj1:j.val=1
          . rw [if_pos hj1] at hcq;exact q2.2.1 hcq
          . have hj3:j.val=3:=by omega
            rw [if_neg hj1,if_neg (by omega),if_pos hj3] at hcq;exact q2.2.1 hcq
        . by_cases hj2:j.val=2
          . by_cases hi1:i.val=1
            . rw [if_pos hi1,if_neg (by omega),if_pos hj2] at hcq;exact q2.2.1 hcq.symm
            . have hi3:i.val=3:=by omega
              rw [if_neg hi1,if_neg hi2,if_pos hi3,if_neg (by omega),if_pos hj2] at hcq;exact q2.2.1 hcq.symm
          . rcases hds with h|h<;>split_ifs at h<;>omega
  ·
    intro i j hds hcq;have hi:=i.isLt;have hj:=j.isLt;by_cases hiW:i.val≠1/\i.val≠2/\i.val≠3
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      . dsimp only [ceC,spC] at hcq
        rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2,if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;have hi_lt:=q1 i hiW.1 hiW.2.1 hiW.2.2;have hj_lt:=q1 j hjW.1 hjW.2.1 hjW.2.2;have hd:cOf 4 i<=cOf 4 j+2/\cOf 4 j<=cOf 4 i+1:=by
          rcases hds with h1|h1
          . have:=cycOff_diff_le2 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) i j hi_lt hj_lt h1;omega
          . have:=cycOff_diff_le1 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) j i hj_lt hi_lt h1;omega
        exact hcat.2.2 (cOf 4 i) (cOf 4 j) hi_lt hj_lt hd.1 hd.2 hcq
      ·
        rw [cycSub_val hn0,cycSub_val hn0] at hds;dsimp only [ceC,spC] at hcq;rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2] at hcq;by_cases hj1:j.val=1
        . rw [if_pos hj1] at hcq
          have h0:i.val≠0:=fun h=>hce_ne_γ2_450 i (Or.inr (Or.inr h)) hcq
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hj2:j.val=2
          . rw [if_neg hj1,if_pos hj2] at hcq
            have h4:i.val≠4:=fun h=>q2.2.2 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rw [hi',hoff4_4] at hcq;exact hcq.symm)
            rcases hds with h|h<;>split_ifs at h<;>omega
          . have hj3:j.val=3:=by omega
            rw [if_neg hj1,if_neg hj2,if_pos hj3] at hcq;have h4:i.val≠4:=fun h=>hce_ne_γ2_450 i (Or.inl h) hcq
            have h5:i.val≠5:=fun h=>hce_ne_γ2_450 i (Or.inr (Or.inl h)) hcq
            rcases hds with h|h<;>split_ifs at h<;>omega
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      ·
        rw [cycSub_val hn0,cycSub_val hn0] at hds;dsimp only [ceC,spC] at hcq;rw [if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          have h0:j.val≠0:=fun h=>he1N.2.2.2.2 (by have hj':j=⟨0,by omega⟩:=Fin.ext h;rw [hj',hoff4_0] at hcq;exact hcq)
          have hL:j.val≠n - 1:=fun h=>he1N.2.2.2.1 (by have hj':j=⟨n - 1,by omega⟩:=Fin.ext h;rw [hj',q32] at hcq;exact hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hi2:i.val=2
          . rw [if_neg hi1,if_pos hi2] at hcq
            have h0:j.val≠0:=fun h=>q30.2.2.2 (by have hj':j=⟨0,by omega⟩:=Fin.ext h;rw [hj',hoff4_0] at hcq;exact hcq)
            rcases hds with h|h<;>split_ifs at h<;>omega
          . have hi3:i.val=3:=by omega
            rw [if_neg hi1,if_neg hi2,if_pos hi3] at hcq;have h4:j.val≠4:=fun h=>q181 (by have hj':j=⟨4,by omega⟩:=Fin.ext h;rw [hj',hoff4_4] at hcq;exact hcq.symm)
            rcases hds with h|h<;>split_ifs at h<;>omega
      ·
        rw [cycSub_val hn0,cycSub_val hn0] at hds;dsimp only [ceC,spC] at hcq;by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact he1N.1 hcq
          by_cases hj2:j.val=2;. rw [if_neg hj1,if_pos hj2] at hcq;exact h1f hcq
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hi2:i.val=2
          . rw [if_neg hi1,if_pos hi2] at hcq
            by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact q30.1 hcq
            by_cases hj2:j.val=2;. rw [if_neg hj1,if_pos hj2] at hcq;exact h2f hcq
            have hj3:j.val=3:=by omega
            rw [if_neg hj1,if_neg hj2,if_pos hj3] at hcq;exact q30.1 hcq
          . have hi3:i.val=3:=by omega
            rw [if_neg hi1,if_neg hi2,if_pos hi3] at hcq
            by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact hγ2_ne_sh.symm hcq
            by_cases hj2:j.val=2;. rw [if_neg hj1,if_pos hj2] at hcq;exact q2.1 hcq.symm
            have hj3:j.val=3:=by omega
            rw [if_neg hj1,if_neg hj2,if_pos hj3] at hcq;exact hγ2_ne_sh.symm hcq
private theorem c4c1 {n:ℕ} {hn:7<=n} (I:CLI n hn)
    (h01:Disjoint (I.A ⟨0,by omega⟩) (I.A ⟨1,by omega⟩))
    (hb1:(I.A ⟨0,by omega⟩∩I.Sf' ⟨1,by omega⟩).Nonempty) :
    ∃ ceC spC:Fin n->Fin 10,VCy hn I.Se' I.Sf' ceC spC:=by
  have hn0:0<n:=by omega
  have hnE0:∀ x∈I.A ⟨0,by omega⟩,x∉I.Se' ⟨0,by omega⟩:=fun x hx=>by
    rw [I.hSeE];simp [hx]
  have hnE1:∀ x∈I.A ⟨0,by omega⟩,x∉I.Se' ⟨1,by omega⟩:=fun x hx=>by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];simp [hx]
  have hnE11:∀ x∈I.A ⟨1,by omega⟩,x∉I.Se' ⟨1,by omega⟩:=fun x hx=>by
    rw [I.hSeE];simp [hx]
  have hmE2:∀ x∈I.A ⟨0,by omega⟩,x∈I.Se' ⟨2,by omega⟩:=fun x hx=>by
    have hp:cPr hn0 ⟨2,by omega⟩=⟨1,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [disjoint_left.mp h01 hx,disjoint_left.mp I.hA02 hx]⟩
  have hnF0:∀ x∈I.A ⟨0,by omega⟩,x∉I.Sf' ⟨0,by omega⟩:=fun x hx =>
    disjoint_left.mp (I.q0' ⟨0,by omega⟩) hx
  have q35:(I.Se' ⟨1,by omega⟩).card=6:=by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp,card_sdiff,inter_univ,card_univ,Fintype.card_fin,
        card_union_of_disjoint h01,I.hAC,I.hAC]
  have hoff3:∀ i:Fin n,3<=i.val->cOf 3 i=i.val - 3:=fun i hi=>by
    dsimp [cOf];have hlt:=i.isLt;have:i.val+n - 3=(i.val - 3)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨α1,hα1⟩:=hb1;have hα1_A0:α1∈I.A ⟨0,by omega⟩:=(mem_inter.mp hα1).1
  have hα1_Sf1:α1∈I.Sf' ⟨1,by omega⟩:=(mem_inter.mp hα1).2
  obtain ⟨β1,hβ1_ne,hA0_eq⟩:=exO2 (I.hAC ⟨0,by omega⟩) hα1_A0
  have hβ1_A0:β1∈I.A ⟨0,by omega⟩:=by rw [hA0_eq];simp
  have hβ1_Se2:β1∈I.Se' ⟨2,by omega⟩:=hmE2 β1 hβ1_A0
  let γ1:=I.γ1;have hγ1_f0:γ1∈I.Sf' ⟨0,by omega⟩:=(mem_inter.mp I.hg1m).1
  have hγ1_f2:γ1∈I.Sf' ⟨2,by omega⟩:=(mem_inter.mp I.hg1m).2
  have hγ1_ne_α1:γ1≠α1:=fun h=>hnF0 α1 hα1_A0 (h▸hγ1_f0)
  have hγ1_ne_β1:γ1≠β1:=fun h=>hnF0 β1 hβ1_A0 (h▸hγ1_f0)
  let m:=n - 3;have hm:3<=m:=by omega
  let SeT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Se' (cSh hn0 3 0) \ {α1,β1,γ1}
    else if k=1 then I.Se' (cSh hn0 3 1) \ {β1,γ1}
    else if k=m - 1 then (I.Se' (cSh hn0 3 (m - 1))).erase γ1
    else I.Se' (cSh hn0 3 k)
  let SfT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Sf' (cSh hn0 3 0) \ {β1,γ1}
    else if k=m - 1 then (I.Sf' (cSh hn0 3 (m - 1))).erase γ1
    else I.Sf' (cSh hn0 3 k)
  have hcat0:3<=(SeT 0).card:=by
    dsimp only [SeT];rw [if_pos rfl];have:=I.hSeC (cSh hn0 3 0);have:=cSg (I.Se' (cSh hn0 3 0)) {α1,β1,γ1};have:=cT3 α1 β1 γ1;omega
  obtain ⟨ceT,cfT,hcat,hce_m,hcf_m⟩:=c5b hm SeT SfT
    (by omega)
    (by dsimp only [SeT];rw [if_neg (by omega),if_pos rfl]
        have:=I.hSeC (cSh hn0 3 1);have:=cSg (I.Se' (cSh hn0 3 1)) {β1,γ1}
        have:=cP2 β1 γ1;omega)
    (by intro k hk2 hkm;dsimp only [SeT];rw [if_neg (by omega),if_neg (by omega)];split_ifs
        . have:=I.hSeC (cSh hn0 3 (m - 1));have:=cEg (I.Se' (cSh hn0 3 (m - 1))) γ1;omega
        . exact (I.hSeC _).trans' (by omega))
    (by dsimp only [SfT];rw [if_pos rfl]
        have:=I.hSfC (cSh hn0 3 0);have:=cSg (I.Sf' (cSh hn0 3 0)) {β1,γ1}
        have:=cP2 β1 γ1;omega)
    (by intro k hk1 hkm;dsimp only [SfT];rw [if_neg (by omega),if_neg (by omega)];exact I.hSfC _)
    (by dsimp only [SfT];rw [if_neg (by omega),if_pos rfl]
        have:=I.hSfC (cSh hn0 3 (m - 1));have:=cEg (I.Sf' (cSh hn0 3 (m - 1))) γ1;omega)
    (hcat0.trans (card_le_card subset_union_left))
  obtain ⟨c_e0,he0S,he0N⟩:=exSd (s:=I.Se' ⟨0,by omega⟩)
    (t:={γ1,ceT (m - 2),ceT (m - 1),cfT (m - 2),cfT (m - 1)})
    (by have:=I.hSeC ⟨0,by omega⟩;have:=cF5 γ1 (ceT (m - 2)) (ceT (m - 1)) (cfT (m - 2)) (cfT (m - 1));omega)
  obtain ⟨c_e1,he1S,he1N⟩:=exSd (s:=I.Se' ⟨1,by omega⟩)
    (t:={γ1,ceT 0,ceT (m - 1),cfT (m - 1),c_e0})
    (by have:=cF5 γ1 (ceT 0) (ceT (m - 1)) (cfT (m - 1)) c_e0;omega)
  simp only [mem_insert,mem_singleton,not_or] at he0N he1N;have hc_e0_ne_α1:c_e0≠α1:=fun h=>hnE0 α1 hα1_A0 (h▸he0S)
  have hc_e0_ne_β1:c_e0≠β1:=fun h=>hnE0 β1 hβ1_A0 (h▸he0S)
  have hc_e1_ne_α1:c_e1≠α1:=fun h=>hnE1 α1 hα1_A0 (h▸he1S)
  have hc_e1_ne_β1:c_e1≠β1:=fun h=>hnE1 β1 hβ1_A0 (h▸he1S)
  let ceC:Fin n->Fin 10:=fun i =>
    if i.val=0 then c_e0 else if i.val=1 then c_e1 else if i.val=2 then β1
    else ceT (i.val - 3)
  let spC:Fin n->Fin 10:=fun i =>
    if i.val=0 then γ1 else if i.val=1 then α1 else if i.val=2 then γ1
    else cfT (i.val - 3)
  have heN0:ceT 0∉({α1,β1,γ1}:Finset (Fin 10)):=by
    have hm0:=hce_m 0 (by omega);dsimp only [SeT] at hm0;rw [if_pos rfl] at hm0;exact (mem_sdiff.mp hm0).2
  have heN1:ceT 1∉({β1,γ1}:Finset (Fin 10)):=by
    have hm1:=hce_m 1 (by omega);dsimp only [SeT] at hm1;rw [if_neg (by omega),if_pos rfl] at hm1;exact (mem_sdiff.mp hm1).2
  have heNL:ceT (m - 1)≠γ1:=by
    have hmL:=hce_m (m - 1) (by omega);dsimp only [SeT] at hmL
    rw [if_neg (by omega),if_neg (by omega),if_pos rfl] at hmL;exact (mem_erase.mp hmL).1
  have hfN0:cfT 0∉({β1,γ1}:Finset (Fin 10)):=by
    have hm0:=hcf_m 0 (by omega);dsimp only [SfT] at hm0;rw [if_pos rfl] at hm0;exact (mem_sdiff.mp hm0).2
  have hfNL:cfT (m - 1)≠γ1:=by
    have hmL:=hcf_m (m - 1) (by omega);dsimp only [SfT] at hmL
    rw [if_neg (by omega),if_pos rfl] at hmL;exact (mem_erase.mp hmL).1
  simp only [mem_insert,mem_singleton,not_or] at heN0 heN1 hfN0;refine ⟨ceC,spC,?_,?_,?_,?_,?_⟩
  . intro i;have hi:=i.isLt;dsimp only [ceC]
    by_cases h0:i.val=0;. rw [if_pos h0];exact (Fin.ext h0:i=⟨0,by omega⟩)▸he0S
    rw [if_neg h0];by_cases h1:i.val=1;. rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸he1S
    rw [if_neg h1];by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸hβ1_Se2
    rw [if_neg h2];have hm':=hce_m (i.val - 3) (s3l hi h0 h1 h2);dsimp only [SeT] at hm';have hsh:cSh hn0 3 (i.val - 3)=i:=by rw [←hoff3 i (g3n h0 h1 h2),cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i]
    split_ifs at hm' with hk0 hk1 hkL
    . rw [(congrArg (cSh hn0 3) hk0.symm).trans hsh] at hm';exact (mem_sdiff.mp hm').1
    . rw [(congrArg (cSh hn0 3) hk1.symm).trans hsh] at hm';exact (mem_sdiff.mp hm').1
    . rw [(congrArg (cSh hn0 3) hkL.symm).trans hsh] at hm';exact erase_subset _ _ hm'
    . rwa [hsh] at hm'
  . intro i;have hi:=i.isLt;dsimp only [spC]
    by_cases h0:i.val=0;. rw [if_pos h0];exact (Fin.ext h0:i=⟨0,by omega⟩)▸hγ1_f0
    rw [if_neg h0];by_cases h1:i.val=1;. rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸hα1_Sf1
    rw [if_neg h1];by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸hγ1_f2
    rw [if_neg h2];have hm':=hcf_m (i.val - 3) (s3l hi h0 h1 h2);dsimp only [SfT] at hm';have hsh:cSh hn0 3 (i.val - 3)=i:=by rw [←hoff3 i (g3n h0 h1 h2),cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i]
    split_ifs at hm' with hk0 hkL
    . rw [(congrArg (cSh hn0 3) hk0.symm).trans hsh] at hm';exact (mem_sdiff.mp hm').1
    . rw [(congrArg (cSh hn0 3) hkL.symm).trans hsh] at hm';exact erase_subset _ _ hm'
    . rwa [hsh] at hm'
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+3<=j.val/\j.val+3<=i.val+n)\/(j.val+3<=i.val/\i.val+3<=j.val+n):=by
      dsimp only [ceC] at hcq;by_cases hi0:i.val=0
      . rw [if_pos hi0] at hcq
        by_cases hj0:j.val=0;. exact absurd (hi0.trans hj0.symm) hne_v
        rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd hcq.symm he1N.2.2.2.2
        rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact absurd hcq hc_e0_ne_β1
        rw [if_neg hj2] at hcq;have h1:j.val≠n - 2:=fun h=>he0N.2.1 (by have:j.val - 3=m - 2:=s35 h;rwa [this] at hcq)
        have h2:j.val≠n - 1:=fun h=>he0N.2.2.1 (by have:j.val - 3=m - 1:=s34 h;rwa [this] at hcq)
        exact f30 hn hi0 hj hj0 hj1 hj2 h1 h2
      . rw [if_neg hi0] at hcq
        by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          by_cases hj0:j.val=0;. rw [if_pos hj0] at hcq;exact absurd hcq he1N.2.2.2.2
          rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. exact absurd (hi1.trans hj1.symm) hne_v
          rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact absurd hcq hc_e1_ne_β1
          rw [if_neg hj2] at hcq;have h1:j.val≠3:=fun h=>he1N.2.1 (by have:j.val - 3=0:=s30 h;rwa [this] at hcq)
          have h2:j.val≠n - 1:=fun h=>he1N.2.2.1 (by have:j.val - 3=m - 1:=s34 h;rwa [this] at hcq)
          exact f31 hn hi1 hj hj0 hj1 hj2 h1 h2
        . rw [if_neg hi1] at hcq
          by_cases hi2:i.val=2
          . rw [if_pos hi2] at hcq
            by_cases hj0:j.val=0;. rw [if_pos hj0] at hcq;exact absurd hcq.symm hc_e0_ne_β1
            rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd hcq.symm hc_e1_ne_β1
            rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. exact absurd (hi2.trans hj2.symm) hne_v
            rw [if_neg hj2] at hcq;have h1:j.val≠3:=fun h=>heN0.2.1 (by have:j.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
            have h2:j.val≠4:=fun h=>heN1.1 (by have:j.val - 3=1:=s31 h;rw [this] at hcq;exact hcq.symm)
            exact f32 hn hi2 hj hj0 hj1 hj2 h1 h2
          . rw [if_neg hi2] at hcq
            by_cases hj0:j.val=0
            . rw [if_pos hj0] at hcq
              have h1:i.val≠n - 2:=fun h=>he0N.2.1 (by have:i.val - 3=m - 2:=s35 h;rw [this] at hcq;exact hcq.symm)
              have h2:i.val≠n - 1:=fun h=>he0N.2.2.1 (by have:i.val - 3=m - 1:=s34 h;rw [this] at hcq;exact hcq.symm)
              exact f3s (f30 hn hj0 hi hi0 hi1 hi2 h1 h2)
            . rw [if_neg hj0] at hcq
              by_cases hj1:j.val=1
              . rw [if_pos hj1] at hcq
                have h1:i.val≠3:=fun h=>he1N.2.1 (by have:i.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
                have h2:i.val≠n - 1:=fun h=>he1N.2.2.1 (by have:i.val - 3=m - 1:=s34 h;rw [this] at hcq;exact hcq.symm)
                exact f3s (f31 hn hj1 hi hi0 hi1 hi2 h1 h2)
              . rw [if_neg hj1] at hcq
                by_cases hj2:j.val=2
                . rw [if_pos hj2] at hcq
                  have h1:i.val≠3:=fun h=>heN0.2.1 (by have:i.val - 3=0:=s30 h;rwa [this] at hcq)
                  have h2:i.val≠4:=fun h=>heN1.1 (by have:i.val - 3=1:=s31 h;rwa [this] at hcq)
                  exact f3s (f32 hn hj2 hi hi0 hi1 hi2 h1 h2)
                . rw [if_neg hj2] at hcq
                  have hnt:¬ (i.val - 3<=j.val - 3+2/\j.val - 3<=i.val - 3+2):=fun hd =>
                    hcat.1 (i.val - 3) (j.val - 3) (s3l hi hi0 hi1 hi2) (s3l hj hj0 hj1 hj2) (fun he=>hne_v (s3i (g3n hi0 hi1 hi2) (g3n hj0 hj1 hj2) he)) hd.1 hd.2 hcq
                  exact f3c hn hi hj hi0 hi1 hi2 hj0 hj1 hj2 hnt
    exact nc3 hi hj hds hfr
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+2<=j.val/\j.val+2<=i.val+n)\/(j.val+2<=i.val/\i.val+2<=j.val+n):=by
      dsimp only [spC] at hcq;by_cases hi0:i.val=0
      . rw [if_pos hi0] at hcq
        by_cases hj0:j.val=0;. exact absurd (hi0.trans hj0.symm) hne_v
        rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd hcq hγ1_ne_α1
        rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. exact f20 hn hi0 hj hj0 hj1 (fun h=>Nat.ne_of_lt (Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide:3<7) hn)) (hj2.symm.trans h))
        rw [if_neg hj2] at hcq;have hL:j.val≠n - 1:=fun h=>hfNL (by have:j.val - 3=m - 1:=s34 h;rw [this] at hcq;exact hcq.symm)
        exact f20 hn hi0 hj hj0 hj1 hL
      . rw [if_neg hi0] at hcq
        by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          by_cases hj0:j.val=0;. rw [if_pos hj0] at hcq;exact absurd hcq.symm hγ1_ne_α1
          rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. exact absurd (hi1.trans hj1.symm) hne_v
          rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact absurd hcq.symm hγ1_ne_α1
          exact f21 hn hi1 hj hj0 hj1 hj2
        . rw [if_neg hi1] at hcq
          by_cases hi2:i.val=2
          . rw [if_pos hi2] at hcq
            by_cases hj0:j.val=0;. exact f2s (f20 hn hj0 hi hi0 hi1 (fun h=>Nat.ne_of_lt (Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide:3<7) hn)) (hi2.symm.trans h)))
            rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd hcq hγ1_ne_α1
            rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. exact absurd (hi2.trans hj2.symm) hne_v
            rw [if_neg hj2] at hcq;have h3:j.val≠3:=fun h=>hfN0.2 (by have:j.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
            exact f22 hn hi2 hj hj1 hj2 h3
          . rw [if_neg hi2] at hcq
            by_cases hj0:j.val=0
            . rw [if_pos hj0] at hcq
              have hL:i.val≠n - 1:=fun h=>hfNL (by have:i.val - 3=m - 1:=s34 h;rwa [this] at hcq)
              exact f2s (f20 hn hj0 hi hi0 hi1 hL)
            . rw [if_neg hj0] at hcq
              by_cases hj1:j.val=1;. exact f2s (f21 hn hj1 hi hi0 hi1 hi2)
              rw [if_neg hj1] at hcq;by_cases hj2:j.val=2
              . rw [if_pos hj2] at hcq
                have h3:i.val≠3:=fun h=>hfN0.2 (by have:i.val - 3=0:=s30 h;rwa [this] at hcq)
                exact f2s (f22 hn hj2 hi hi1 hi2 h3)
              . rw [if_neg hj2] at hcq
                have hnt:¬ (i.val - 3+1=j.val - 3\/j.val - 3+1=i.val - 3):=fun hd =>
                  hcat.2.1 (i.val - 3) (j.val - 3) (s3l hi hi0 hi1 hi2) (s3l hj hj0 hj1 hj2) hd hcq
                exact f2c hn hi hj hi0 hi1 hi2 hj0 hj1 hj2 hne_v hnt
    exact nc2 hi hj hds hfr
  ·
    intro i j hds hcq;have hi:=i.isLt;have hj:=j.isLt;rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+2<=j.val/\j.val+3<=i.val+n)\/(j.val+3<=i.val/\i.val+2<=j.val+n):=by
      dsimp only [ceC,spC] at hcq;by_cases hj0:j.val=0
      . rw [if_pos hj0] at hcq
        by_cases hi0:i.val=0;. rw [if_pos hi0] at hcq;exact absurd hcq he0N.1
        rw [if_neg hi0] at hcq;by_cases hi1:i.val=1;. rw [if_pos hi1] at hcq;exact absurd hcq he1N.1
        rw [if_neg hi1] at hcq;by_cases hi2:i.val=2;. rw [if_pos hi2] at hcq;exact absurd hcq.symm hγ1_ne_β1
        rw [if_neg hi2] at hcq;have hL:i.val≠n - 1:=fun h=>heNL (by have:i.val - 3=m - 1:=s34 h;rwa [this] at hcq)
        exact fcj0 hn hi hj0 hi0 hi1 hi2 hL
      . rw [if_neg hj0] at hcq
        by_cases hj1:j.val=1
        . rw [if_pos hj1] at hcq
          by_cases hi0:i.val=0;. rw [if_pos hi0] at hcq;exact absurd hcq hc_e0_ne_α1
          rw [if_neg hi0] at hcq;by_cases hi1:i.val=1;. rw [if_pos hi1] at hcq;exact absurd hcq hc_e1_ne_α1
          rw [if_neg hi1] at hcq;by_cases hi2:i.val=2;. rw [if_pos hi2] at hcq;exact absurd hcq hβ1_ne
          rw [if_neg hi2] at hcq;have h3:i.val≠3:=fun h=>heN0.1 (by have:i.val - 3=0:=s30 h;rwa [this] at hcq)
          exact fcj1 hn hi hj1 hi0 hi1 hi2 h3
        . rw [if_neg hj1] at hcq
          by_cases hj2:j.val=2
          . rw [if_pos hj2] at hcq
            by_cases hi0:i.val=0;. exact Or.inl ⟨by rw [hi0,hj2],by rw [hi0,hj2,Nat.zero_add];exact Nat.le_trans (by decide:5<=7) hn⟩
            rw [if_neg hi0] at hcq;by_cases hi1:i.val=1;. rw [if_pos hi1] at hcq;exact absurd hcq he1N.1
            rw [if_neg hi1] at hcq;by_cases hi2:i.val=2;. rw [if_pos hi2] at hcq;exact absurd hcq.symm hγ1_ne_β1
            rw [if_neg hi2] at hcq;have h3:i.val≠3:=fun h=>heN0.2.2 (by have:i.val - 3=0:=s30 h;rwa [this] at hcq)
            have h4:i.val≠4:=fun h=>heN1.2 (by have:i.val - 3=1:=s31 h;rwa [this] at hcq)
            exact fcj2 hn hi hj2 hi1 hi2 h3 h4
          . rw [if_neg hj2] at hcq
            by_cases hi0:i.val=0
            . rw [if_pos hi0] at hcq
              have h1:j.val≠n - 2:=fun h=>he0N.2.2.2.1 (by have:j.val - 3=m - 2:=s35 h;rwa [this] at hcq)
              have h2:j.val≠n - 1:=fun h=>he0N.2.2.2.2 (by have:j.val - 3=m - 1:=s34 h;rwa [this] at hcq)
              exact fci0 hn hi0 hj hj0 hj1 hj2 h1 h2
            . rw [if_neg hi0] at hcq
              by_cases hi1:i.val=1
              . rw [if_pos hi1] at hcq
                have h2:j.val≠n - 1:=fun h=>he1N.2.2.2.1 (by have:j.val - 3=m - 1:=s34 h;rwa [this] at hcq)
                exact fci1 hn hi1 hj hj0 hj1 hj2 h2
              . rw [if_neg hi1] at hcq
                by_cases hi2:i.val=2
                . rw [if_pos hi2] at hcq
                  have h3:j.val≠3:=fun h=>hfN0.1 (by have:j.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
                  exact fci2 hn hi2 hj hj0 hj1 hj2 h3
                . rw [if_neg hi2] at hcq
                  have hnt:¬ (i.val - 3<=j.val - 3+2/\j.val - 3<=i.val - 3+1):=fun hd =>
                    hcat.2.2 (i.val - 3) (j.val - 3) (s3l hi hi0 hi1 hi2) (s3l hj hj0 hj1 hj2) hd.1 hd.2 hcq
                  exact fcc hn hi hj hi0 hi1 hi2 hj0 hj1 hj2 hnt
    exact ncc hi hj hds hfr
private theorem c4c2_cat {n:ℕ} {hn:7<=n} (I:CLI n hn) (hn0:0<n) (q35:(I.Se' ⟨1,by omega⟩).card=6)
    (hF1E1:I.Sf' ⟨1,by omega⟩⊆I.Se' ⟨1,by omega⟩) (α1 β1:Fin 10):
    ∃ ceT cfT:ℕ->Fin 10,VCC (n - 3) ceT cfT/\
      (∀ k < n - 3,ceT k∈(if k=0 then I.Se' (cSh hn0 3 0) \ {α1,β1} else if k=1 then I.Se' (cSh hn0 3 1) \ {α1,β1} else if k < n - 3 then I.Se' (cSh hn0 3 k) else univ))/\
      (∀ k < n - 3,cfT k∈(if k=0 then I.Sf' (cSh hn0 3 0) \ {α1,β1} else if k < n - 3 then I.Sf' (cSh hn0 3 k) else univ))/\
      4<=((I.Se' ⟨1,by omega⟩ \ {ceT 0,ceT (n - 3 - 1),cfT (n - 3 - 1)})∪(I.Sf' ⟨1,by omega⟩ \ {ceT 0})).card:=by
  let m:=n - 3;let N:=m+2;have hN:3<=N:=by omega
  let SeT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Se' (cSh hn0 3 0) \ {α1,β1}
    else if k=1 then I.Se' (cSh hn0 3 1) \ {α1,β1}
    else if k < m then I.Se' (cSh hn0 3 k)
    else univ
  let SfT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Sf' (cSh hn0 3 0) \ {α1,β1}
    else if k < m then I.Sf' (cSh hn0 3 k)
    else univ
  have q182:4<=(SeT 0).card:=by
    dsimp only [SeT];rw [if_pos rfl];have:=I.hSeC (cSh hn0 3 0);have:=cSg (I.Se' (cSh hn0 3 0)) {α1,β1};have:=cP2 α1 β1;omega
  obtain ⟨ce1,cf1,ce2,cf2,hcat1,hce1_m,hcf1_m,hcat2,hce2_m,hcf2_m,q85⟩ :=
    c2p hN SeT SfT
      (by omega)
      (by dsimp only [SeT];rw [if_neg (by omega),if_pos rfl]
          have:=I.hSeC (cSh hn0 3 1);have:=cSg (I.Se' (cSh hn0 3 1)) {α1,β1}
          have:=cP2 α1 β1;omega)
      (by intro k hk2 hkN;dsimp only [SeT];rw [if_neg (by omega),if_neg (by omega)];split_ifs
          . exact (I.hSeC _).trans' (by omega)
          . simp)
      (by dsimp only [SfT];rw [if_pos rfl]
          have:=I.hSfC (cSh hn0 3 0);have:=cSg (I.Sf' (cSh hn0 3 0)) {α1,β1}
          have:=cP2 α1 β1;omega)
      (by intro k hk1 hkN;dsimp only [SfT];rw [if_neg (by omega)];split_ifs
          . exact I.hSfC _
          . simp)
      (q182.trans' (by omega) |>.trans (card_le_card subset_union_left))
      m (by omega) (by omega)
  obtain ⟨ceT,cfT,hcat,hce_m,hcf_m,q183⟩ :
      ∃ ceT cfT:ℕ->Fin 10,
        VCC m ceT cfT /\
        (∀ k < m,ceT k∈SeT k)/\(∀ k < m,cfT k∈SfT k) /\
        4<=((I.Se' ⟨1,by omega⟩ \ {ceT 0,ceT (m - 1),cfT (m - 1)}) ∪
             (I.Sf' ⟨1,by omega⟩ \ {ceT 0})).card:=by
    by_cases hSf5:5<=(I.Sf' ⟨1,by omega⟩).card
    . refine ⟨ce1,cf1,hcat1,hce1_m,hcf1_m,?_⟩
      have h1:4<=(I.Sf' ⟨1,by omega⟩ \ {ce1 0}).card:=by
        have:=cSg (I.Sf' ⟨1,by omega⟩) {ce1 0};rw [card_singleton] at this;omega
      exact h1.trans (card_le_card subset_union_right)
    . have hSf4:(I.Sf' ⟨1,by omega⟩).card=4:=by have:=I.hSfC ⟨1,by omega⟩;omega
      have q86:(I.Se' ⟨1,by omega⟩ \ I.Sf' ⟨1,by omega⟩).card=2:=by
        rw [card_sdiff,inter_eq_left.mpr hF1E1,q35,hSf4]
      have hgood:∀ (c0 cL fL:Fin 10),
          ({cL,fL}:Finset (Fin 10))≠I.Se' ⟨1,by omega⟩ \ I.Sf' ⟨1,by omega⟩ ->
          4<=((I.Se' ⟨1,by omega⟩ \ {c0,cL,fL})∪(I.Sf' ⟨1,by omega⟩ \ {c0})).card:=by
        intro c0 cL fL hneq;have hex_z:∃ z∈I.Se' ⟨1,by omega⟩ \ I.Sf' ⟨1,by omega⟩,z∉({cL,fL}:Finset (Fin 10)):=by
          by_contra hall;push Not at hall
          have hsub:I.Se' ⟨1,by omega⟩ \ I.Sf' ⟨1,by omega⟩⊆{cL,fL}:=hall
          have heq:=eq_of_subset_of_card_le hsub (by rw [q86];exact cP2 cL fL)
          exact hneq heq.symm
        obtain ⟨z,hz,hz_not⟩:=hex_z;rcases mem_sdiff.mp hz with ⟨hz_Se,q45⟩;by_cases hzc0:z=c0
        . have hsub:I.Sf' ⟨1,by omega⟩⊆I.Sf' ⟨1,by omega⟩ \ {c0}:=fun x hx =>
            mem_sdiff.mpr ⟨hx,by simp;intro h;exact q45 (hzc0▸h▸hx)⟩
          have h1:4<=(I.Sf' ⟨1,by omega⟩ \ {c0}).card:=by
            rw [←hSf4];exact card_le_card hsub
          exact h1.trans (card_le_card subset_union_right)
        . have hz_in:z∈I.Se' ⟨1,by omega⟩ \ {c0,cL,fL}:=by
            refine mem_sdiff.mpr ⟨hz_Se,?_⟩
            simp only [mem_insert,mem_singleton,not_or] at hz_not ⊢;exact ⟨hzc0,hz_not.1,hz_not.2⟩
          have q184:z∉I.Sf' ⟨1,by omega⟩ \ {c0}:=fun h=>q45 (mem_sdiff.mp h).1
          have hsub:insert z (I.Sf' ⟨1,by omega⟩ \ {c0}) ⊆
              (I.Se' ⟨1,by omega⟩ \ {c0,cL,fL})∪(I.Sf' ⟨1,by omega⟩ \ {c0}) :=
            insert_subset_iff.mpr ⟨mem_union_left _ hz_in,subset_union_right⟩
          have hcard_R:3<=(I.Sf' ⟨1,by omega⟩ \ {c0}).card:=by
            have:=cSg (I.Sf' ⟨1,by omega⟩) {c0};rw [card_singleton] at this;omega
          have h1:=card_le_card hsub;rw [card_insert_of_notMem q184] at h1;omega
      by_cases h1eq:({ce1 (m - 1),cf1 (m - 1)}:Finset (Fin 10))=I.Se' ⟨1,by omega⟩ \ I.Sf' ⟨1,by omega⟩
      . exact ⟨ce2,cf2,hcat2,hce2_m,hcf2_m,hgood (ce2 0) (ce2 (m - 1)) (cf2 (m - 1)) (fun h2=>q85 (h1eq.trans h2.symm))⟩
      . exact ⟨ce1,cf1,hcat1,hce1_m,hcf1_m,hgood (ce1 0) (ce1 (m - 1)) (cf1 (m - 1)) h1eq⟩
  exact ⟨ceT,cfT,hcat,hce_m,hcf_m,q183⟩
private theorem c4c2 {n:ℕ} {hn:7<=n} (I:CLI n hn)
    (h01:Disjoint (I.A ⟨0,by omega⟩) (I.A ⟨1,by omega⟩))
    (h0f1:Disjoint (I.A ⟨0,by omega⟩) (I.Sf' ⟨1,by omega⟩))
    (hb2:(I.A ⟨0,by omega⟩∩I.Sf' ⟨2,by omega⟩).Nonempty) :
    ∃ ceC spC:Fin n->Fin 10,VCy hn I.Se' I.Sf' ceC spC:=by
  have hn0:0<n:=by omega
  have hnE0:∀ x∈I.A ⟨0,by omega⟩,x∉I.Se' ⟨0,by omega⟩:=fun x hx=>by
    rw [I.hSeE];simp [hx]
  have hnE1:∀ x∈I.A ⟨0,by omega⟩,x∉I.Se' ⟨1,by omega⟩:=fun x hx=>by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];simp [hx]
  have hnE11:∀ x∈I.A ⟨1,by omega⟩,x∉I.Se' ⟨1,by omega⟩:=fun x hx=>by
    rw [I.hSeE];simp [hx]
  have hmE2:∀ x∈I.A ⟨0,by omega⟩,x∈I.Se' ⟨2,by omega⟩:=fun x hx=>by
    have hp:cPr hn0 ⟨2,by omega⟩=⟨1,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [disjoint_left.mp h01 hx,disjoint_left.mp I.hA02 hx]⟩
  have hnF0:∀ x∈I.A ⟨0,by omega⟩,x∉I.Sf' ⟨0,by omega⟩:=fun x hx =>
    disjoint_left.mp (I.q0' ⟨0,by omega⟩) hx
  have q35:(I.Se' ⟨1,by omega⟩).card=6:=by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp,card_sdiff,inter_univ,card_univ,Fintype.card_fin,
        card_union_of_disjoint h01,I.hAC,I.hAC]
  have hoff3:∀ i:Fin n,3<=i.val->cOf 3 i=i.val - 3:=fun i hi=>by
    dsimp [cOf];have hlt:=i.isLt;have:i.val+n - 3=(i.val - 3)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨α1,hα1⟩:=hb2;have hα1_A0:α1∈I.A ⟨0,by omega⟩:=(mem_inter.mp hα1).1
  have hα1_Sf2:α1∈I.Sf' ⟨2,by omega⟩:=(mem_inter.mp hα1).2
  obtain ⟨β1,hβ1_ne,hA0_eq⟩:=exO2 (I.hAC ⟨0,by omega⟩) hα1_A0
  have hβ1_A0:β1∈I.A ⟨0,by omega⟩:=by rw [hA0_eq];simp
  have hβ1_Se2:β1∈I.Se' ⟨2,by omega⟩:=hmE2 β1 hβ1_A0
  have hF1E1:I.Sf' ⟨1,by omega⟩⊆I.Se' ⟨1,by omega⟩:=by
    intro x hx;have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [disjoint_right.mp h0f1 hx,disjoint_right.mp (I.q0' ⟨1,by omega⟩) hx]⟩
  let m:=n - 3
  obtain ⟨ceT,cfT,hcat,hce_m,hcf_m,q183⟩:=c4c2_cat I hn0 q35 hF1E1 α1 β1
  let R_e0:=I.Se' ⟨0,by omega⟩ \ {ceT (m - 2),ceT (m - 1),cfT (m - 2),cfT (m - 1)}
  let R_f0:=I.Sf' ⟨0,by omega⟩ \ {ceT (m - 1),cfT (m - 1)}
  let R_e1:=I.Se' ⟨1,by omega⟩ \ {ceT 0,ceT (m - 1),cfT (m - 1)}
  let R_f1:=I.Sf' ⟨1,by omega⟩ \ {ceT 0}
  obtain ⟨c_e0,he0R,c_f0,hf0R,c_e1,he1R,c_f1,hf1R,
          he0f0,he0e1,he0f1,hf0e1,hf0f1,he1f1⟩ :=
    sdr4 (R0:=R_e0) (R1:=R_f0) (R2:=R_e1) (R3:=R_f1)
      (by dsimp only [R_e0];have:=I.hSeC ⟨0,by omega⟩;have:=cSg (I.Se' ⟨0,by omega⟩) {ceT (m - 2),ceT (m - 1),cfT (m - 2),cfT (m - 1)}
          have:=cQ4 (ceT (m - 2)) (ceT (m - 1)) (cfT (m - 2)) (cfT (m - 1));omega)
      (by dsimp only [R_f0];have:=I.hSfC ⟨0,by omega⟩;have:=cSg (I.Sf' ⟨0,by omega⟩) {ceT (m - 1),cfT (m - 1)}
          have:=cP2 (ceT (m - 1)) (cfT (m - 1));omega)
      (by dsimp only [R_e1];have:=cSg (I.Se' ⟨1,by omega⟩) {ceT 0,ceT (m - 1),cfT (m - 1)}
          have:=cT3 (ceT 0) (ceT (m - 1)) (cfT (m - 1));omega)
      (by dsimp only [R_f1];have:=I.hSfC ⟨1,by omega⟩;have:=cSg (I.Sf' ⟨1,by omega⟩) {ceT 0}
          rw [card_singleton] at this;omega)
      q183
  rcases mem_sdiff.mp he0R with ⟨he0S,he0N⟩;rcases mem_sdiff.mp hf0R with ⟨hf0S,hf0N⟩;rcases mem_sdiff.mp he1R with ⟨he1S,he1N⟩;rcases mem_sdiff.mp hf1R with ⟨hf1S,hf1N⟩;simp only [mem_insert,mem_singleton,not_or] at he0N hf0N he1N hf1N;have heN0:ceT 0∉({α1,β1}:Finset (Fin 10)):=by
    have hm0:=hce_m 0 (by omega);rw [if_pos rfl] at hm0;exact (mem_sdiff.mp hm0).2
  have heN1:ceT 1∉({α1,β1}:Finset (Fin 10)):=by
    have hm1:=hce_m 1 (by omega);rw [if_neg (by omega),if_pos rfl] at hm1;exact (mem_sdiff.mp hm1).2
  have hfN0:cfT 0∉({α1,β1}:Finset (Fin 10)):=by
    have hm0:=hcf_m 0 (by omega);rw [if_pos rfl] at hm0;exact (mem_sdiff.mp hm0).2
  simp only [mem_insert,mem_singleton,not_or] at heN0 heN1 hfN0;have hc_e0_ne_β1:c_e0≠β1:=fun h=>hnE0 β1 hβ1_A0 (h▸he0S)
  have hc_f0_ne_β1:c_f0≠β1:=fun h=>hnF0 β1 hβ1_A0 (h▸hf0S)
  have hc_e1_ne_α1:c_e1≠α1:=fun h=>hnE1 α1 hα1_A0 (h▸he1S)
  have hc_e1_ne_β1:c_e1≠β1:=fun h=>hnE1 β1 hβ1_A0 (h▸he1S)
  have hc_f1_ne_α1:c_f1≠α1:=fun h=>disjoint_left.mp h0f1 hα1_A0 (h▸hf1S)
  have hc_f1_ne_β1:c_f1≠β1:=fun h=>disjoint_left.mp h0f1 hβ1_A0 (h▸hf1S)
  let ceC:Fin n->Fin 10:=fun i =>
    if i.val=0 then c_e0 else if i.val=1 then c_e1 else if i.val=2 then β1
    else ceT (i.val - 3)
  let spC:Fin n->Fin 10:=fun i =>
    if i.val=0 then c_f0 else if i.val=1 then c_f1 else if i.val=2 then α1
    else cfT (i.val - 3)
  refine ⟨ceC,spC,?_,?_,?_,?_,?_⟩
  . intro i;have hi:=i.isLt;dsimp only [ceC]
    by_cases h0:i.val=0;. rw [if_pos h0];exact (Fin.ext h0:i=⟨0,by omega⟩)▸he0S
    rw [if_neg h0];by_cases h1:i.val=1;. rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸he1S
    rw [if_neg h1];by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸hβ1_Se2
    rw [if_neg h2];have hm':=hce_m (i.val - 3) (s3l hi h0 h1 h2);have hsh:cSh hn0 3 (i.val - 3)=i:=by rw [←hoff3 i (g3n h0 h1 h2),cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i]
    split_ifs at hm' with hk0 hk1 hkm
    . rw [(congrArg (cSh hn0 3) hk0.symm).trans hsh] at hm';exact (mem_sdiff.mp hm').1
    . rw [(congrArg (cSh hn0 3) hk1.symm).trans hsh] at hm';exact (mem_sdiff.mp hm').1
    . rwa [hsh] at hm'
    . exact absurd (s3l hi h0 h1 h2) hkm
  . intro i;have hi:=i.isLt;dsimp only [spC]
    by_cases h0:i.val=0;. rw [if_pos h0];exact (Fin.ext h0:i=⟨0,by omega⟩)▸hf0S
    rw [if_neg h0];by_cases h1:i.val=1;. rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸hf1S
    rw [if_neg h1];by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸hα1_Sf2
    rw [if_neg h2];have hm':=hcf_m (i.val - 3) (s3l hi h0 h1 h2);have hsh:cSh hn0 3 (i.val - 3)=i:=by rw [←hoff3 i (g3n h0 h1 h2),cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i]
    split_ifs at hm' with hk0 hkm
    . rw [(congrArg (cSh hn0 3) hk0.symm).trans hsh] at hm';exact (mem_sdiff.mp hm').1
    . rwa [hsh] at hm'
    . exact absurd (s3l hi h0 h1 h2) hkm
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+3<=j.val/\j.val+3<=i.val+n)\/(j.val+3<=i.val/\i.val+3<=j.val+n):=by
      dsimp only [ceC] at hcq;by_cases hi0:i.val=0
      . rw [if_pos hi0] at hcq
        by_cases hj0:j.val=0;. exact absurd (hi0.trans hj0.symm) hne_v
        rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd hcq he0e1
        rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact absurd hcq hc_e0_ne_β1
        rw [if_neg hj2] at hcq;have h1:j.val≠n - 2:=fun h=>he0N.1 (by have:j.val - 3=m - 2:=s35 h;rwa [this] at hcq)
        have h2:j.val≠n - 1:=fun h=>he0N.2.1 (by have:j.val - 3=m - 1:=s34 h;rwa [this] at hcq)
        exact f30 hn hi0 hj hj0 hj1 hj2 h1 h2
      . rw [if_neg hi0] at hcq
        by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          by_cases hj0:j.val=0;. rw [if_pos hj0] at hcq;exact absurd hcq.symm he0e1
          rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. exact absurd (hi1.trans hj1.symm) hne_v
          rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact absurd hcq hc_e1_ne_β1
          rw [if_neg hj2] at hcq;have h1:j.val≠3:=fun h=>he1N.1 (by have:j.val - 3=0:=s30 h;rwa [this] at hcq)
          have h2:j.val≠n - 1:=fun h=>he1N.2.1 (by have:j.val - 3=m - 1:=s34 h;rwa [this] at hcq)
          exact f31 hn hi1 hj hj0 hj1 hj2 h1 h2
        . rw [if_neg hi1] at hcq
          by_cases hi2:i.val=2
          . rw [if_pos hi2] at hcq
            by_cases hj0:j.val=0;. rw [if_pos hj0] at hcq;exact absurd hcq.symm hc_e0_ne_β1
            rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd hcq.symm hc_e1_ne_β1
            rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. exact absurd (hi2.trans hj2.symm) hne_v
            rw [if_neg hj2] at hcq;have h1:j.val≠3:=fun h=>heN0.2 (by have:j.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
            have h2:j.val≠4:=fun h=>heN1.2 (by have:j.val - 3=1:=s31 h;rw [this] at hcq;exact hcq.symm)
            exact f32 hn hi2 hj hj0 hj1 hj2 h1 h2
          . rw [if_neg hi2] at hcq
            by_cases hj0:j.val=0
            . rw [if_pos hj0] at hcq
              have h1:i.val≠n - 2:=fun h=>he0N.1 (by have:i.val - 3=m - 2:=s35 h;rw [this] at hcq;exact hcq.symm)
              have h2:i.val≠n - 1:=fun h=>he0N.2.1 (by have:i.val - 3=m - 1:=s34 h;rw [this] at hcq;exact hcq.symm)
              exact f3s (f30 hn hj0 hi hi0 hi1 hi2 h1 h2)
            . rw [if_neg hj0] at hcq
              by_cases hj1:j.val=1
              . rw [if_pos hj1] at hcq
                have h1:i.val≠3:=fun h=>he1N.1 (by have:i.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
                have h2:i.val≠n - 1:=fun h=>he1N.2.1 (by have:i.val - 3=m - 1:=s34 h;rw [this] at hcq;exact hcq.symm)
                exact f3s (f31 hn hj1 hi hi0 hi1 hi2 h1 h2)
              . rw [if_neg hj1] at hcq
                by_cases hj2:j.val=2
                . rw [if_pos hj2] at hcq
                  have h1:i.val≠3:=fun h=>heN0.2 (by have:i.val - 3=0:=s30 h;rwa [this] at hcq)
                  have h2:i.val≠4:=fun h=>heN1.2 (by have:i.val - 3=1:=s31 h;rwa [this] at hcq)
                  exact f3s (f32 hn hj2 hi hi0 hi1 hi2 h1 h2)
                . rw [if_neg hj2] at hcq
                  have hnt:¬ (i.val - 3<=j.val - 3+2/\j.val - 3<=i.val - 3+2):=fun hd =>
                    hcat.1 (i.val - 3) (j.val - 3) (s3l hi hi0 hi1 hi2) (s3l hj hj0 hj1 hj2) (fun he=>hne_v (s3i (g3n hi0 hi1 hi2) (g3n hj0 hj1 hj2) he)) hd.1 hd.2 hcq
                  exact f3c hn hi hj hi0 hi1 hi2 hj0 hj1 hj2 hnt
    exact nc3 hi hj hds hfr
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+2<=j.val/\j.val+2<=i.val+n)\/(j.val+2<=i.val/\i.val+2<=j.val+n):=by
      dsimp only [spC] at hcq;by_cases hi0:i.val=0
      . rw [if_pos hi0] at hcq
        by_cases hj0:j.val=0;. exact absurd (hi0.trans hj0.symm) hne_v
        rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd hcq hf0f1
        rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. exact f20 hn hi0 hj hj0 hj1 (fun h=>Nat.ne_of_lt (Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide:3<7) hn)) (hj2.symm.trans h))
        rw [if_neg hj2] at hcq;have hL:j.val≠n - 1:=fun h=>hf0N.2 (by have:j.val - 3=m - 1:=s34 h;rwa [this] at hcq)
        exact f20 hn hi0 hj hj0 hj1 hL
      . rw [if_neg hi0] at hcq
        by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          by_cases hj0:j.val=0;. rw [if_pos hj0] at hcq;exact absurd hcq.symm hf0f1
          rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. exact absurd (hi1.trans hj1.symm) hne_v
          rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact absurd hcq hc_f1_ne_α1
          exact f21 hn hi1 hj hj0 hj1 hj2
        . rw [if_neg hi1] at hcq
          by_cases hi2:i.val=2
          . rw [if_pos hi2] at hcq
            by_cases hj0:j.val=0;. exact f2s (f20 hn hj0 hi hi0 hi1 (fun h=>Nat.ne_of_lt (Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (by decide:3<7) hn)) (hi2.symm.trans h)))
            rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd hcq.symm hc_f1_ne_α1
            rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. exact absurd (hi2.trans hj2.symm) hne_v
            rw [if_neg hj2] at hcq;have h3:j.val≠3:=fun h=>hfN0.1 (by have:j.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
            exact f22 hn hi2 hj hj1 hj2 h3
          . rw [if_neg hi2] at hcq
            by_cases hj0:j.val=0
            . rw [if_pos hj0] at hcq
              have hL:i.val≠n - 1:=fun h=>hf0N.2 (by have:i.val - 3=m - 1:=s34 h;rw [this] at hcq;exact hcq.symm)
              exact f2s (f20 hn hj0 hi hi0 hi1 hL)
            . rw [if_neg hj0] at hcq
              by_cases hj1:j.val=1;. exact f2s (f21 hn hj1 hi hi0 hi1 hi2)
              rw [if_neg hj1] at hcq;by_cases hj2:j.val=2
              . rw [if_pos hj2] at hcq
                have h3:i.val≠3:=fun h=>hfN0.1 (by have:i.val - 3=0:=s30 h;rwa [this] at hcq)
                exact f2s (f22 hn hj2 hi hi1 hi2 h3)
              . rw [if_neg hj2] at hcq
                have hnt:¬ (i.val - 3+1=j.val - 3\/j.val - 3+1=i.val - 3):=fun hd =>
                  hcat.2.1 (i.val - 3) (j.val - 3) (s3l hi hi0 hi1 hi2) (s3l hj hj0 hj1 hj2) hd hcq
                exact f2c hn hi hj hi0 hi1 hi2 hj0 hj1 hj2 hne_v hnt
    exact nc2 hi hj hds hfr
  ·
    intro i j hds hcq;have hi:=i.isLt;have hj:=j.isLt;rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+2<=j.val/\j.val+3<=i.val+n)\/(j.val+3<=i.val/\i.val+2<=j.val+n):=by
      dsimp only [ceC,spC] at hcq;by_cases hj0:j.val=0
      . rw [if_pos hj0] at hcq
        by_cases hi0:i.val=0;. rw [if_pos hi0] at hcq;exact absurd hcq he0f0
        rw [if_neg hi0] at hcq;by_cases hi1:i.val=1;. rw [if_pos hi1] at hcq;exact absurd hcq.symm hf0e1
        rw [if_neg hi1] at hcq;by_cases hi2:i.val=2;. rw [if_pos hi2] at hcq;exact absurd hcq.symm hc_f0_ne_β1
        rw [if_neg hi2] at hcq;have hL:i.val≠n - 1:=fun h=>hf0N.1 (by have:i.val - 3=m - 1:=s34 h;rw [this] at hcq;exact hcq.symm)
        exact fcj0 hn hi hj0 hi0 hi1 hi2 hL
      . rw [if_neg hj0] at hcq
        by_cases hj1:j.val=1
        . rw [if_pos hj1] at hcq
          by_cases hi0:i.val=0;. rw [if_pos hi0] at hcq;exact absurd hcq he0f1
          rw [if_neg hi0] at hcq;by_cases hi1:i.val=1;. rw [if_pos hi1] at hcq;exact absurd hcq he1f1
          rw [if_neg hi1] at hcq;by_cases hi2:i.val=2;. rw [if_pos hi2] at hcq;exact absurd hcq.symm hc_f1_ne_β1
          rw [if_neg hi2] at hcq;have h3:i.val≠3:=fun h=>hf1N (by have:i.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
          exact fcj1 hn hi hj1 hi0 hi1 hi2 h3
        . rw [if_neg hj1] at hcq
          by_cases hj2:j.val=2
          . rw [if_pos hj2] at hcq
            by_cases hi0:i.val=0;. exact Or.inl ⟨by rw [hi0,hj2],by rw [hi0,hj2,Nat.zero_add];exact Nat.le_trans (by decide:5<=7) hn⟩
            rw [if_neg hi0] at hcq;by_cases hi1:i.val=1;. rw [if_pos hi1] at hcq;exact absurd hcq hc_e1_ne_α1
            rw [if_neg hi1] at hcq;by_cases hi2:i.val=2;. rw [if_pos hi2] at hcq;exact absurd hcq hβ1_ne
            rw [if_neg hi2] at hcq;have h3:i.val≠3:=fun h=>heN0.1 (by have:i.val - 3=0:=s30 h;rwa [this] at hcq)
            have h4:i.val≠4:=fun h=>heN1.1 (by have:i.val - 3=1:=s31 h;rwa [this] at hcq)
            exact fcj2 hn hi hj2 hi1 hi2 h3 h4
          . rw [if_neg hj2] at hcq
            by_cases hi0:i.val=0
            . rw [if_pos hi0] at hcq
              have h1:j.val≠n - 2:=fun h=>he0N.2.2.1 (by have:j.val - 3=m - 2:=s35 h;rwa [this] at hcq)
              have h2:j.val≠n - 1:=fun h=>he0N.2.2.2 (by have:j.val - 3=m - 1:=s34 h;rwa [this] at hcq)
              exact fci0 hn hi0 hj hj0 hj1 hj2 h1 h2
            . rw [if_neg hi0] at hcq
              by_cases hi1:i.val=1
              . rw [if_pos hi1] at hcq
                have h2:j.val≠n - 1:=fun h=>he1N.2.2 (by have:j.val - 3=m - 1:=s34 h;rwa [this] at hcq)
                exact fci1 hn hi1 hj hj0 hj1 hj2 h2
              . rw [if_neg hi1] at hcq
                by_cases hi2:i.val=2
                . rw [if_pos hi2] at hcq
                  have h3:j.val≠3:=fun h=>hfN0.2 (by have:j.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
                  exact fci2 hn hi2 hj hj0 hj1 hj2 h3
                . rw [if_neg hi2] at hcq
                  have hnt:¬ (i.val - 3<=j.val - 3+2/\j.val - 3<=i.val - 3+1):=fun hd =>
                    hcat.2.2 (i.val - 3) (j.val - 3) (s3l hi hi0 hi1 hi2) (s3l hj hj0 hj1 hj2) hd.1 hd.2 hcq
                  exact fcc hn hi hj hi0 hi1 hi2 hj0 hj1 hj2 hnt
    exact ncc hi hj hds hfr
private theorem c4c3 {n:ℕ} {hn:7<=n} (I:CLI n hn)
    (hb3:I.A ⟨1,by omega⟩=I.A ⟨2,by omega⟩) :
    ∃ ceC spC:Fin n->Fin 10,VCy hn I.Se' I.Sf' ceC spC:=by
  have hn0:0<n:=by omega
  have hoff3:∀ i:Fin n,3<=i.val->cOf 3 i=i.val - 3:=fun i hi=>by
    dsimp [cOf];have hlt:=i.isLt;have:i.val+n - 3=(i.val - 3)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have hSe2_8:(I.Se' ⟨2,by omega⟩).card=8:=by
    have hp:cPr hn0 ⟨2,by omega⟩=⟨1,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp,hb3,union_idempotent,
        card_sdiff,inter_univ,card_univ,Fintype.card_fin,I.hAC]
  let α:=I.γ1;have hα_f0:α∈I.Sf' ⟨0,by omega⟩:=(mem_inter.mp I.hg1m).1
  have hα_f2:α∈I.Sf' ⟨2,by omega⟩:=(mem_inter.mp I.hg1m).2
  let Se'':Fin n->Finset (Fin 10):=fun i =>
    if i.val<=4\/i.val=n - 1 then (I.Se' i).erase α else I.Se' i
  let Sf'':Fin n->Finset (Fin 10):=fun i =>
    if i.val=1\/i.val=3\/i.val=n - 1 then (I.Sf' i).erase α else I.Sf' i
  have hSf''1:3<=(Sf'' ⟨1,by omega⟩).card:=by
    dsimp only [Sf''];rw [if_pos (Or.inl rfl)];have:=I.hSfC ⟨1,by omega⟩;have:=cEg (I.Sf' ⟨1,by omega⟩) α;omega
  obtain ⟨P2,hP2_sub,q79⟩:=exists_subset_card_eq hSf''1;let m:=n - 3;have hm:3<=m:=by omega
  let SeT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then Se'' (cSh hn0 3 0) \ P2 else Se'' (cSh hn0 3 k)
  let SfT:ℕ->Finset (Fin 10):=fun k=>Sf'' (cSh hn0 3 k)
  have hshift3:∀ k,k < m->(cSh hn0 3 k).val=k+3:=fun k hk=>by dsimp [cSh];rw [Nat.add_comm];exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨ceT,cfT,hcat,hce_m,hcf_m⟩:=c5b hm SeT SfT
    (by dsimp only [SeT];rw [if_pos rfl]
        have h3:(cSh hn0 3 0).val=3:=hshift3 0 (by omega)
        have:5<=(Se'' (cSh hn0 3 0)).card:=by
          dsimp only [Se''];rw [if_pos (Or.inl (by omega))]
          have:=I.hSeC (cSh hn0 3 0);have:=cEg (I.Se' (cSh hn0 3 0)) α;omega
        have:=cSg (Se'' (cSh hn0 3 0)) P2;omega)
    (by dsimp only [SeT];rw [if_neg (by omega)]
        have h4:(cSh hn0 3 1).val=4:=hshift3 1 (by omega)
        dsimp only [Se''];rw [if_pos (Or.inl (by omega))]
        have:=I.hSeC (cSh hn0 3 1);have:=cEg (I.Se' (cSh hn0 3 1)) α;omega)
    (by intro k hk2 hkm;dsimp only [SeT];rw [if_neg (by omega)];dsimp only [Se''];split_ifs
        . have:=I.hSeC (cSh hn0 3 k);have:=cEg (I.Se' (cSh hn0 3 k)) α;omega
        . exact (I.hSeC _).trans' (by omega))
    (by dsimp only [SfT,Sf''];have h3:(cSh hn0 3 0).val=3:=hshift3 0 (by omega)
        rw [if_pos (Or.inr (Or.inl h3))];have:=I.hSfC (cSh hn0 3 0);have:=cEg (I.Sf' (cSh hn0 3 0)) α;omega)
    (by intro k hk1 hkm;dsimp only [SfT,Sf''];have hk:(cSh hn0 3 k).val=k+3:=hshift3 k (by omega)
        rw [if_neg (by omega)];exact I.hSfC _)
    (by dsimp only [SfT,Sf''];split_ifs
        . have:=I.hSfC (cSh hn0 3 (m - 1));have:=cEg (I.Sf' (cSh hn0 3 (m - 1))) α;omega
        . have:=I.hSfC (cSh hn0 3 (m - 1));omega)
    (by have hsf0:3<=(SfT 0).card:=by
          dsimp only [SfT,Sf''];have h3:(cSh hn0 3 0).val=3:=hshift3 0 (by omega)
          rw [if_pos (Or.inr (Or.inl h3))];have:=I.hSfC (cSh hn0 3 0);have:=cEg (I.Sf' (cSh hn0 3 0)) α;omega
        exact hsf0.trans (card_le_card subset_union_right))
  have hSe''0:5<=(Se'' ⟨0,by omega⟩).card:=by
    dsimp only [Se''];rw [if_pos (Or.inl (by decide))]
    have:=I.hSeC ⟨0,by omega⟩;have:=cEg (I.Se' ⟨0,by omega⟩) α;omega
  obtain ⟨c_e0,hc_e0_m,hc_e0_f⟩:=exSd (s:=Se'' ⟨0,by omega⟩)
    (t:={ceT (m - 2),ceT (m - 1),cfT (m - 2),cfT (m - 1)})
    (by have:=cQ4 (ceT (m - 2)) (ceT (m - 1)) (cfT (m - 2)) (cfT (m - 1));omega)
  have hSe''1:5<=(Se'' ⟨1,by omega⟩).card:=by
    dsimp only [Se''];rw [if_pos (Or.inl (by decide))]
    have:=I.hSeC ⟨1,by omega⟩;have:=cEg (I.Se' ⟨1,by omega⟩) α;omega
  obtain ⟨c_e1,hc_e1_m,hc_e1_f⟩:=exSd (s:=Se'' ⟨1,by omega⟩)
    (t:={ceT 0,ceT (m - 1),cfT (m - 1),c_e0})
    (by have:=cQ4 (ceT 0) (ceT (m - 1)) (cfT (m - 1)) c_e0;omega)
  obtain ⟨c_f1,q48,hc_f1_f⟩:=exSd (s:=P2) (t:={c_e0,c_e1})
    (by have:=cP2 c_e0 c_e1;omega)
  have hc_f1_m:c_f1∈Sf'' ⟨1,by omega⟩:=hP2_sub q48
  have hf1c0:c_f1≠ceT 0:=fun h=>by
    have hm0:=hce_m 0 (by omega);dsimp only [SeT] at hm0;rw [if_pos rfl] at hm0
    exact (mem_sdiff.mp hm0).2 (h▸q48)
  have hSe''2:7<=(Se'' ⟨2,by omega⟩).card:=by
    dsimp only [Se''];rw [if_pos (Or.inl (by decide))]
    have:=cEg (I.Se' ⟨2,by omega⟩) α;omega
  obtain ⟨c_e2,hc_e2_m,hc_e2_f⟩:=exSd (s:=Se'' ⟨2,by omega⟩)
    (t:={ceT 0,ceT 1,cfT 0,c_e0,c_e1,c_f1})
    (by have:=cS6 (ceT 0) (ceT 1) (cfT 0) c_e0 c_e1 c_f1;omega)
  let ceC:Fin n->Fin 10:=fun i =>
    if i.val=0 then c_e0 else if i.val=1 then c_e1 else if i.val=2 then c_e2
    else ceT (cOf 3 i)
  let spC:Fin n->Fin 10:=fun i =>
    if i.val=0 then α else if i.val=1 then c_f1 else if i.val=2 then α
    else cfT (cOf 3 i)
  have q14'':∀ i:Fin n,ceC i∈Se'' i:=by
    intro i;have hlt:=i.isLt;dsimp only [ceC];by_cases h0:i.val=0;. rw [if_pos h0];exact (Fin.ext h0:i=⟨0,by omega⟩)▸hc_e0_m
    rw [if_neg h0];by_cases h1:i.val=1;. rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸hc_e1_m
    rw [if_neg h1];by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸hc_e2_m
    rw [if_neg h2];have ho:cOf 3 i=i.val - 3:=hoff3 i (g3n h0 h1 h2);have hm_mem:=hce_m (cOf 3 i) (by omega);dsimp only [SeT] at hm_mem
    split_ifs at hm_mem with hk0
    . rw [(congrArg (cSh hn0 3) hk0.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm_mem;exact (mem_sdiff.mp hm_mem).1
    . rwa [cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i] at hm_mem
  have q49'':∀ i:Fin n,i.val≠0->i.val≠2->spC i∈Sf'' i:=by
    intro i h0 h2;have hlt:=i.isLt;dsimp only [spC];rw [if_neg h0];by_cases h1:i.val=1;. rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸hc_f1_m
    rw [if_neg h1,if_neg h2];have ho:cOf 3 i=i.val - 3:=hoff3 i (g3n h0 h1 h2);have hm_mem:=hcf_m (cOf 3 i) (by omega);dsimp only [SfT] at hm_mem
    rwa [cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i] at hm_mem
  have heNa:∀ i:Fin n,i.val<=4\/i.val=n - 1->ceC i≠α:=fun i hi=>by
    have hm:=q14'' i;dsimp only [Se''] at hm;rw [if_pos hi] at hm;exact (mem_erase.mp hm).1
  have hsNa:∀ i:Fin n,i.val=1\/i.val=3\/i.val=n - 1->spC i≠α:=fun i hi=>by
    have hm:=q49'' i (by omega) (by omega);dsimp only [Sf''] at hm;rw [if_pos hi] at hm
    exact (mem_erase.mp hm).1
  refine ⟨ceC,spC,?_,?_,?_,?_,?_⟩
  . intro i;have hm:=q14'' i;dsimp only [Se''] at hm;split_ifs at hm
    . exact erase_subset _ _ hm
    . exact hm
  . intro i
    by_cases h0:i.val=0;. dsimp [spC];rw [if_pos h0];exact (Fin.ext h0:i=⟨0,by omega⟩)▸hα_f0
    by_cases h2:i.val=2
    . dsimp [spC];rw [if_neg h0,if_neg (by omega),if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸hα_f2
    have hm:=q49'' i h0 h2;dsimp only [Sf''] at hm;split_ifs at hm
    . exact erase_subset _ _ hm
    . exact hm
  . intro i j hne hds hcq
    have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+3<=j.val/\j.val+3<=i.val+n)\/(j.val+3<=i.val/\i.val+3<=j.val+n):=by
      dsimp only [ceC] at hcq;by_cases hi0:i.val=0
      . rw [if_pos hi0] at hcq
        by_cases hj0:j.val=0;. exact absurd (hi0.trans hj0.symm) hne_v
        rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd (by simp [hcq]) hc_e1_f
        rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact absurd (by simp [hcq]) hc_e2_f
        rw [if_neg hj2,hoff3 j (by omega)] at hcq
        have h1:j.val≠n - 2:=fun h=>hc_e0_f (by have:j.val - 3=m - 2:=s35 h;rw [this] at hcq;simp [hcq])
        have h2:j.val≠n - 1:=fun h=>hc_e0_f (by have:j.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
        omega
      . rw [if_neg hi0] at hcq
        by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          by_cases hj0:j.val=0;. rw [if_pos hj0] at hcq;exact absurd (by simp [hcq]) hc_e1_f
          rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. exact absurd (hi1.trans hj1.symm) hne_v
          rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact absurd (by simp [hcq]) hc_e2_f
          rw [if_neg hj2,hoff3 j (by omega)] at hcq
          have h1:j.val≠3:=fun h=>hc_e1_f (by have:j.val - 3=0:=s30 h;rw [this] at hcq;simp [hcq])
          have h2:j.val≠n - 1:=fun h=>hc_e1_f (by have:j.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
          omega
        . rw [if_neg hi1] at hcq
          by_cases hi2:i.val=2
          . rw [if_pos hi2] at hcq
            by_cases hj0:j.val=0;. rw [if_pos hj0] at hcq;exact absurd (by simp [hcq]) hc_e2_f
            rw [if_neg hj0] at hcq;by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact absurd (by simp [hcq]) hc_e2_f
            rw [if_neg hj1] at hcq;by_cases hj2:j.val=2;. exact absurd (hi2.trans hj2.symm) hne_v
            rw [if_neg hj2,hoff3 j (by omega)] at hcq
            have h1:j.val≠3:=fun h=>hc_e2_f (by have:j.val - 3=0:=s30 h;rw [this] at hcq;simp [hcq])
            have h2:j.val≠4:=fun h=>hc_e2_f (by have:j.val - 3=1:=s31 h;rw [this] at hcq;simp [hcq])
            omega
          . rw [if_neg hi2,hoff3 i (g3n hi0 hi1 hi2)] at hcq
            by_cases hj0:j.val=0
            . rw [if_pos hj0] at hcq
              have h1:i.val≠n - 2:=fun h=>hc_e0_f (by have:i.val - 3=m - 2:=s35 h;rw [this] at hcq;simp [hcq])
              have h2:i.val≠n - 1:=fun h=>hc_e0_f (by have:i.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
              omega
            . rw [if_neg hj0] at hcq
              by_cases hj1:j.val=1
              . rw [if_pos hj1] at hcq
                have h1:i.val≠3:=fun h=>hc_e1_f (by have:i.val - 3=0:=s30 h;rw [this] at hcq;simp [hcq])
                have h2:i.val≠n - 1:=fun h=>hc_e1_f (by have:i.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
                omega
              . rw [if_neg hj1] at hcq
                by_cases hj2:j.val=2
                . rw [if_pos hj2] at hcq
                  have h1:i.val≠3:=fun h=>hc_e2_f (by have:i.val - 3=0:=s30 h;rw [this] at hcq;simp [hcq])
                  have h2:i.val≠4:=fun h=>hc_e2_f (by have:i.val - 3=1:=s31 h;rw [this] at hcq;simp [hcq])
                  omega
                . rw [if_neg hj2,hoff3 j (by omega)] at hcq
                  have hnt:¬ (i.val - 3<=j.val - 3+2/\j.val - 3<=i.val - 3+2):=fun hd =>
                    hcat.1 (i.val - 3) (j.val - 3) (s3l hi hi0 hi1 hi2) (s3l hj hj0 hj1 hj2) (fun he=>hne_v (s3i (g3n hi0 hi1 hi2) (g3n hj0 hj1 hj2) he)) hd.1 hd.2 hcq
                  exact f3c hn hi hj hi0 hi1 hi2 hj0 hj1 hj2 hnt
    exact nc3 hi hj hds hfr
  . intro i j hne hds hcq
    have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+2<=j.val/\j.val+2<=i.val+n)\/(j.val+2<=i.val/\i.val+2<=j.val+n):=by
      by_cases hi0:i.val=0
      . have hci:spC i=α:=by dsimp [spC];rw [if_pos hi0]
        rw [hci] at hcq;have h1:j.val≠1:=fun h=>hsNa j (Or.inl h) hcq.symm
        have h2:j.val≠n - 1:=fun h=>hsNa j (Or.inr (Or.inr h)) hcq.symm;omega
      . by_cases hi2:i.val=2
        . have hci:spC i=α:=by dsimp [spC];rw [if_neg hi0,if_neg (by omega),if_pos hi2]
          rw [hci] at hcq;have h1:j.val≠1:=fun h=>hsNa j (Or.inl h) hcq.symm
          have h2:j.val≠3:=fun h=>hsNa j (Or.inr (Or.inl h)) hcq.symm;omega
        . by_cases hj0:j.val=0
          . have hcj:spC j=α:=by dsimp [spC];rw [if_pos hj0]
            rw [hcj] at hcq;have h1:i.val≠1:=fun h=>hsNa i (Or.inl h) hcq
            have h2:i.val≠n - 1:=fun h=>hsNa i (Or.inr (Or.inr h)) hcq;omega
          . by_cases hj2:j.val=2
            . have hcj:spC j=α:=by dsimp [spC];rw [if_neg hj0,if_neg (by omega),if_pos hj2]
              rw [hcj] at hcq;have h1:i.val≠1:=fun h=>hsNa i (Or.inl h) hcq
              have h2:i.val≠3:=fun h=>hsNa i (Or.inr (Or.inl h)) hcq;omega
            . by_cases hi1:i.val=1;. omega
              by_cases hj1:j.val=1;. exact f2s (f21 hn hj1 hi hi0 hi1 hi2)
              dsimp only [spC] at hcq;rw [if_neg hi0,if_neg hi1,if_neg hi2,if_neg hj0,if_neg hj1,if_neg hj2,
                  hoff3 i (g3n hi0 hi1 hi2),hoff3 j (g3n hj0 hj1 hj2)] at hcq
              have hnt:¬ (i.val - 3+1=j.val - 3\/j.val - 3+1=i.val - 3):=fun hd =>
                hcat.2.1 (i.val - 3) (j.val - 3) (s3l hi hi0 hi1 hi2) (s3l hj hj0 hj1 hj2) hd hcq
              omega
    exact nc2 hi hj hds hfr
  . intro i j hds hcq
    have hi:=i.isLt;have hj:=j.isLt;rw [cycSub_val hn0,cycSub_val hn0] at hds;have hfr:(i.val+2<=j.val/\j.val+3<=i.val+n)\/(j.val+3<=i.val/\i.val+2<=j.val+n):=by
      by_cases hj0:j.val=0
      . have hcj:spC j=α:=by dsimp [spC];rw [if_pos hj0]
        rw [hcj] at hcq;have:¬ (i.val<=4\/i.val=n - 1):=fun h=>heNa i h hcq;omega
      . by_cases hj2:j.val=2
        . have hcj:spC j=α:=by dsimp [spC];rw [if_neg hj0,if_neg (by omega),if_pos hj2]
          rw [hcj] at hcq;have:¬ (i.val<=4\/i.val=n - 1):=fun h=>heNa i h hcq;omega
        . by_cases hj1:j.val=1
          . have hcj:spC j=c_f1:=by dsimp [spC];rw [if_neg hj0,if_pos hj1]
            rw [hcj] at hcq;dsimp only [ceC] at hcq;by_cases hi0:i.val=0;. rw [if_pos hi0] at hcq;exact absurd (by simp [hcq]) hc_f1_f
            rw [if_neg hi0] at hcq;by_cases hi1:i.val=1;. rw [if_pos hi1] at hcq;exact absurd (by simp [hcq]) hc_f1_f
            rw [if_neg hi1] at hcq;by_cases hi2:i.val=2;. rw [if_pos hi2] at hcq;exact absurd (by simp [hcq]) hc_e2_f
            rw [if_neg hi2,hoff3 i (g3n hi0 hi1 hi2)] at hcq;have h3:i.val≠3:=fun h=>hf1c0 (by have:i.val - 3=0:=s30 h;rw [this] at hcq;exact hcq.symm)
            omega
          . have hcj:spC j=cfT (j.val - 3):=by
              dsimp [spC];rw [if_neg hj0,if_neg hj1,if_neg hj2,hoff3 j (by omega)]
            rw [hcj] at hcq;dsimp only [ceC] at hcq;by_cases hi0:i.val=0
            . rw [if_pos hi0] at hcq
              have h1:j.val≠n - 2:=fun h=>hc_e0_f (by have:j.val - 3=m - 2:=s35 h;rw [this] at hcq;simp [hcq])
              have h2:j.val≠n - 1:=fun h=>hc_e0_f (by have:j.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
              omega
            . rw [if_neg hi0] at hcq
              by_cases hi1:i.val=1
              . rw [if_pos hi1] at hcq
                have h1:j.val≠n - 1:=fun h=>hc_e1_f (by have:j.val - 3=m - 1:=s34 h;rw [this] at hcq;simp [hcq])
                omega
              . rw [if_neg hi1] at hcq
                by_cases hi2:i.val=2
                . rw [if_pos hi2] at hcq
                  have h1:j.val≠3:=fun h=>hc_e2_f (by have:j.val - 3=0:=s30 h;rw [this] at hcq;simp [hcq])
                  omega
                . rw [if_neg hi2,hoff3 i (g3n hi0 hi1 hi2)] at hcq
                  have hnt:¬ (i.val - 3<=j.val - 3+2/\j.val - 3<=i.val - 3+1):=fun hd =>
                    hcat.2.2 (i.val - 3) (j.val - 3) (s3l hi hi0 hi1 hi2) (s3l hj hj0 hj1 hj2) hd.1 hd.2 hcq
                  exact fcc hn hi hj hi0 hi1 hi2 hj0 hj1 hj2 hnt
    exact ncc hi hj hds hfr
private theorem c4c4 {n:ℕ} {hn:7<=n} (I:CLI n hn)
    (h01:Disjoint (I.A ⟨0,by omega⟩) (I.A ⟨1,by omega⟩))
    (h0f1:Disjoint (I.A ⟨0,by omega⟩) (I.Sf' ⟨1,by omega⟩))
    (h0f2:Disjoint (I.A ⟨0,by omega⟩) (I.Sf' ⟨2,by omega⟩))
    (α2:Fin 10) (hα2_A1:α2∈I.A ⟨1,by omega⟩) (hα2_Se3:α2∈I.Se' ⟨3,by omega⟩)
    (hb4:(I.A ⟨0,by omega⟩∩I.A ⟨3,by omega⟩).Nonempty) :
    ∃ ceC spC:Fin n->Fin 10,VCy hn I.Se' I.Sf' ceC spC:=by
  have hn0:0<n:=by omega
  have hnE0:∀ x∈I.A ⟨0,by omega⟩,x∉I.Se' ⟨0,by omega⟩:=fun x hx=>by
    rw [I.hSeE];simp [hx]
  have hnE1:∀ x∈I.A ⟨0,by omega⟩,x∉I.Se' ⟨1,by omega⟩:=fun x hx=>by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];simp [hx]
  have hnE11:∀ x∈I.A ⟨1,by omega⟩,x∉I.Se' ⟨1,by omega⟩:=fun x hx=>by
    rw [I.hSeE];simp [hx]
  have hmE2:∀ x∈I.A ⟨0,by omega⟩,x∈I.Se' ⟨2,by omega⟩:=fun x hx=>by
    have hp:cPr hn0 ⟨2,by omega⟩=⟨1,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [disjoint_left.mp h01 hx,disjoint_left.mp I.hA02 hx]⟩
  have hnF0:∀ x∈I.A ⟨0,by omega⟩,x∉I.Sf' ⟨0,by omega⟩:=fun x hx =>
    disjoint_left.mp (I.q0' ⟨0,by omega⟩) hx
  have q35:(I.Se' ⟨1,by omega⟩).card=6:=by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp,card_sdiff,inter_univ,card_univ,Fintype.card_fin,
        card_union_of_disjoint h01,I.hAC,I.hAC]
  have hoff3:∀ i:Fin n,3<=i.val->cOf 3 i=i.val - 3:=fun i hi=>by
    dsimp [cOf];have hlt:=i.isLt;have:i.val+n - 3=(i.val - 3)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨β1,hβ1⟩:=hb4;have hβ1_A0:β1∈I.A ⟨0,by omega⟩:=(mem_inter.mp hβ1).1
  have hβ1_A3:β1∈I.A ⟨3,by omega⟩:=(mem_inter.mp hβ1).2
  have hβ1_Se2:β1∈I.Se' ⟨2,by omega⟩:=hmE2 β1 hβ1_A0
  have hβ1_ne_α2:β1≠α2:=fun h=>disjoint_left.mp h01 hβ1_A0 (h▸hα2_A1)
  have hβ1_notSe4:β1∉I.Se' ⟨4,by omega⟩:=by
    have hp:cPr hn0 ⟨4,by omega⟩=⟨3,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];simp [hβ1_A3]
  have hβ1_notSf3:β1∉I.Sf' ⟨3,by omega⟩:=disjoint_left.mp (I.q0' ⟨3,by omega⟩) hβ1_A3
  have hβ1_notSf2:β1∉I.Sf' ⟨2,by omega⟩:=disjoint_left.mp h0f2 hβ1_A0
  have hβ1_notSf1:β1∉I.Sf' ⟨1,by omega⟩:=disjoint_left.mp h0f1 hβ1_A0
  have hα2_notSf1:α2∉I.Sf' ⟨1,by omega⟩:=disjoint_left.mp (I.q0' ⟨1,by omega⟩) hα2_A1
  obtain ⟨c_f2,q33,q2⟩:=exSd (s:=I.Sf' ⟨2,by omega⟩) (t:={α2,β1})
    (by have:=I.hSfC ⟨2,by omega⟩;have:=cP2 α2 β1;omega)
  obtain ⟨c_f3,q185,q50⟩:=exSd (s:=I.Sf' ⟨3,by omega⟩) (t:={c_f2,α2,β1})
    (by have:=I.hSfC ⟨3,by omega⟩;have:=cT3 c_f2 α2 β1;omega)
  simp only [mem_insert,mem_singleton,not_or] at q2 q50;let m:=n - 2;have hm:3<=m:=by omega
  let SeT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Se' (cSh hn0 4 0) \ {α2,c_f2,c_f3}
    else if k=1 then I.Se' (cSh hn0 4 1) \ {α2,c_f3}
    else if k=m - 1 then (I.Se' (cSh hn0 4 (m - 1))).erase c_f2
    else I.Se' (cSh hn0 4 k)
  let SfT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Sf' (cSh hn0 4 0) \ {α2,c_f3}
    else if k=m - 1 then (I.Sf' (cSh hn0 4 (m - 1))).erase c_f2
    else I.Sf' (cSh hn0 4 k)
  have hcat0:3<=(SeT 0).card:=by
    dsimp only [SeT];rw [if_pos rfl];have:=I.hSeC (cSh hn0 4 0);have:=cSg (I.Se' (cSh hn0 4 0)) {α2,c_f2,c_f3};have:=cT3 α2 c_f2 c_f3;omega
  obtain ⟨ceT,cfT,hcat,hce_m,hcf_m⟩:=c5b hm SeT SfT
    (by omega)
    (by dsimp only [SeT];rw [if_neg (by omega),if_pos rfl]
        have:=I.hSeC (cSh hn0 4 1);have:=cSg (I.Se' (cSh hn0 4 1)) {α2,c_f3}
        have:=cP2 α2 c_f3;omega)
    (by intro k hk2 hkm;dsimp only [SeT];rw [if_neg (by omega),if_neg (by omega)];split_ifs
        . have:=I.hSeC (cSh hn0 4 (m - 1));have:=cEg (I.Se' (cSh hn0 4 (m - 1))) c_f2;omega
        . exact (I.hSeC _).trans' (by omega))
    (by dsimp only [SfT];rw [if_pos rfl]
        have:=I.hSfC (cSh hn0 4 0);have:=cSg (I.Sf' (cSh hn0 4 0)) {α2,c_f3}
        have:=cP2 α2 c_f3;omega)
    (by intro k hk1 hkm;dsimp only [SfT];rw [if_neg (by omega),if_neg (by omega)];exact I.hSfC _)
    (by dsimp only [SfT];rw [if_neg (by omega),if_pos rfl]
        have:=I.hSfC (cSh hn0 4 (m - 1));have:=cEg (I.Sf' (cSh hn0 4 (m - 1))) c_f2;omega)
    (hcat0.trans (card_le_card subset_union_left))
  let ceC:Fin n->Fin 10:=fun i =>
    if i.val=2 then β1 else if i.val=3 then α2 else ceT (cOf 4 i)
  let spC:Fin n->Fin 10:=fun i =>
    if i.val=2 then c_f2 else if i.val=3 then c_f3 else cfT (cOf 4 i)
  have q1:∀ i:Fin n,i.val≠2->i.val≠3->cOf 4 i < m:=fun i h2 h3=>by
    dsimp [cOf];have hi:=i.isLt;by_cases h4:4<=i.val
    . have:i.val+n - 4=(i.val - 4)+n:=by omega
      rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega
    . rw [Nat.mod_eq_of_lt (by omega:i.val+n - 4<n)];omega
  have hoff4_4:cOf 4 (⟨4,by omega⟩:Fin n)=0:=by
    dsimp [cOf];have:4+n - 4=n:=(by omega);rw [this,Nat.mod_self]
  have hoff4_5:cOf 4 (⟨5,by omega⟩:Fin n)=1:=by
    dsimp [cOf];have:5+n - 4=1+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have hoff4_0:cOf 4 (⟨0,by omega⟩:Fin n)=m - 2:=by
    dsimp [cOf];simp [Nat.mod_eq_of_lt (by omega:n - 4<n)];omega
  have hoff4_1:cOf 4 (⟨1,by omega⟩:Fin n)=m - 1:=by
    dsimp [cOf];rw [Nat.mod_eq_of_lt (by omega:1+n - 4<n)];omega
  have q14':∀ i:Fin n,i.val≠2->i.val≠3->ceT (cOf 4 i)∈I.Se' i:=by
    intro i h2 h3;have hm':=hce_m (cOf 4 i) (q1 i h2 h3);dsimp only [SeT] at hm';split_ifs at hm' with hk0 hk1 hkL
    . rw [(congrArg (cSh hn0 4) hk0.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact (mem_sdiff.mp hm').1
    . rw [(congrArg (cSh hn0 4) hk1.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact (mem_sdiff.mp hm').1
    . rw [(congrArg (cSh hn0 4) hkL.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact erase_subset _ _ hm'
    . rwa [cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i] at hm'
  have q51':∀ i:Fin n,i.val≠2->i.val≠3->cfT (cOf 4 i)∈I.Sf' i:=by
    intro i h2 h3;have hm':=hcf_m (cOf 4 i) (q1 i h2 h3);dsimp only [SfT] at hm';split_ifs at hm' with hk0 hkL
    . rw [(congrArg (cSh hn0 4) hk0.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact (mem_sdiff.mp hm').1
    . rw [(congrArg (cSh hn0 4) hkL.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact erase_subset _ _ hm'
    . rwa [cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i] at hm'
  have q15:ceT 0∉({α2,c_f2,c_f3}:Finset (Fin 10)):=by
    have hm0:=hce_m 0 (by omega);dsimp only [SeT] at hm0;rw [if_pos rfl] at hm0;exact (mem_sdiff.mp hm0).2
  have q24:ceT 1∉({α2,c_f3}:Finset (Fin 10)):=by
    have hm1:=hce_m 1 (by omega);dsimp only [SeT] at hm1;rw [if_neg (by omega),if_pos rfl] at hm1;exact (mem_sdiff.mp hm1).2
  have q89:ceT (m - 1)≠c_f2:=by
    have hmL:=hce_m (m - 1) (by omega);dsimp only [SeT] at hmL
    rw [if_neg (by omega),if_neg (by omega),if_pos rfl] at hmL;exact (mem_erase.mp hmL).1
  have q25:cfT 0∉({α2,c_f3}:Finset (Fin 10)):=by
    have hm0:=hcf_m 0 (by omega);dsimp only [SfT] at hm0;rw [if_pos rfl] at hm0;exact (mem_sdiff.mp hm0).2
  have q52:cfT (m - 1)≠c_f2:=by
    have hmL:=hcf_m (m - 1) (by omega);dsimp only [SfT] at hmL
    rw [if_neg (by omega),if_pos rfl] at hmL;exact (mem_erase.mp hmL).1
  simp only [mem_insert,mem_singleton,not_or] at q15 q24 q25;refine ⟨ceC,spC,?_,?_,?_,?_,?_⟩
  . intro i;dsimp only [ceC]
    by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸hβ1_Se2
    rw [if_neg h2];by_cases h3:i.val=3;. rw [if_pos h3];exact (Fin.ext h3:i=⟨3,by omega⟩)▸hα2_Se3
    rw [if_neg h3];exact q14' i h2 h3
  . intro i;dsimp only [spC]
    by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸q33
    rw [if_neg h2];by_cases h3:i.val=3;. rw [if_pos h3];exact (Fin.ext h3:i=⟨3,by omega⟩)▸q185
    rw [if_neg h3];exact q51' i h2 h3
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    by_cases hiW:i.val≠2/\i.val≠3
    . by_cases hjW:j.val≠2/\j.val≠3
      . dsimp only [ceC] at hcq;rw [if_neg hiW.1,if_neg hiW.2,if_neg hjW.1,if_neg hjW.2] at hcq
        have hi_lt:=q1 i hiW.1 hiW.2;have hj_lt:=q1 j hjW.1 hjW.2;have hne_o:cOf 4 i≠cOf 4 j:=fun h=>hne ((cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i).symm.trans ((congrArg (cSh hn0 4) h).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) j)))
        have hd:cOf 4 i<=cOf 4 j+2/\cOf 4 j<=cOf 4 i+2:=by
          rcases hds with h1|h1
          . have:=cycOff_diff_le2 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) i j hi_lt hj_lt h1;omega
          . have:=cycOff_diff_le2 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) j i hj_lt hi_lt h1;omega
        exact hcat.1 (cOf 4 i) (cOf 4 j) hi_lt hj_lt hne_o hd.1 hd.2 hcq
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [ceC] at hcq;rw [if_neg hiW.1,if_neg hiW.2] at hcq;have hmem:=q14' i hiW.1 hiW.2;by_cases hj2:j.val=2
        . rw [if_pos hj2] at hcq
          have h0:i.val≠0:=fun h=>hnE0 β1 hβ1_A0 ((Fin.ext h:i=⟨0,by omega⟩)▸hcq▸hmem)
          have h1:i.val≠1:=fun h=>hnE1 β1 hβ1_A0 ((Fin.ext h:i=⟨1,by omega⟩)▸hcq▸hmem)
          have h4:i.val≠4:=fun h=>hβ1_notSe4 ((Fin.ext h:i=⟨4,by omega⟩)▸hcq▸hmem)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . have hj3:j.val=3:=by omega
          rw [if_neg hj2,if_pos hj3] at hcq;have h1:i.val≠1:=fun h=>hnE11 α2 hα2_A1 ((Fin.ext h:i=⟨1,by omega⟩)▸hcq▸hmem)
          have h4:i.val≠4:=fun h=>q15.1 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rwa [hi',hoff4_4] at hcq)
          have h5:i.val≠5:=fun h=>q24.1 (by have hi':i=⟨5,by omega⟩:=Fin.ext h;rwa [hi',hoff4_5] at hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
    . by_cases hjW:j.val≠2/\j.val≠3
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [ceC] at hcq;rw [if_neg hjW.1,if_neg hjW.2] at hcq;have hmem:=q14' j hjW.1 hjW.2;by_cases hi2:i.val=2
        . rw [if_pos hi2] at hcq
          have h0:j.val≠0:=fun h=>hnE0 β1 hβ1_A0 ((Fin.ext h:j=⟨0,by omega⟩)▸hcq.symm▸hmem)
          have h1:j.val≠1:=fun h=>hnE1 β1 hβ1_A0 ((Fin.ext h:j=⟨1,by omega⟩)▸hcq.symm▸hmem)
          have h4:j.val≠4:=fun h=>hβ1_notSe4 ((Fin.ext h:j=⟨4,by omega⟩)▸hcq.symm▸hmem)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . have hi3:i.val=3:=by omega
          rw [if_neg hi2,if_pos hi3] at hcq;have h1:j.val≠1:=fun h=>hnE11 α2 hα2_A1 ((Fin.ext h:j=⟨1,by omega⟩)▸hcq.symm▸hmem)
          have h4:j.val≠4:=fun h=>q15.1 (by have hj':j=⟨4,by omega⟩:=Fin.ext h;rw [hj',hoff4_4] at hcq;exact hcq.symm)
          have h5:j.val≠5:=fun h=>q24.1 (by have hj':j=⟨5,by omega⟩:=Fin.ext h;rw [hj',hoff4_5] at hcq;exact hcq.symm)
          rcases hds with h|h<;>split_ifs at h<;>omega
      . dsimp only [ceC] at hcq
        by_cases hi2:i.val=2
        . have hj3:j.val=3:=by omega
          rw [if_pos hi2,if_neg (by omega),if_pos hj3] at hcq;exact hβ1_ne_α2 hcq
        . have hi3:i.val=3:=(by omega);have hj2:j.val=2:=by omega
          rw [if_neg hi2,if_pos hi3,if_pos hj2] at hcq;exact hβ1_ne_α2 hcq.symm
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    by_cases hiW:i.val≠2/\i.val≠3
    . by_cases hjW:j.val≠2/\j.val≠3
      . dsimp only [spC] at hcq;rw [if_neg hiW.1,if_neg hiW.2,if_neg hjW.1,if_neg hjW.2] at hcq
        have hi_lt:=q1 i hiW.1 hiW.2;have hj_lt:=q1 j hjW.1 hjW.2;have hne_o:cOf 4 i≠cOf 4 j:=fun h=>hne ((cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i).symm.trans ((congrArg (cSh hn0 4) h).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) j)))
        have hd:cOf 4 i+1=cOf 4 j\/cOf 4 j+1=cOf 4 i:=by
          rcases hds with h1|h1
          . have:=cycOff_diff_le1 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) i j hi_lt hj_lt h1;omega
          . have:=cycOff_diff_le1 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) j i hj_lt hi_lt h1;omega
        exact hcat.2.1 (cOf 4 i) (cOf 4 j) hi_lt hj_lt hd hcq
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [spC] at hcq;rw [if_neg hiW.1,if_neg hiW.2] at hcq;by_cases hj2:j.val=2
        . rw [if_pos hj2] at hcq
          have h1:i.val≠1:=fun h=>q52 (by have hi':i=⟨1,by omega⟩:=Fin.ext h;rwa [hi',hoff4_1] at hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . have hj3:j.val=3:=by omega
          rw [if_neg hj2,if_pos hj3] at hcq;have h4:i.val≠4:=fun h=>q25.2 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rwa [hi',hoff4_4] at hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
    . by_cases hjW:j.val≠2/\j.val≠3
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [spC] at hcq;rw [if_neg hjW.1,if_neg hjW.2] at hcq;by_cases hi2:i.val=2
        . rw [if_pos hi2] at hcq
          have h1:j.val≠1:=fun h=>q52 (by have hj':j=⟨1,by omega⟩:=Fin.ext h;rw [hj',hoff4_1] at hcq;exact hcq.symm)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . have hi3:i.val=3:=by omega
          rw [if_neg hi2,if_pos hi3] at hcq;have h4:j.val≠4:=fun h=>q25.2 (by have hj':j=⟨4,by omega⟩:=Fin.ext h;rw [hj',hoff4_4] at hcq;exact hcq.symm)
          rcases hds with h|h<;>split_ifs at h<;>omega
      . dsimp only [spC] at hcq
        by_cases hi2:i.val=2
        . have hj3:j.val=3:=by omega
          rw [if_pos hi2,if_neg (by omega),if_pos hj3] at hcq;exact q50.1 hcq.symm
        . have hi3:i.val=3:=(by omega);have hj2:j.val=2:=by omega
          rw [if_neg hi2,if_pos hi3,if_pos hj2] at hcq;exact q50.1 hcq
  ·
    intro i j hds hcq;have hi:=i.isLt;have hj:=j.isLt;by_cases hiW:i.val≠2/\i.val≠3
    . by_cases hjW:j.val≠2/\j.val≠3
      . dsimp only [ceC,spC] at hcq
        rw [if_neg hiW.1,if_neg hiW.2,if_neg hjW.1,if_neg hjW.2] at hcq;have hi_lt:=q1 i hiW.1 hiW.2;have hj_lt:=q1 j hjW.1 hjW.2;have hd:cOf 4 i<=cOf 4 j+2/\cOf 4 j<=cOf 4 i+1:=by
          rcases hds with h1|h1
          . have:=cycOff_diff_le2 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) i j hi_lt hj_lt h1;omega
          . have:=cycOff_diff_le1 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) j i hj_lt hi_lt h1;omega
        exact hcat.2.2 (cOf 4 i) (cOf 4 j) hi_lt hj_lt hd.1 hd.2 hcq
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [ceC,spC] at hcq;rw [if_neg hiW.1,if_neg hiW.2] at hcq;by_cases hj2:j.val=2
        . rw [if_pos hj2] at hcq
          have h1:i.val≠1:=fun h=>q89 (by have hi':i=⟨1,by omega⟩:=Fin.ext h;rwa [hi',hoff4_1] at hcq)
          have h4:i.val≠4:=fun h=>q15.2.1 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rwa [hi',hoff4_4] at hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . have hj3:j.val=3:=by omega
          rw [if_neg hj2,if_pos hj3] at hcq;have h4:i.val≠4:=fun h=>q15.2.2 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rwa [hi',hoff4_4] at hcq)
          have h5:i.val≠5:=fun h=>q24.2 (by have hi':i=⟨5,by omega⟩:=Fin.ext h;rwa [hi',hoff4_5] at hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
    . by_cases hjW:j.val≠2/\j.val≠3
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [ceC,spC] at hcq;rw [if_neg hjW.1,if_neg hjW.2] at hcq;have hmem:=q51' j hjW.1 hjW.2;by_cases hi2:i.val=2
        . rw [if_pos hi2] at hcq
          have h0:j.val≠0:=fun h=>hnF0 β1 hβ1_A0 ((Fin.ext h:j=⟨0,by omega⟩)▸hcq.symm▸hmem)
          have h1:j.val≠1:=fun h=>hβ1_notSf1 ((Fin.ext h:j=⟨1,by omega⟩)▸hcq.symm▸hmem)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . have hi3:i.val=3:=by omega
          rw [if_neg hi2,if_pos hi3] at hcq;have h1:j.val≠1:=fun h=>hα2_notSf1 ((Fin.ext h:j=⟨1,by omega⟩)▸hcq.symm▸hmem)
          have h4:j.val≠4:=fun h=>q25.1 (by have hj':j=⟨4,by omega⟩:=Fin.ext h;rw [hj',hoff4_4] at hcq;exact hcq.symm)
          rcases hds with h|h<;>split_ifs at h<;>omega
      . dsimp only [ceC,spC] at hcq
        by_cases hi2:i.val=2
        . rw [if_pos hi2] at hcq
          by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact q2.2 hcq.symm
          have hj3:j.val=3:=(by omega);rw [if_neg hj2,if_pos hj3] at hcq;exact q50.2.2 hcq.symm
        . have hi3:i.val=3:=(by omega);rw [if_neg hi2,if_pos hi3] at hcq
          by_cases hj2:j.val=2;. rw [if_pos hj2] at hcq;exact q2.1 hcq.symm
          have hj3:j.val=3:=(by omega);rw [if_neg hj2,if_pos hj3] at hcq;exact q50.2.1 hcq.symm
private theorem c4c5 {n:ℕ} {hn:7<=n} (I:CLI n hn)
    (h01:Disjoint (I.A ⟨0,by omega⟩) (I.A ⟨1,by omega⟩))
    (h0f1:Disjoint (I.A ⟨0,by omega⟩) (I.Sf' ⟨1,by omega⟩))
    (h0f2:Disjoint (I.A ⟨0,by omega⟩) (I.Sf' ⟨2,by omega⟩))
    (h03d:Disjoint (I.A ⟨0,by omega⟩) (I.A ⟨3,by omega⟩)) :
    ∃ ceC spC:Fin n->Fin 10,VCy hn I.Se' I.Sf' ceC spC:=by
  have hn0:0<n:=by omega
  have hnE0:∀ x∈I.A ⟨0,by omega⟩,x∉I.Se' ⟨0,by omega⟩:=fun x hx=>by
    rw [I.hSeE];simp [hx]
  have hnE1:∀ x∈I.A ⟨0,by omega⟩,x∉I.Se' ⟨1,by omega⟩:=fun x hx=>by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];simp [hx]
  have hnE11:∀ x∈I.A ⟨1,by omega⟩,x∉I.Se' ⟨1,by omega⟩:=fun x hx=>by
    rw [I.hSeE];simp [hx]
  have hmE2:∀ x∈I.A ⟨0,by omega⟩,x∈I.Se' ⟨2,by omega⟩:=fun x hx=>by
    have hp:cPr hn0 ⟨2,by omega⟩=⟨1,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [disjoint_left.mp h01 hx,disjoint_left.mp I.hA02 hx]⟩
  have hnF0:∀ x∈I.A ⟨0,by omega⟩,x∉I.Sf' ⟨0,by omega⟩:=fun x hx =>
    disjoint_left.mp (I.q0' ⟨0,by omega⟩) hx
  have q35:(I.Se' ⟨1,by omega⟩).card=6:=by
    have hp:cPr hn0 ⟨1,by omega⟩=⟨0,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp,card_sdiff,inter_univ,card_univ,Fintype.card_fin,
        card_union_of_disjoint h01,I.hAC,I.hAC]
  have hoff3:∀ i:Fin n,3<=i.val->cOf 3 i=i.val - 3:=fun i hi=>by
    dsimp [cOf];have hlt:=i.isLt;have:i.val+n - 3=(i.val - 3)+n:=by omega
    rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨α1,β1,hαβ,hA0_eq⟩:=exP2 (I.hAC ⟨0,by omega⟩)
  have hα1_A0:α1∈I.A ⟨0,by omega⟩:=by rw [hA0_eq];simp
  have hβ1_A0:β1∈I.A ⟨0,by omega⟩:=by rw [hA0_eq];simp
  have hα1_Se2:α1∈I.Se' ⟨2,by omega⟩:=hmE2 α1 hα1_A0
  have hβ1_Se3:β1∈I.Se' ⟨3,by omega⟩:=by
    have hp:cPr hn0 ⟨3,by omega⟩=⟨2,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [disjoint_left.mp I.hA02 hβ1_A0,disjoint_left.mp h03d hβ1_A0]⟩
  let γ2:=I.γ2;have hγ2_f1:γ2∈I.Sf' ⟨1,by omega⟩:=(mem_inter.mp I.hg2m).1
  have hγ2_f3:γ2∈I.Sf' ⟨3,by omega⟩:=(mem_inter.mp I.hg2m).2
  have hγ2_ne_α1:γ2≠α1:=fun h=>disjoint_left.mp h0f1 hα1_A0 (h▸hγ2_f1)
  have hγ2_ne_β1:γ2≠β1:=fun h=>disjoint_left.mp h0f1 hβ1_A0 (h▸hγ2_f1)
  let m:=n - 3;have hm:3<=m:=by omega
  let SeT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Se' (cSh hn0 4 0) \ {α1,β1,γ2}
    else if k=1 then I.Se' (cSh hn0 4 1) \ {β1,γ2}
    else if k=m - 1 then (I.Se' (cSh hn0 4 (m - 1))).erase γ2
    else I.Se' (cSh hn0 4 k)
  let SfT:ℕ->Finset (Fin 10):=fun k =>
    if k=0 then I.Sf' (cSh hn0 4 0) \ {β1,γ2}
    else if k=m - 1 then (I.Sf' (cSh hn0 4 (m - 1))).erase γ2
    else I.Sf' (cSh hn0 4 k)
  have hcat0:3<=(SeT 0).card:=by
    dsimp only [SeT];rw [if_pos rfl];have:=I.hSeC (cSh hn0 4 0);have:=cSg (I.Se' (cSh hn0 4 0)) {α1,β1,γ2};have:=cT3 α1 β1 γ2;omega
  obtain ⟨ceT,cfT,hcat,hce_m,hcf_m⟩:=c5b hm SeT SfT
    (by omega)
    (by dsimp only [SeT];rw [if_neg (by omega),if_pos rfl]
        have:=I.hSeC (cSh hn0 4 1);have:=cSg (I.Se' (cSh hn0 4 1)) {β1,γ2}
        have:=cP2 β1 γ2;omega)
    (by intro k hk2 hkm;dsimp only [SeT];rw [if_neg (by omega),if_neg (by omega)];split_ifs
        . have:=I.hSeC (cSh hn0 4 (m - 1));have:=cEg (I.Se' (cSh hn0 4 (m - 1))) γ2;omega
        . exact (I.hSeC _).trans' (by omega))
    (by dsimp only [SfT];rw [if_pos rfl]
        have:=I.hSfC (cSh hn0 4 0);have:=cSg (I.Sf' (cSh hn0 4 0)) {β1,γ2}
        have:=cP2 β1 γ2;omega)
    (by intro k hk1 hkm;dsimp only [SfT];rw [if_neg (by omega),if_neg (by omega)];exact I.hSfC _)
    (by dsimp only [SfT];rw [if_neg (by omega),if_pos rfl]
        have:=I.hSfC (cSh hn0 4 (m - 1));have:=cEg (I.Sf' (cSh hn0 4 (m - 1))) γ2;omega)
    (hcat0.trans (card_le_card subset_union_left))
  obtain ⟨c_e1,he1S,he1N⟩:=exSd (s:=I.Se' ⟨1,by omega⟩)
    (t:={γ2,ceT (m - 2),ceT (m - 1),cfT (m - 2),cfT (m - 1)})
    (by have:=cF5 γ2 (ceT (m - 2)) (ceT (m - 1)) (cfT (m - 2)) (cfT (m - 1));omega)
  obtain ⟨c_f2,q33,q2⟩:=exSd (s:=I.Sf' ⟨2,by omega⟩)
    (t:={γ2,ceT 0,c_e1})
    (by have:=I.hSfC ⟨2,by omega⟩;have:=cT3 γ2 (ceT 0) c_e1;omega)
  simp only [mem_insert,mem_singleton,not_or] at he1N q2;have hc_e1_ne_α1:c_e1≠α1:=fun h=>hnE1 α1 hα1_A0 (h▸he1S)
  have hc_e1_ne_β1:c_e1≠β1:=fun h=>hnE1 β1 hβ1_A0 (h▸he1S)
  have hc_f2_ne_α1:c_f2≠α1:=fun h=>disjoint_left.mp h0f2 hα1_A0 (h▸q33)
  have hc_f2_ne_β1:c_f2≠β1:=fun h=>disjoint_left.mp h0f2 hβ1_A0 (h▸q33)
  let ceC:Fin n->Fin 10:=fun i =>
    if i.val=1 then c_e1 else if i.val=2 then α1 else if i.val=3 then β1
    else ceT (cOf 4 i)
  let spC:Fin n->Fin 10:=fun i =>
    if i.val=1 then γ2 else if i.val=2 then c_f2 else if i.val=3 then γ2
    else cfT (cOf 4 i)
  have q1:∀ i:Fin n,i.val≠1->i.val≠2->i.val≠3->cOf 4 i < m:=hoff4_lt_top hn;have hoff4_0:cOf 4 (⟨0,by omega⟩:Fin n)=m - 1:=hoff4_0_top hn
  have q32:cOf 4 (⟨n - 1,by omega⟩:Fin n)=m - 2:=hoff4_last_top hn
  have hoff4_4:cOf 4 (⟨4,by omega⟩:Fin n)=0:=hoff4_4_top hn
  have hoff4_5:cOf 4 (⟨5,by omega⟩:Fin n)=1:=hoff4_5_top hn
  have q14':∀ i:Fin n,i.val≠1->i.val≠2->i.val≠3->ceT (cOf 4 i)∈I.Se' i:=by
    intro i h1 h2 h3;have hm':=hce_m (cOf 4 i) (q1 i h1 h2 h3);dsimp only [SeT] at hm';split_ifs at hm' with hk0 hk1 hkL
    . rw [(congrArg (cSh hn0 4) hk0.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact (mem_sdiff.mp hm').1
    . rw [(congrArg (cSh hn0 4) hk1.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact (mem_sdiff.mp hm').1
    . rw [(congrArg (cSh hn0 4) hkL.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact erase_subset _ _ hm'
    . rwa [cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i] at hm'
  have q51':∀ i:Fin n,i.val≠1->i.val≠2->i.val≠3->cfT (cOf 4 i)∈I.Sf' i:=by
    intro i h1 h2 h3;have hm':=hcf_m (cOf 4 i) (q1 i h1 h2 h3);dsimp only [SfT] at hm';split_ifs at hm' with hk0 hkL
    . rw [(congrArg (cSh hn0 4) hk0.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact (mem_sdiff.mp hm').1
    . rw [(congrArg (cSh hn0 4) hkL.symm).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i)] at hm';exact erase_subset _ _ hm'
    . rwa [cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i] at hm'
  have q15:ceT 0∉({α1,β1,γ2}:Finset (Fin 10)):=by
    have hm0:=hce_m 0 (by omega);dsimp only [SeT] at hm0;rw [if_pos rfl] at hm0;exact (mem_sdiff.mp hm0).2
  have q24:ceT 1∉({β1,γ2}:Finset (Fin 10)):=by
    have hm1:=hce_m 1 (by omega);dsimp only [SeT] at hm1;rw [if_neg (by omega),if_pos rfl] at hm1;exact (mem_sdiff.mp hm1).2
  have q89:ceT (m - 1)≠γ2:=by
    have hmL:=hce_m (m - 1) (by omega);dsimp only [SeT] at hmL
    rw [if_neg (by omega),if_neg (by omega),if_pos rfl] at hmL;exact (mem_erase.mp hmL).1
  have q25:cfT 0∉({β1,γ2}:Finset (Fin 10)):=by
    have hm0:=hcf_m 0 (by omega);dsimp only [SfT] at hm0;rw [if_pos rfl] at hm0;exact (mem_sdiff.mp hm0).2
  have q52:cfT (m - 1)≠γ2:=by
    have hmL:=hcf_m (m - 1) (by omega);dsimp only [SfT] at hmL
    rw [if_neg (by omega),if_pos rfl] at hmL;exact (mem_erase.mp hmL).1
  simp only [mem_insert,mem_singleton,not_or] at q15 q24 q25;refine ⟨ceC,spC,?_,?_,?_,?_,?_⟩
  . intro i;dsimp only [ceC]
    by_cases h1:i.val=1;. rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸he1S
    rw [if_neg h1];by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸hα1_Se2
    rw [if_neg h2];by_cases h3:i.val=3;. rw [if_pos h3];exact (Fin.ext h3:i=⟨3,by omega⟩)▸hβ1_Se3
    rw [if_neg h3];exact q14' i h1 h2 h3
  . intro i;dsimp only [spC]
    by_cases h1:i.val=1;. rw [if_pos h1];exact (Fin.ext h1:i=⟨1,by omega⟩)▸hγ2_f1
    rw [if_neg h1];by_cases h2:i.val=2;. rw [if_pos h2];exact (Fin.ext h2:i=⟨2,by omega⟩)▸q33
    rw [if_neg h2];by_cases h3:i.val=3;. rw [if_pos h3];exact (Fin.ext h3:i=⟨3,by omega⟩)▸hγ2_f3
    rw [if_neg h3];exact q51' i h1 h2 h3
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    by_cases hiW:i.val≠1/\i.val≠2/\i.val≠3
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      . dsimp only [ceC] at hcq
        rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2,if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;have hi_lt:=q1 i hiW.1 hiW.2.1 hiW.2.2;have hj_lt:=q1 j hjW.1 hjW.2.1 hjW.2.2;have hne_o:cOf 4 i≠cOf 4 j:=fun h=>hne ((cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i).symm.trans ((congrArg (cSh hn0 4) h).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) j)))
        have hd:cOf 4 i<=cOf 4 j+2/\cOf 4 j<=cOf 4 i+2:=by
          rcases hds with h1|h1
          . have:=cycOff_diff_le2 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) i j hi_lt hj_lt h1;omega
          . have:=cycOff_diff_le2 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) j i hj_lt hi_lt h1;omega
        exact hcat.1 (cOf 4 i) (cOf 4 j) hi_lt hj_lt hne_o hd.1 hd.2 hcq
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [ceC] at hcq;rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2] at hcq;have hmem:=q14' i hiW.1 hiW.2.1 hiW.2.2;by_cases hj1:j.val=1
        . rw [if_pos hj1] at hcq
          have h0:i.val≠0:=fun h=>he1N.2.2.1 (by have hi':i=⟨0,by omega⟩:=Fin.ext h;rw [hi',hoff4_0] at hcq;exact hcq.symm)
          have hL:i.val≠n - 1:=fun h=>he1N.2.1 (by have hi':i=⟨n - 1,by omega⟩:=Fin.ext h;rw [hi',q32] at hcq;exact hcq.symm)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hj2:j.val=2
          . rw [if_neg hj1,if_pos hj2] at hcq
            have h0:i.val≠0:=fun h=>hnE0 α1 hα1_A0 ((Fin.ext h:i=⟨0,by omega⟩)▸hcq▸hmem)
            have h4:i.val≠4:=fun h=>q15.1 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rwa [hi',hoff4_4] at hcq)
            rcases hds with h|h<;>split_ifs at h<;>omega
          . have hj3:j.val=3:=by omega
            rw [if_neg hj1,if_neg hj2,if_pos hj3] at hcq;have h4:i.val≠4:=fun h=>q15.2.1 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rwa [hi',hoff4_4] at hcq)
            have h5:i.val≠5:=fun h=>q24.1 (by have hi':i=⟨5,by omega⟩:=Fin.ext h;rwa [hi',hoff4_5] at hcq)
            rcases hds with h|h<;>split_ifs at h<;>omega
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [ceC] at hcq;rw [if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;have hmem:=q14' j hjW.1 hjW.2.1 hjW.2.2;by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          have h0:j.val≠0:=fun h=>he1N.2.2.1 (by have hj':j=⟨0,by omega⟩:=Fin.ext h;rwa [hj',hoff4_0] at hcq)
          have hL:j.val≠n - 1:=fun h=>he1N.2.1 (by have hj':j=⟨n - 1,by omega⟩:=Fin.ext h;rwa [hj',q32] at hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hi2:i.val=2
          . rw [if_neg hi1,if_pos hi2] at hcq
            have h0:j.val≠0:=fun h=>hnE0 α1 hα1_A0 ((Fin.ext h:j=⟨0,by omega⟩)▸hcq.symm▸hmem)
            have h4:j.val≠4:=fun h=>q15.1 (by have hj':j=⟨4,by omega⟩:=Fin.ext h;rw [hj',hoff4_4] at hcq;exact hcq.symm)
            rcases hds with h|h<;>split_ifs at h<;>omega
          . have hi3:i.val=3:=by omega
            rw [if_neg hi1,if_neg hi2,if_pos hi3] at hcq;have h4:j.val≠4:=fun h=>q15.2.1 (by have hj':j=⟨4,by omega⟩:=Fin.ext h;rw [hj',hoff4_4] at hcq;exact hcq.symm)
            have h5:j.val≠5:=fun h=>q24.1 (by have hj':j=⟨5,by omega⟩:=Fin.ext h;rw [hj',hoff4_5] at hcq;exact hcq.symm)
            rcases hds with h|h<;>split_ifs at h<;>omega
      . dsimp only [ceC] at hcq
        by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          by_cases hj2:j.val=2;. rw [if_neg (by omega),if_pos hj2] at hcq;exact hc_e1_ne_α1 hcq
          have hj3:j.val=3:=(by omega);rw [if_neg (by omega),if_neg hj2,if_pos hj3] at hcq;exact hc_e1_ne_β1 hcq
        . by_cases hi2:i.val=2
          . rw [if_neg hi1,if_pos hi2] at hcq
            by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact hc_e1_ne_α1 hcq.symm
            have hj3:j.val=3:=(by omega);rw [if_neg hj1,if_neg (by omega),if_pos hj3] at hcq;exact hαβ hcq
          . have hi3:i.val=3:=(by omega);rw [if_neg hi1,if_neg hi2,if_pos hi3] at hcq
            by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact hc_e1_ne_β1 hcq.symm
            have hj2:j.val=2:=(by omega);rw [if_neg hj1,if_pos hj2] at hcq;exact hαβ hcq.symm
  ·
    intro i j hne hds hcq;have hi:=i.isLt;have hj:=j.isLt;have hne_v:i.val≠j.val:=fun h=>hne (Fin.ext h)
    by_cases hiW:i.val≠1/\i.val≠2/\i.val≠3
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      . dsimp only [spC] at hcq
        rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2,if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;have hi_lt:=q1 i hiW.1 hiW.2.1 hiW.2.2;have hj_lt:=q1 j hjW.1 hjW.2.1 hjW.2.2;have hne_o:cOf 4 i≠cOf 4 j:=fun h=>hne ((cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) i).symm.trans ((congrArg (cSh hn0 4) h).trans (cSo hn0 (Nat.lt_of_lt_of_le (by decide) hn) j)))
        have hd:cOf 4 i+1=cOf 4 j\/cOf 4 j+1=cOf 4 i:=by
          rcases hds with h1|h1
          . have:=cycOff_diff_le1 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) i j hi_lt hj_lt h1;omega
          . have:=cycOff_diff_le1 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) j i hj_lt hi_lt h1;omega
        exact hcat.2.1 (cOf 4 i) (cOf 4 j) hi_lt hj_lt hd hcq
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [spC] at hcq;rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2] at hcq;by_cases hj1:j.val=1
        . rw [if_pos hj1] at hcq
          have h0:i.val≠0:=fun h=>q52 (by have hi':i=⟨0,by omega⟩:=Fin.ext h;rwa [hi',hoff4_0] at hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hj2:j.val=2
          . rcases hds with h|h<;>split_ifs at h<;>omega
          . have hj3:j.val=3:=by omega
            rw [if_neg hj1,if_neg hj2,if_pos hj3] at hcq;have h4:i.val≠4:=fun h=>q25.2 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rwa [hi',hoff4_4] at hcq)
            rcases hds with h|h<;>split_ifs at h<;>omega
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [spC] at hcq;rw [if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          have h0:j.val≠0:=fun h=>q52 (by have hj':j=⟨0,by omega⟩:=Fin.ext h;rw [hj',hoff4_0] at hcq;exact hcq.symm)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hi2:i.val=2
          . rcases hds with h|h<;>split_ifs at h<;>omega
          . have hi3:i.val=3:=by omega
            rw [if_neg hi1,if_neg hi2,if_pos hi3] at hcq;have h4:j.val≠4:=fun h=>q25.2 (by have hj':j=⟨4,by omega⟩:=Fin.ext h;rw [hj',hoff4_4] at hcq;exact hcq.symm)
            rcases hds with h|h<;>split_ifs at h<;>omega
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [spC] at hcq;by_cases hi2:i.val=2
        . rw [if_neg (by omega),if_pos hi2] at hcq
          by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact q2.1 hcq
          have hj3:j.val=3:=(by omega);rw [if_neg hj1,if_neg (by omega),if_pos hj3] at hcq;exact q2.1 hcq
        . by_cases hj2:j.val=2
          . by_cases hi1:i.val=1
            . rw [if_pos hi1,if_neg (by omega),if_pos hj2] at hcq;exact q2.1 hcq.symm
            . have hi3:i.val=3:=by omega
              rw [if_neg hi1,if_neg hi2,if_pos hi3,if_neg (by omega),if_pos hj2] at hcq;exact q2.1 hcq.symm
          . rcases hds with h|h<;>split_ifs at h<;>omega
  ·
    intro i j hds hcq;have hi:=i.isLt;have hj:=j.isLt;by_cases hiW:i.val≠1/\i.val≠2/\i.val≠3
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      . dsimp only [ceC,spC] at hcq
        rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2,if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;have hi_lt:=q1 i hiW.1 hiW.2.1 hiW.2.2;have hj_lt:=q1 j hjW.1 hjW.2.1 hjW.2.2;have hd:cOf 4 i<=cOf 4 j+2/\cOf 4 j<=cOf 4 i+1:=by
          rcases hds with h1|h1
          . have:=cycOff_diff_le2 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) i j hi_lt hj_lt h1;omega
          . have:=cycOff_diff_le1 hn (Nat.lt_of_lt_of_le (by decide) hn) (Nat.sub_le_sub_left (by decide) n) j i hj_lt hi_lt h1;omega
        exact hcat.2.2 (cOf 4 i) (cOf 4 j) hi_lt hj_lt hd.1 hd.2 hcq
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [ceC,spC] at hcq;rw [if_neg hiW.1,if_neg hiW.2.1,if_neg hiW.2.2] at hcq;by_cases hj1:j.val=1
        . rw [if_pos hj1] at hcq
          have h0:i.val≠0:=fun h=>q89 (by have hi':i=⟨0,by omega⟩:=Fin.ext h;rwa [hi',hoff4_0] at hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hj2:j.val=2
          . rw [if_neg hj1,if_pos hj2] at hcq
            have h4:i.val≠4:=fun h=>q2.2.1 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rw [hi',hoff4_4] at hcq;exact hcq.symm)
            rcases hds with h|h<;>split_ifs at h<;>omega
          . have hj3:j.val=3:=by omega
            rw [if_neg hj1,if_neg hj2,if_pos hj3] at hcq;have h4:i.val≠4:=fun h=>q15.2.2 (by have hi':i=⟨4,by omega⟩:=Fin.ext h;rwa [hi',hoff4_4] at hcq)
            have h5:i.val≠5:=fun h=>q24.2 (by have hi':i=⟨5,by omega⟩:=Fin.ext h;rwa [hi',hoff4_5] at hcq)
            rcases hds with h|h<;>split_ifs at h<;>omega
    . by_cases hjW:j.val≠1/\j.val≠2/\j.val≠3
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [ceC,spC] at hcq;rw [if_neg hjW.1,if_neg hjW.2.1,if_neg hjW.2.2] at hcq;have hmem:=q51' j hjW.1 hjW.2.1 hjW.2.2;by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          have h0:j.val≠0:=fun h=>he1N.2.2.2.2 (by have hj':j=⟨0,by omega⟩:=Fin.ext h;rwa [hj',hoff4_0] at hcq)
          have hL:j.val≠n - 1:=fun h=>he1N.2.2.2.1 (by have hj':j=⟨n - 1,by omega⟩:=Fin.ext h;rwa [hj',q32] at hcq)
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hi2:i.val=2
          . rw [if_neg hi1,if_pos hi2] at hcq
            have h0:j.val≠0:=fun h=>hnF0 α1 hα1_A0 ((Fin.ext h:j=⟨0,by omega⟩)▸hcq.symm▸hmem)
            rcases hds with h|h<;>split_ifs at h<;>omega
          . have hi3:i.val=3:=by omega
            rw [if_neg hi1,if_neg hi2,if_pos hi3] at hcq;have h4:j.val≠4:=fun h=>q25.1 (by have hj':j=⟨4,by omega⟩:=Fin.ext h;rw [hj',hoff4_4] at hcq;exact hcq.symm)
            rcases hds with h|h<;>split_ifs at h<;>omega
      . rw [cycSub_val hn0,cycSub_val hn0] at hds
        dsimp only [ceC,spC] at hcq;by_cases hi1:i.val=1
        . rw [if_pos hi1] at hcq
          by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact he1N.1 hcq
          by_cases hj2:j.val=2;. rw [if_neg hj1,if_pos hj2] at hcq;exact q2.2.2 hcq.symm
          rcases hds with h|h<;>split_ifs at h<;>omega
        . by_cases hi2:i.val=2
          . rw [if_neg hi1,if_pos hi2] at hcq
            by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact hγ2_ne_α1.symm hcq
            by_cases hj2:j.val=2;. rw [if_neg hj1,if_pos hj2] at hcq;exact hc_f2_ne_α1 hcq.symm
            have hj3:j.val=3:=(by omega);rw [if_neg hj1,if_neg hj2,if_pos hj3] at hcq;exact hγ2_ne_α1.symm hcq
          . have hi3:i.val=3:=(by omega);rw [if_neg hi1,if_neg hi2,if_pos hi3] at hcq
            by_cases hj1:j.val=1;. rw [if_pos hj1] at hcq;exact hγ2_ne_β1.symm hcq
            by_cases hj2:j.val=2;. rw [if_neg hj1,if_pos hj2] at hcq;exact hc_f2_ne_β1 hcq.symm
            have hj3:j.val=3:=(by omega);rw [if_neg hj1,if_neg hj2,if_pos hj3] at hcq;exact hγ2_ne_β1.symm hcq
theorem c4cs {n:ℕ} {hn:7<=n} (I:CLI n hn)
    (h01:Disjoint (I.A ⟨0,by omega⟩) (I.A ⟨1,by omega⟩))
    (_h23:Disjoint (I.A ⟨2,by omega⟩) (I.A ⟨3,by omega⟩)) :
    ∃ ceC spC:Fin n->Fin 10,VCy hn I.Se' I.Sf' ceC spC:=by
  have hn0:0<n:=by omega
  by_cases hb1:(I.A ⟨0,by omega⟩∩I.Sf' ⟨1,by omega⟩).Nonempty
  . exact c4c1 I h01 hb1
  have h0f1:Disjoint (I.A ⟨0,by omega⟩) (I.Sf' ⟨1,by omega⟩) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hb1)
  by_cases hb2:(I.A ⟨0,by omega⟩∩I.Sf' ⟨2,by omega⟩).Nonempty
  . exact c4c2 I h01 h0f1 hb2
  have h0f2:Disjoint (I.A ⟨0,by omega⟩) (I.Sf' ⟨2,by omega⟩) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hb2)
  by_cases hb3:I.A ⟨1,by omega⟩=I.A ⟨2,by omega⟩
  . exact c4c3 I hb3
  have hex_α2:∃ α2∈I.A ⟨1,by omega⟩,α2∉I.A ⟨2,by omega⟩:=by
    by_contra hall;push Not at hall
    exact hb3 (eq_of_subset_of_card_le hall (by rw [I.hAC,I.hAC]))
  obtain ⟨α2,hα2_A1,hα2_notA2⟩:=hex_α2;have hα2_Se3:α2∈I.Se' ⟨3,by omega⟩:=by
    have hp:cPr hn0 ⟨3,by omega⟩=⟨2,by omega⟩:=Fin.ext (by rw [cycPrev_val];simp)
    rw [I.hSeE,hp];exact mem_sdiff.mpr ⟨mem_univ _,by
      simp [hα2_notA2,disjoint_left.mp I.hA13 hα2_A1]⟩
  by_cases hb4:(I.A ⟨0,by omega⟩∩I.A ⟨3,by omega⟩).Nonempty
  . exact c4c4 I h01 h0f1 h0f2 α2 hα2_A1 hα2_Se3 hb4
  have h03d:Disjoint (I.A ⟨0,by omega⟩) (I.A ⟨3,by omega⟩) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hb4)
  exact c4c5 I h01 h0f1 h0f2 h03d
theorem c4LC {n:ℕ} {hn:7<=n} (I:CLI n hn) :
    ∃ ceC spC:Fin n->Fin 10,VCy hn I.Se' I.Sf' ceC spC:=by
  have hle:(I.A ⟨0,by omega⟩∩I.A ⟨1,by omega⟩).card<=2:=by
    have:=card_le_card (inter_subset_left (s₁:=I.A ⟨0,by omega⟩) (s₂:=I.A ⟨1,by omega⟩))
    rw [I.hAC] at this;exact this
  by_cases ht2:(I.A ⟨0,by omega⟩∩I.A ⟨1,by omega⟩).card=2
  . exact c4a I ht2
  . by_cases ht1:(I.A ⟨0,by omega⟩∩I.A ⟨1,by omega⟩).card=1
    . exact c4b I ht1
    . have h01:Disjoint (I.A ⟨0,by omega⟩) (I.A ⟨1,by omega⟩) :=
        disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
      let IR:=rCI I;have hleR:(IR.A ⟨0,by omega⟩∩IR.A ⟨1,by omega⟩).card<=2:=by
        have:=card_le_card (inter_subset_left (s₁:=IR.A ⟨0,by omega⟩) (s₂:=IR.A ⟨1,by omega⟩))
        rw [IR.hAC] at this;exact this
      by_cases ht2R:(IR.A ⟨0,by omega⟩∩IR.A ⟨1,by omega⟩).card=2
      . obtain ⟨ce_r,sp_r,hr⟩:=c4a IR ht2R
        exact vR I hr
      . by_cases ht1R:(IR.A ⟨0,by omega⟩∩IR.A ⟨1,by omega⟩).card=1
        . obtain ⟨ce_r,sp_r,hr⟩:=c4b IR ht1R
          exact vR I hr
        . have hR01:Disjoint (IR.A ⟨0,by omega⟩) (IR.A ⟨1,by omega⟩) :=
            disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
          have h23:Disjoint (I.A ⟨2,by omega⟩) (I.A ⟨3,by omega⟩):=by
            have h0:rIx hn ⟨0,by omega⟩=⟨3,by omega⟩:=Fin.ext (by rw [revIdx_val];simp)
            have h1:rIx hn ⟨1,by omega⟩=⟨2,by omega⟩:=Fin.ext (by rw [revIdx_val];simp)
            dsimp [IR,rCI] at hR01;rw [h0,h1] at hR01;exact hR01.symm
          exact c4cs I h01 h23
theorem c4Ex
    {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} (hn:7<=n)
    (hrg:∀ x:V,G.degree x=3)
    (v:Fin n->V) (geom:SCG G hn v)
    (ψ0':(GP G geom).edgeSet->Fin 10)
    (hψ0':SEC (GP G geom) ψ0') :
    ∃ c:G.edgeSet->Fin 10,SEC G c:=by
  let F:=bGPF G geom hrg ψ0' hψ0';obtain ⟨ceC,spC,hval⟩:=c4LC F.toCycleListInput;exact lCyG G hn v geom ψ0' F ceC spC hval
theorem c4SI
    {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} (hn:7<=n)
    (hrg:∀ x:V,G.degree x=3)
    (hgirth:HGAL G n)
    (v:Fin n->V)
    (hv_inj:Function.Injective v)
    (hv_adj:∀ i:Fin n,G.Adj (v i) (v (cNx (by omega) i)))
    (q186:∀ (W:Type) [Fintype W] [DecidableEq W] (G':SimpleGraph W) [DecidableRel G'.Adj],
      Fintype.card W<Fintype.card V->(∀ x:W,G'.degree x<=3) ->
      ∃ c:G'.edgeSet->Fin 10,SEC G' c) :
    ∃ c:G.edgeSet->Fin 10,SEC G c:=by
  let geom:=bSCG G hn hrg hgirth v hv_inj hv_adj;obtain ⟨ψ0',hψ0'⟩:=q186 (GPV geom) (GP G geom)
    (GPcl G geom) (GPd3 G geom hrg)
  exact c4Ex G hn hrg v geom ψ0' hψ0'
end C7M
end BlockCase4
namespace BlockDriver
namespace Drv
open SimpleGraph Finset
def SEC {V:Type*} (G:SimpleGraph V) {m:ℕ} (c:G.edgeSet->Fin m):Prop :=
  ∀ e f:G.edgeSet,e≠f->c e=c f ->
    ∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y
def HGAL {V:Type*} (G:SimpleGraph V) (n:ℕ):Prop :=
  ∀ (k:ℕ) (_hk:3<=k),k<n ->
    ∀ w:Fin k->V,Function.Injective w ->
      ¬ (∀ i:Fin k,G.Adj (w i) (w ⟨(i.val+1) % k,Nat.mod_lt _ (by omega)⟩))
private lemma cIE {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (w:V) :
    (univ.filter (fun f:G.edgeSet=>w∈(f:Sym2 V))).card<=G.degree w:=by
  classical
  rw [←G.card_neighborFinset_eq_degree];refine card_le_card_of_injOn
    (fun f=>if h:w∈(f:Sym2 V) then (Sym2.mem_iff_exists.mp h).choose else w) ?_ ?_
  . intro f hf
    have hw:w∈(f:Sym2 V):=(mem_filter.mp hf).2;dsimp only;rw [dif_pos hw];have hspec:=(Sym2.mem_iff_exists.mp hw).choose_spec;have had:G.Adj w (Sym2.mem_iff_exists.mp hw).choose:=by have h:=f.2;rw [hspec] at h;exact h
    exact (G.mem_neighborFinset _ _).mpr had
  . intro f1 hf1 f2 hf2 heq
    have hw1:w∈(f1:Sym2 V):=(mem_filter.mp hf1).2;have hw2:w∈(f2:Sym2 V):=(mem_filter.mp hf2).2;dsimp only at heq;rw [dif_pos hw1,dif_pos hw2] at heq;have h1:=(Sym2.mem_iff_exists.mp hw1).choose_spec;have h2:=(Sym2.mem_iff_exists.mp hw2).choose_spec;exact Subtype.ext (by rw [h1,h2,heq])
theorem scD2 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (hΔ:∀ x:V,G.degree x<=2) :
    ∃ c:G.edgeSet->Fin 5,SEC G c:=by
  classical
  let conf:G.edgeSet->G.edgeSet->Prop:=fun e f =>
    e≠f/\∃ x∈(e:Sym2 V),∃ y∈(f:Sym2 V),x=y\/G.Adj x y
  have hsym:∀ e f,conf e f->conf f e:=fun e f ⟨hne,x,hx,y,hy,hxy⟩ =>
    ⟨hne.symm,y,hy,x,hx,hxy.imp Eq.symm (fun h=>h.symm)⟩
  have hdeg:∀ e:G.edgeSet,(univ.filter (conf e)).card<5:=by
    intro e;let p:=(e:Sym2 V).out;have hp:s(p.1,p.2)=(e:Sym2 V):=Quot.out_eq _;have had:G.Adj p.1 p.2:=by have h:=e.2;rwa [←hp] at h
    let N:Finset V:=(G.neighborFinset p.1 \ {p.2})∪(G.neighborFinset p.2 \ {p.1});have hN_card:N.card<=2:=by
      have h1:(G.neighborFinset p.1 \ {p.2}).card<=1:=by
        have hm:p.2∈G.neighborFinset p.1:=(G.mem_neighborFinset _ _).mpr had;have hsub:{p.2}⊆G.neighborFinset p.1:=singleton_subset_iff.mpr hm;rw [card_sdiff,inter_eq_left.mpr hsub,card_singleton,G.card_neighborFinset_eq_degree];have:=hΔ p.1;omega
      have h2:(G.neighborFinset p.2 \ {p.1}).card<=1:=by
        have hm:p.1∈G.neighborFinset p.2:=(G.mem_neighborFinset _ _).mpr had.symm;have hsub:{p.1}⊆G.neighborFinset p.2:=singleton_subset_iff.mpr hm;rw [card_sdiff,inter_eq_left.mpr hsub,card_singleton,G.card_neighborFinset_eq_degree];have:=hΔ p.2;omega
      exact (card_union_le _ _).trans (by omega)
    have hsub:univ.filter (conf e) ⊆
        N.biUnion (fun w=>univ.filter (fun f:G.edgeSet=>w∈(f:Sym2 V))):=by
      intro f hf;rcases (mem_filter.mp hf).2 with ⟨hef,x,hx,y,hy,hxy⟩;rw [←hp] at hx;have hne_f:(f:Sym2 V)≠s(p.1,p.2):=fun h=>hef (Subtype.ext (hp▸h).symm)
      have helper:∀ (a b:V),G.Adj a b->(f:Sym2 V)≠s(a,b) ->
          (y=a\/G.Adj a y)->∃ w∈(G.neighborFinset a \ {b})∪(G.neighborFinset b \ {a}),w∈(f:Sym2 V):=by
        intro a b hab hne' hor;rcases hor with hya|hay
        . rw [hya] at hy;obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp hy
          have haw:G.Adj a w:=by have h:=f.2;rw [hw] at h;exact h
          have hwb:w≠b:=fun h=>hne' (by rw [hw,h])
          exact ⟨w,mem_union_left _ (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr haw,by simp [hwb]⟩),
            by rw [hw];exact Sym2.mem_mk_right _ _⟩
        . by_cases hyb:y=b
          . rw [hyb] at hy
            obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp hy;have hbw:G.Adj b w:=by have h:=f.2;rw [hw] at h;exact h
            have hwa:w≠a:=fun h=>hne' (by rw [hw,h,Sym2.eq_swap])
            exact ⟨w,mem_union_right _ (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hbw,by simp [hwa]⟩),
              by rw [hw];exact Sym2.mem_mk_right _ _⟩
          . exact ⟨y,mem_union_left _ (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hay,by simp [hyb]⟩),hy⟩
      rcases Sym2.mem_iff.mp hx with rfl|rfl
      . obtain ⟨w,hwN,hwf⟩:=helper p.1 p.2 had hne_f (hxy.imp Eq.symm id)
        exact mem_biUnion.mpr ⟨w,hwN,mem_filter.mpr ⟨mem_univ _,hwf⟩⟩
      . obtain ⟨w,hwN,hwf⟩:=helper p.2 p.1 had.symm (by rwa [Sym2.eq_swap]) (hxy.imp Eq.symm id)
        have hwN':w∈N:=by dsimp only [N];rwa [union_comm]
        exact mem_biUnion.mpr ⟨w,hwN',mem_filter.mpr ⟨mem_univ _,hwf⟩⟩
    have hle:(univ.filter (conf e)).card<=4:=by
      calc (univ.filter (conf e)).card
         <=(N.biUnion (fun w=>univ.filter (fun f:G.edgeSet=>w∈(f:Sym2 V)))).card :=
            card_le_card hsub
        _<=∑ w∈N,(univ.filter (fun f:G.edgeSet=>w∈(f:Sym2 V))).card:=card_biUnion_le
        _<=∑ _w∈N,2:=sum_le_sum fun w _=>(cIE G w).trans (hΔ w)
        _=N.card * 2:=by simp
        _<=4:=by omega
    omega
  have hirr:∀ e,¬ conf e e:=fun e h=>h.1 rfl
  suffices h:∀ (S:Finset G.edgeSet),
      ∃ c:G.edgeSet->Fin 5,∀ a∈S,∀ b∈S,conf a b->c a≠c b by
    obtain ⟨c,hc⟩:=h univ;refine ⟨c,fun e f hef hcq x hx y hy=>?_⟩
    by_contra hbad
    have hor:x=y\/G.Adj x y:=by tauto
    exact hc e (mem_univ _) f (mem_univ _) ⟨hef,x,hx,y,hy,hor⟩ hcq
  intro S;induction S using Finset.induction_on with
 |empty=>exact ⟨fun _=>0,by simp⟩
 |@insert x s hx ih =>
      obtain ⟨c,hc⟩:=ih;let used:Finset (Fin 5):=(s.filter (conf x)).image c;have hcard:used.card<5:=by
        have h1:used.card<=(s.filter (conf x)).card:=card_image_le;have h2:(s.filter (conf x)).card<=(univ.filter (conf x)).card :=
          card_le_card (filter_subset_filter _ (subset_univ _))
        exact lt_of_le_of_lt (h1.trans h2) (hdeg x)
      have hne:(univ \ used).Nonempty:=by
        rw [nonempty_iff_ne_empty];intro hemp;have hle:=card_le_card (sdiff_eq_empty_iff_subset.mp hemp);rw [card_univ,Fintype.card_fin] at hle;omega
      obtain ⟨col,hcol⟩:=hne;have q37:col∉used:=(mem_sdiff.mp hcol).2;refine ⟨Function.update c x col,?_⟩
      intro a ha b hb hab;rcases mem_insert.mp ha with rfl|has<;>rcases mem_insert.mp hb with rfl|hbs
      . exact absurd hab (hirr _)
      . rw [Function.update_self,Function.update_of_ne (by rintro rfl;exact hx hbs)]
        intro heq;exact q37 (mem_image.mpr ⟨b,mem_filter.mpr ⟨hbs,hab⟩,heq.symm⟩)
      . rw [Function.update_of_ne (by rintro rfl;exact hx has),Function.update_self]
        intro heq;exact q37 (mem_image.mpr ⟨a,mem_filter.mpr ⟨has,hsym a b hab⟩,heq⟩)
      . rw [Function.update_of_ne (by rintro rfl;exact hx has),Function.update_of_ne (by rintro rfl;exact hx hbs)]
        exact hc a has b hbs hab
private lemma cSg {α:Type*} [DecidableEq α] (S T:Finset α) :
    S.card - T.card<=(S \ T).card:=by
  have h1:=card_sdiff_add_card_inter S T;have h2:(S∩T).card<=T.card:=card_le_card inter_subset_right;omega
private lemma exSd {α:Type*} [DecidableEq α] {s t:Finset α}
    (h:t.card<s.card):∃ x∈s,x∉t:=by
  have hpos:0<(s \ t).card:=by have:=cSg s t;omega
  obtain ⟨x,hx⟩:=card_pos.mp hpos;exact ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
theorem scK3 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (hrg:∀ x:V,G.degree x=3)
    (v0 v1 v2:V) (h01:G.Adj v0 v1) (h12:G.Adj v1 v2) (h20:G.Adj v2 v0)
    (hIH:∀ (W:Type) [Fintype W] [DecidableEq W] (G':SimpleGraph W) [DecidableRel G'.Adj],
      Fintype.card W<Fintype.card V->(∀ w:W,G'.degree w<=3) ->
      ∃ c':G'.edgeSet->Fin 10,SEC G' c') :
    ∃ c:G.edgeSet->Fin 10,SEC G c:=by
  classical
  have h01_ne:v0≠v1:=G.ne_of_adj h01;have h12_ne:v1≠v2:=G.ne_of_adj h12;have h20_ne:v2≠v0:=G.ne_of_adj h20;let T:Finset V:={v0,v1,v2};have hv0T:v0∈T:=by simp [T]
  have hv1T:v1∈T:=by simp [T]
  have hv2T:v2∈T:=by simp [T]
  let G_out:SimpleGraph {x:V // x∉T}:=G.induce {x:V|x∉T};have q187:Fintype.card {x:V // x∉T}<Fintype.card V:=by
    rw [Fintype.card_subtype_compl];have hpos:0<Fintype.card {x:V // x∈T}:=Fintype.card_pos_iff.mpr ⟨⟨v0,hv0T⟩⟩;have hle:Fintype.card {x:V // x∈T}<=Fintype.card V:=Fintype.card_subtype_le _;omega
  have q188:∀ a:{x:V // x∉T},G_out.degree a<=3:=by
    intro a;rw [←G_out.card_neighborFinset_eq_degree];have himg:(G_out.neighborFinset a).image Subtype.val⊆G.neighborFinset a.val:=by
      intro x hx;obtain ⟨b,hb,rfl⟩:=mem_image.mp hx;exact (G.mem_neighborFinset _ _).mpr ((G_out.mem_neighborFinset _ _).mp hb)
    rw [←card_image_of_injective _ Subtype.val_injective];exact (card_le_card himg).trans (by rw [G.card_neighborFinset_eq_degree,hrg a.val])
  obtain ⟨c_sub,hc_sub⟩:=hIH {x:V // x∉T} G_out q187 q188;have hex_u:∀ (a b c:V),a∈T->b∈T->c∈T->b≠c->G.Adj a b->G.Adj a c ->
      (∀ x∈T,x=a\/x=b\/x=c)->∃! u:V,G.Adj a u/\u∉T:=by
    intro a b c haT hbT hcT hbc hab hac hT_all;have hinter:G.neighborFinset a∩T={b,c}:=by
      ext w;simp only [mem_inter,mem_neighborFinset,mem_insert,mem_singleton]
      constructor
      . rintro ⟨haw,hwT⟩
        rcases hT_all w hwT with rfl|rfl|rfl
        . exact absurd haw (G.loopless.irrefl _)
        . exact Or.inl rfl
        . exact Or.inr rfl
      . rintro (rfl|rfl);exact ⟨hab,hbT⟩;exact ⟨hac,hcT⟩
    have hcard1:(G.neighborFinset a \ T).card=1:=by
      have h1:=card_sdiff_add_card_inter (G.neighborFinset a) T;rw [G.card_neighborFinset_eq_degree,hrg a,hinter,card_pair hbc] at h1;omega
    obtain ⟨u,hu_eq⟩:=card_eq_one.mp hcard1;refine ⟨u,?_,fun w ⟨haw,hwT⟩=>?_⟩
    . have hm:u∈G.neighborFinset a \ T:=by rw [hu_eq];exact mem_singleton_self u
      exact ⟨(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hm).1,(mem_sdiff.mp hm).2⟩
    . have hm:w∈G.neighborFinset a \ T:=mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr haw,hwT⟩
      rw [hu_eq] at hm;exact mem_singleton.mp hm
  have hex0:=hex_u v0 v1 v2 hv0T hv1T hv2T h12_ne h01 h20.symm (by intro x hx;simp [T] at hx;exact hx)
  have hex1:=hex_u v1 v0 v2 hv1T hv0T hv2T h20_ne.symm h01.symm h12 (by intro x hx;simp [T] at hx;tauto)
  have hex2:=hex_u v2 v0 v1 hv2T hv0T hv1T h01_ne h20 h12.symm (by intro x hx;simp [T] at hx;tauto)
  let u0:=hex0.choose;have hu0:G.Adj v0 u0/\u0∉T:=hex0.choose_spec.1;have q11:∀ w,G.Adj v0 w->w∉T->w=u0:=fun w h1 h2=>hex0.choose_spec.2 w ⟨h1,h2⟩
  let u1:=hex1.choose;have hu1:G.Adj v1 u1/\u1∉T:=hex1.choose_spec.1;have q12:∀ w,G.Adj v1 w->w∉T->w=u1:=fun w h1 h2=>hex1.choose_spec.2 w ⟨h1,h2⟩
  let u2:=hex2.choose;have hu2:G.Adj v2 u2/\u2∉T:=hex2.choose_spec.1;have q13:∀ w,G.Adj v2 w->w∉T->w=u2:=fun w h1 h2=>hex2.choose_spec.2 w ⟨h1,h2⟩
  let E_H:Finset G.edgeSet:=univ.filter (fun e=>∀ x∈T,x∉(e:Sym2 V))
  let liftE:∀ (e:G.edgeSet),(∀ x∈T,x∉(e:Sym2 V))->G_out.edgeSet:=fun e he=>by
    let p:=(e:Sym2 V).out;have hp:s(p.1,p.2)=(e:Sym2 V):=Quot.out_eq _;have h1:p.1∉T:=fun h=>he p.1 h (hp▸Sym2.mem_mk_left _ _)
    have h2:p.2∉T:=fun h=>he p.2 h (hp▸Sym2.mem_mk_right _ _)
    have had:G.Adj p.1 p.2:=by have h:=e.2;rwa [←hp] at h
    exact ⟨s(⟨p.1,h1⟩,⟨p.2,h2⟩),had⟩
  have q62:∀ (e:G.edgeSet) (he:∀ x∈T,x∉(e:Sym2 V)) (z:{x:V // x∉T}),
      z∈(liftE e he:Sym2 {x:V // x∉T})↔z.val∈(e:Sym2 V):=by
    intro e he z;dsimp only [liftE];have hp:s((e:Sym2 V).out.1,(e:Sym2 V).out.2)=(e:Sym2 V):=Quot.out_eq _;conv_rhs=>rw [←hp]
    simp only [Sym2.mem_iff,Subtype.ext_iff]
  have q31:∀ (e1 e2:G.edgeSet) (h1:∀ x∈T,x∉(e1:Sym2 V)) (h2:∀ x∈T,x∉(e2:Sym2 V)),
      liftE e1 h1=liftE e2 h2->e1=e2:=by
    intro e1 e2 h1 h2 heq;apply Subtype.ext;apply Sym2.ext;intro z
    by_cases hz:z∈T
    . exact iff_of_false (h1 z hz) (h2 z hz)
    . rw [←q62 e1 h1 ⟨z,hz⟩,←q62 e2 h2 ⟨z,hz⟩,heq]
  let c_out:G.edgeSet->Fin 10:=fun e=>if he:∀ x∈T,x∉(e:Sym2 V) then c_sub (liftE e he) else 0
  have hcOS:∀ e1∈E_H,∀ e2∈E_H,e1≠e2->c_out e1=c_out e2 ->
      ∀ x∈(e1:Sym2 V),∀ y∈(e2:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro e1 he1 e2 he2 hne hcq x hx y hy;have h1:=(mem_filter.mp he1).2;have h2:=(mem_filter.mp he2).2;dsimp only [c_out] at hcq;rw [dif_pos h1,dif_pos h2] at hcq;have hxT:x∉T:=fun h=>h1 x h hx;have hyT:y∉T:=fun h=>h2 y h hy
    have hst:=hc_sub _ _ (fun h=>hne (q31 e1 e2 h1 h2 h)) hcq
      ⟨x,hxT⟩ ((q62 e1 h1 _).mpr hx) ⟨y,hyT⟩ ((q62 e2 h2 _).mpr hy)
    exact ⟨fun h=>hst.1 (Subtype.ext h),hst.2⟩
  let E_inc:V->Finset G.edgeSet:=fun w=>E_H.filter (fun e=>w∈(e:Sym2 V))
  have q90:∀ w:V,(E_inc w).card<=(G.neighborFinset w \ T).card:=by
    intro w;refine card_le_card_of_injOn
      (fun e=>if h:w∈(e:Sym2 V) then (Sym2.mem_iff_exists.mp h).choose else w) ?_ ?_
    . intro e he
      have hw:w∈(e:Sym2 V):=(mem_filter.mp he).2;dsimp only;rw [dif_pos hw];have hspec:=(Sym2.mem_iff_exists.mp hw).choose_spec;have had:G.Adj w (Sym2.mem_iff_exists.mp hw).choose:=by have h:=e.2;rw [hspec] at h;exact h
      have hnotT:(Sym2.mem_iff_exists.mp hw).choose∉T:=fun hT =>
        (mem_filter.mp (mem_filter.mp he).1).2 _ hT
          (Eq.mp (congrArg (fun (s:Sym2 V)=>(Sym2.mem_iff_exists.mp hw).choose∈s) hspec.symm)
            (Sym2.mem_mk_right w _))
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr had,hnotT⟩
    . intro e1 he1 e2 he2 heq
      have hw1:=(mem_filter.mp he1).2;have hw2:=(mem_filter.mp he2).2;dsimp only at heq;rw [dif_pos hw1,dif_pos hw2] at heq;exact Subtype.ext (by rw [(Sym2.mem_iff_exists.mp hw1).choose_spec,(Sym2.mem_iff_exists.mp hw2).choose_spec,heq])
  have q91:∀ {a u:V},a∈T->G.Adj a u->(G.neighborFinset u \ T).card<=2:=by
    intro a u haT hau;have hmem:a∈G.neighborFinset u∩T:=mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hau.symm,haT⟩;have h1:=card_sdiff_add_card_inter (G.neighborFinset u) T;have hpos:1<=(G.neighborFinset u∩T).card:=one_le_card.mpr ⟨a,hmem⟩;rw [G.card_neighborFinset_eq_degree,hrg u] at h1;omega
  let E_conf:G.edgeSet->Finset G.edgeSet:=fun e =>
    E_H.filter (fun f=>∃ x∈(e:Sym2 V),∃ y∈(f:Sym2 V),x=y\/G.Adj x y)
  let S_of:G.edgeSet->Finset (Fin 10):=fun e=>univ \ ((E_conf e).image c_out)
  have hSf_ge4:∀ (a u:V) (haT:a∈T) (hau:G.Adj a u)
      (huniq:∀ w,G.Adj a w->w∉T->w=u),
      4<=(S_of ⟨s(a,u),hau⟩).card:=by
    intro a u haT hau huniq;have hsub:E_conf ⟨s(a,u),hau⟩⊆(G.neighborFinset u \ T).biUnion E_inc:=by
      intro f hf;rcases mem_filter.mp hf with ⟨hfH,x,hx,y,hy,hxy⟩;have hyT:y∉T:=fun h=>(mem_filter.mp hfH).2 y h hy
      have hu_or:u∈(f:Sym2 V)\/G.Adj u y:=by
        rcases Sym2.mem_iff.mp hx with rfl|rfl
        . rcases hxy with rfl|had
          . exact absurd haT hyT
          . left;rwa [←huniq y had hyT]
        . rcases hxy with rfl|had;exact Or.inl hy;exact Or.inr had
      rcases hu_or with huf|had
      . obtain ⟨w,hw⟩:=Sym2.mem_iff_exists.mp huf
        have huw:G.Adj u w:=by have h:=f.2;rw [hw] at h;exact h
        have hwT:w∉T:=fun h=>(mem_filter.mp hfH).2 w h (by rw [hw];exact Sym2.mem_mk_right _ _)
        exact mem_biUnion.mpr ⟨w,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr huw,hwT⟩,
          mem_filter.mpr ⟨hfH,by rw [hw];exact Sym2.mem_mk_right _ _⟩⟩
      . exact mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr had,hyT⟩,
          mem_filter.mpr ⟨hfH,hy⟩⟩
    have hcard:(E_conf ⟨s(a,u),hau⟩).card<=6:=by
      calc (E_conf ⟨s(a,u),hau⟩).card
         <=((G.neighborFinset u \ T).biUnion E_inc).card:=card_le_card hsub
        _<=∑ w∈G.neighborFinset u \ T,(E_inc w).card:=card_biUnion_le
        _<=∑ _w∈G.neighborFinset u \ T,3:=sum_le_sum fun w _ =>
            (q90 w).trans ((card_le_card sdiff_subset).trans
              (by rw [G.card_neighborFinset_eq_degree,hrg w]))
        _=(G.neighborFinset u \ T).card * 3:=by simp
        _<=6:=by have:=q91 haT hau;omega
    have himg:=card_image_le (f:=c_out) (s:=E_conf ⟨s(a,u),hau⟩);dsimp only [S_of];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  have hSe_ge6:∀ (a b ua ub:V) (haT:a∈T) (hbT:b∈T) (hab:G.Adj a b)
      (hau:G.Adj a ua) (hbu:G.Adj b ub)
      (hu_a:∀ w,G.Adj a w->w∉T->w=ua) (hu_b:∀ w,G.Adj b w->w∉T->w=ub),
      6<=(S_of ⟨s(a,b),hab⟩).card:=by
    intro a b ua ub haT hbT hab hau hbu hu_a hu_b;have hsub:E_conf ⟨s(a,b),hab⟩⊆E_inc ua∪E_inc ub:=by
      intro f hf;rcases mem_filter.mp hf with ⟨hfH,x,hx,y,hy,hxy⟩;have hyT:y∉T:=fun h=>(mem_filter.mp hfH).2 y h hy
      rcases Sym2.mem_iff.mp hx with rfl|rfl
      . rcases hxy with rfl|had
        . exact absurd haT hyT
        . exact mem_union_left _ (mem_filter.mpr ⟨hfH,hu_a y had hyT▸hy⟩)
      . rcases hxy with rfl|had
        . exact absurd hbT hyT
        . exact mem_union_right _ (mem_filter.mpr ⟨hfH,hu_b y had hyT▸hy⟩)
    have hcard:(E_conf ⟨s(a,b),hab⟩).card<=4:=by
      have h1:=card_le_card hsub;have h2:=card_union_le (E_inc ua) (E_inc ub);have h3:=(q90 ua).trans (q91 haT hau);have h4:=(q90 ub).trans (q91 hbT hbu);omega
    have himg:=card_image_le (f:=c_out) (s:=E_conf ⟨s(a,b),hab⟩);dsimp only [S_of];rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin];omega
  let sp0:G.edgeSet:=⟨s(v0,u0),hu0.1⟩;let sp1:G.edgeSet:=⟨s(v1,u1),hu1.1⟩;let sp2:G.edgeSet:=⟨s(v2,u2),hu2.1⟩;let ce0:G.edgeSet:=⟨s(v0,v1),h01⟩;let ce1:G.edgeSet:=⟨s(v1,v2),h12⟩;let ce2:G.edgeSet:=⟨s(v2,v0),h20⟩;have hS_sp0:4<=(S_of sp0).card:=hSf_ge4 v0 u0 hv0T hu0.1 q11;have hS_sp1:4<=(S_of sp1).card:=hSf_ge4 v1 u1 hv1T hu1.1 q12;have hS_sp2:4<=(S_of sp2).card:=hSf_ge4 v2 u2 hv2T hu2.1 q13;have hS_ce0:6<=(S_of ce0).card:=hSe_ge6 v0 v1 u0 u1 hv0T hv1T h01 hu0.1 hu1.1 q11 q12;have hS_ce1:6<=(S_of ce1).card:=hSe_ge6 v1 v2 u1 u2 hv1T hv2T h12 hu1.1 hu2.1 q12 q13;have hS_ce2:6<=(S_of ce2).card:=hSe_ge6 v2 v0 u2 u0 hv2T hv0T h20 hu2.1 hu0.1 q13 q11;obtain ⟨cf0,hcf0⟩:=card_pos.mp (by omega:0<(S_of sp0).card)
  obtain ⟨cf1,hcf1,hcf1_n⟩:=exSd (s:=S_of sp1) (t:={cf0}) (by simp;omega)
  obtain ⟨cf2,hcf2,hcf2_n⟩:=exSd (s:=S_of sp2) (t:={cf0,cf1})
    (by have:=card_insert_le cf0 {cf1};rw [card_singleton] at this;omega)
  obtain ⟨ce0c,hce0c,hce0c_n⟩:=exSd (s:=S_of ce0) (t:={cf0,cf1,cf2})
    (by have h1:=card_insert_le cf0 {cf1,cf2};have h2:=card_insert_le cf1 {cf2};rw [card_singleton] at h2;omega)
  obtain ⟨ce1c,hce1c,hce1c_n⟩:=exSd (s:=S_of ce1) (t:={cf0,cf1,cf2,ce0c})
    (by have h1:=card_insert_le cf0 {cf1,cf2,ce0c};have h2:=card_insert_le cf1 {cf2,ce0c};have h3:=card_insert_le cf2 {ce0c};rw [card_singleton] at h3;omega)
  obtain ⟨ce2c,hce2c,hce2c_n⟩:=exSd (s:=S_of ce2) (t:={cf0,cf1,cf2,ce0c,ce1c})
    (by have h1:=card_insert_le cf0 {cf1,cf2,ce0c,ce1c};have h2:=card_insert_le cf1 {cf2,ce0c,ce1c};have h3:=card_insert_le cf2 {ce0c,ce1c};have h4:=card_insert_le ce0c {ce1c};rw [card_singleton] at h4;omega)
  simp only [mem_insert,mem_singleton,not_or] at hcf1_n hcf2_n hce0c_n hce1c_n hce2c_n;have hclass:∀ e:G.edgeSet,e∈E_H\/e=sp0\/e=sp1\/e=sp2\/e=ce0\/e=ce1\/e=ce2:=by
    intro e;by_cases heH:e∈E_H
    . exact Or.inl heH
    . right
      have hnt:∃ x∈T,x∈(e:Sym2 V):=by
        by_contra hall;push Not at hall;exact heH (mem_filter.mpr ⟨mem_univ _,hall⟩)
      obtain ⟨x,hxT,hxe⟩:=hnt;obtain ⟨y,hy⟩:=Sym2.mem_iff_exists.mp hxe;have had:G.Adj x y:=by have h:=e.2;rw [hy] at h;exact h
      simp only [T,mem_insert,mem_singleton] at hxT;rcases hxT with rfl|rfl|rfl
      . by_cases hyT:y∈T
        . simp only [T,mem_insert,mem_singleton] at hyT
          rcases hyT with rfl|rfl|rfl
          . exact absurd had (G.loopless.irrefl _)
          . right;right;right;left;exact Subtype.ext hy
          . right;right;right;right;right;exact Subtype.ext (by rw [hy,Sym2.eq_swap])
        . left;exact Subtype.ext (by rw [hy,q11 y had hyT])
      . by_cases hyT:y∈T
        . simp only [T,mem_insert,mem_singleton] at hyT
          rcases hyT with rfl|rfl|rfl
          . right;right;right;left;exact Subtype.ext (by rw [hy,Sym2.eq_swap])
          . exact absurd had (G.loopless.irrefl _)
          . right;right;right;right;left;exact Subtype.ext hy
        . right;left;exact Subtype.ext (by rw [hy,q12 y had hyT])
      . by_cases hyT:y∈T
        . simp only [T,mem_insert,mem_singleton] at hyT
          rcases hyT with rfl|rfl|rfl
          . right;right;right;right;right;exact Subtype.ext hy
          . right;right;right;right;left;exact Subtype.ext (by rw [hy,Sym2.eq_swap])
          . exact absurd had (G.loopless.irrefl _)
        . right;right;left;exact Subtype.ext (by rw [hy,q13 y had hyT])
  have hsp0_notH:sp0∉E_H:=fun h=>(mem_filter.mp h).2 v0 hv0T (Sym2.mem_mk_left _ _)
  have hsp1_notH:sp1∉E_H:=fun h=>(mem_filter.mp h).2 v1 hv1T (Sym2.mem_mk_left _ _)
  have hsp2_notH:sp2∉E_H:=fun h=>(mem_filter.mp h).2 v2 hv2T (Sym2.mem_mk_left _ _)
  have hce0_notH:ce0∉E_H:=fun h=>(mem_filter.mp h).2 v0 hv0T (Sym2.mem_mk_left _ _)
  have hce1_notH:ce1∉E_H:=fun h=>(mem_filter.mp h).2 v1 hv1T (Sym2.mem_mk_left _ _)
  have hce2_notH:ce2∉E_H:=fun h=>(mem_filter.mp h).2 v2 hv2T (Sym2.mem_mk_left _ _)
  have hne_01:sp0≠sp1:=fun h=>by rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1,_⟩|⟨h1,_⟩;exact h01_ne h1;exact hu1.2 (h1▸hv0T)
  have hne_02:sp0≠sp2:=fun h=>by rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1,_⟩|⟨h1,_⟩;exact h20_ne.symm h1;exact hu2.2 (h1▸hv0T)
  have hne_12:sp1≠sp2:=fun h=>by rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1,_⟩|⟨h1,_⟩;exact h12_ne h1;exact hu2.2 (h1▸hv1T)
  have q26:∀ (a u x y:V) (huT:u∉T) (hxT:x∈T) (hyT:y∈T) (h1:G.Adj a u) (h2:G.Adj x y),
      (⟨s(a,u),h1⟩:G.edgeSet)≠⟨s(x,y),h2⟩:=fun a u x y huT hxT hyT h1 h2 h=>by
    have hval:s(a,u)=s(x,y):=congrArg Subtype.val h;have hm:u∈s(x,y):=hval▸Sym2.mem_mk_right a u;rcases Sym2.mem_iff.mp hm with rfl|rfl;exact huT hxT;exact huT hyT
  have q189:ce0≠ce1:=fun h=>by rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1,_⟩|⟨h1,h2⟩;exact h01_ne h1;exact h20_ne.symm h1
  have q190:ce0≠ce2:=fun h=>by rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1,_⟩|⟨_,h2⟩;exact h20_ne.symm h1;exact h12_ne h2
  have q191:ce1≠ce2:=fun h=>by rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1,_⟩|⟨h1,_⟩;exact h12_ne h1;exact h01_ne h1.symm
  let c:G.edgeSet->Fin 10:=fun e =>
    if e=sp0 then cf0 else if e=sp1 then cf1 else if e=sp2 then cf2
    else if e=ce0 then ce0c else if e=ce1 then ce1c else if e=ce2 then ce2c
    else c_out e
  have hc_out:∀ e∈E_H,c e=c_out e:=fun e heH=>by
    dsimp only [c];repeat rw [if_neg (fun h=>by subst h;contradiction)]
  have hc_sp0:c sp0=cf0:=if_pos rfl;have hc_sp1:c sp1=cf1:=by dsimp only [c];rw [if_neg hne_01.symm,if_pos rfl]
  have hc_sp2:c sp2=cf2:=by dsimp only [c];rw [if_neg hne_02.symm,if_neg hne_12.symm,if_pos rfl]
  have hc_ce0:c ce0=ce0c:=by
    dsimp only [c];rw [if_neg (q26 _ _ _ _ hu0.2 hv0T hv1T _ _).symm,
      if_neg (q26 _ _ _ _ hu1.2 hv0T hv1T _ _).symm,if_neg (q26 _ _ _ _ hu2.2 hv0T hv1T _ _).symm,if_pos rfl]
  have hc_ce1:c ce1=ce1c:=by
    dsimp only [c];rw [if_neg (q26 _ _ _ _ hu0.2 hv1T hv2T _ _).symm,
      if_neg (q26 _ _ _ _ hu1.2 hv1T hv2T _ _).symm,if_neg (q26 _ _ _ _ hu2.2 hv1T hv2T _ _).symm,
      if_neg q189.symm,if_pos rfl]
  have hc_ce2:c ce2=ce2c:=by
    dsimp only [c];rw [if_neg (q26 _ _ _ _ hu0.2 hv2T hv0T _ _).symm,
      if_neg (q26 _ _ _ _ hu1.2 hv2T hv0T _ _).symm,if_neg (q26 _ _ _ _ hu2.2 hv2T hv0T _ _).symm,
      if_neg q190.symm,if_neg q191.symm,if_pos rfl]
  have q16:∀ (e:G.edgeSet) (col:Fin 10),col∈S_of e->∀ f∈E_H,col=c_out f ->
      ∀ x∈(e:Sym2 V),∀ y∈(f:Sym2 V),x≠y/\¬ G.Adj x y:=by
    intro e col hcol f hfH hcq x hx y hy;have hnt:col∉(E_conf e).image c_out:=(mem_sdiff.mp hcol).2;exact ⟨fun h=>hnt (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,x,hx,y,hy,Or.inl h⟩,hcq.symm⟩),
           fun h=>hnt (mem_image.mpr ⟨f,mem_filter.mpr ⟨hfH,x,hx,y,hy,Or.inr h⟩,hcq.symm⟩)⟩
  refine ⟨c,?_⟩
  intro e1 e2 hne hcq x hx y hy;rcases hclass e1 with h1H|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hclass e2 with h2H|rfl|rfl|rfl|rfl|rfl|rfl
  . rw [hc_out e1 h1H,hc_out e2 h2H] at hcq;exact hcOS e1 h1H e2 h2H hne hcq x hx y hy
  . rw [hc_out e1 h1H,hc_sp0] at hcq;have h:=q16 sp0 cf0 hcf0 e1 h1H hcq.symm y hy x hx;exact ⟨h.1.symm,fun h'=>h.2 h'.symm⟩
  . rw [hc_out e1 h1H,hc_sp1] at hcq;have h:=q16 sp1 cf1 hcf1 e1 h1H hcq.symm y hy x hx;exact ⟨h.1.symm,fun h'=>h.2 h'.symm⟩
  . rw [hc_out e1 h1H,hc_sp2] at hcq;have h:=q16 sp2 cf2 hcf2 e1 h1H hcq.symm y hy x hx;exact ⟨h.1.symm,fun h'=>h.2 h'.symm⟩
  . rw [hc_out e1 h1H,hc_ce0] at hcq;have h:=q16 ce0 ce0c hce0c e1 h1H hcq.symm y hy x hx;exact ⟨h.1.symm,fun h'=>h.2 h'.symm⟩
  . rw [hc_out e1 h1H,hc_ce1] at hcq;have h:=q16 ce1 ce1c hce1c e1 h1H hcq.symm y hy x hx;exact ⟨h.1.symm,fun h'=>h.2 h'.symm⟩
  . rw [hc_out e1 h1H,hc_ce2] at hcq;have h:=q16 ce2 ce2c hce2c e1 h1H hcq.symm y hy x hx;exact ⟨h.1.symm,fun h'=>h.2 h'.symm⟩
  . rw [hc_sp0,hc_out e2 h2H] at hcq;exact q16 sp0 cf0 hcf0 e2 h2H hcq x hx y hy
  all_goals first
   |exact absurd rfl hne
   |(rw [hc_sp1,hc_out e2 h2H] at hcq;exact q16 sp1 cf1 hcf1 e2 h2H hcq x hx y hy)
   |(rw [hc_sp2,hc_out e2 h2H] at hcq;exact q16 sp2 cf2 hcf2 e2 h2H hcq x hx y hy)
   |(rw [hc_ce0,hc_out e2 h2H] at hcq;exact q16 ce0 ce0c hce0c e2 h2H hcq x hx y hy)
   |(rw [hc_ce1,hc_out e2 h2H] at hcq;exact q16 ce1 ce1c hce1c e2 h2H hcq x hx y hy)
   |(rw [hc_ce2,hc_out e2 h2H] at hcq;exact q16 ce2 ce2c hce2c e2 h2H hcq x hx y hy)
   |(simp only [hc_sp0,hc_sp1,hc_sp2,hc_ce0,hc_ce1,hc_ce2] at hcq;exfalso;
       first|exact hcf1_n hcq.symm|exact hcf1_n hcq|exact hcf2_n.1 hcq.symm|exact hcf2_n.1 hcq
            |exact hcf2_n.2 hcq.symm|exact hcf2_n.2 hcq|exact hce0c_n.1 hcq.symm|exact hce0c_n.1 hcq
            |exact hce0c_n.2.1 hcq.symm|exact hce0c_n.2.1 hcq|exact hce0c_n.2.2 hcq.symm|exact hce0c_n.2.2 hcq
            |exact hce1c_n.1 hcq.symm|exact hce1c_n.1 hcq|exact hce1c_n.2.1 hcq.symm|exact hce1c_n.2.1 hcq
            |exact hce1c_n.2.2.1 hcq.symm|exact hce1c_n.2.2.1 hcq|exact hce1c_n.2.2.2 hcq.symm|exact hce1c_n.2.2.2 hcq
            |exact hce2c_n.1 hcq.symm|exact hce2c_n.1 hcq|exact hce2c_n.2.1 hcq.symm|exact hce2c_n.2.1 hcq
            |exact hce2c_n.2.2.1 hcq.symm|exact hce2c_n.2.2.1 hcq|exact hce2c_n.2.2.2.1 hcq.symm|exact hce2c_n.2.2.2.1 hcq
            |exact hce2c_n.2.2.2.2 hcq.symm|exact hce2c_n.2.2.2.2 hcq)
theorem scDc {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (hΔ:∀ z:V,G.degree z<=3)
    (x y:V) (hnt:¬ G.Reachable x y)
    (hIH:∀ (W:Type) [Fintype W] [DecidableEq W] (G':SimpleGraph W) [DecidableRel G'.Adj],
      Fintype.card W<Fintype.card V->(∀ w:W,G'.degree w<=3) ->
      ∃ c':G'.edgeSet->Fin 10,SEC G' c') :
    ∃ c:G.edgeSet->Fin 10,SEC G c:=by
  classical
  let P:V->Prop:=fun z=>G.Reachable x z
  let G1:SimpleGraph {z:V // P z}:=G.induce {z:V|P z};let G2:SimpleGraph {z:V // ¬ P z}:=G.induce {z:V|¬ P z};have hlt1:Fintype.card {z:V // P z}<Fintype.card V:=by
    have hpos:0<Fintype.card {z:V // ¬ P z}:=Fintype.card_pos_iff.mpr ⟨⟨y,hnt⟩⟩;have hsum:=Fintype.card_subtype_compl P;have hle:Fintype.card {z:V // P z}<=Fintype.card V:=Fintype.card_subtype_le _;omega
  have hlt2:Fintype.card {z:V // ¬ P z}<Fintype.card V:=by
    have hpos:0<Fintype.card {z:V // P z}:=Fintype.card_pos_iff.mpr ⟨⟨x,SimpleGraph.Reachable.refl x⟩⟩;have hsum:=Fintype.card_subtype_compl P;have hle:Fintype.card {z:V // P z}<=Fintype.card V:=Fintype.card_subtype_le _;omega
  have hdeg1:∀ a:{z:V // P z},G1.degree a<=3:=fun a=>by
    rw [←G1.card_neighborFinset_eq_degree];have himg:(G1.neighborFinset a).image Subtype.val⊆G.neighborFinset a.val:=by
      intro z hz;obtain ⟨b,hb,rfl⟩:=mem_image.mp hz;exact (G.mem_neighborFinset _ _).mpr ((G1.mem_neighborFinset _ _).mp hb)
    rw [←card_image_of_injective _ Subtype.val_injective];exact (card_le_card himg).trans (by rw [G.card_neighborFinset_eq_degree];exact hΔ a.val)
  have hdeg2:∀ a:{z:V // ¬ P z},G2.degree a<=3:=fun a=>by
    rw [←G2.card_neighborFinset_eq_degree];have himg:(G2.neighborFinset a).image Subtype.val⊆G.neighborFinset a.val:=by
      intro z hz;obtain ⟨b,hb,rfl⟩:=mem_image.mp hz;exact (G.mem_neighborFinset _ _).mpr ((G2.mem_neighborFinset _ _).mp hb)
    rw [←card_image_of_injective _ Subtype.val_injective];exact (card_le_card himg).trans (by rw [G.card_neighborFinset_eq_degree];exact hΔ a.val)
  obtain ⟨c1,hc1⟩:=hIH {z:V // P z} G1 hlt1 hdeg1;obtain ⟨c2,hc2⟩:=hIH {z:V // ¬ P z} G2 hlt2 hdeg2;have q53:∀ {a b:V},G.Adj a b->(P a↔P b):=fun {a b} hab =>
    ⟨fun h=>h.trans hab.reachable,fun h=>h.trans hab.symm.reachable⟩
  let lift1:∀ (e:G.edgeSet),P (e:Sym2 V).out.1->G1.edgeSet:=fun e h1=>by
    let p:=(e:Sym2 V).out;have hp:s(p.1,p.2)=(e:Sym2 V):=Quot.out_eq _;have had:G.Adj p.1 p.2:=by have h:=e.2;rwa [←hp] at h
    exact ⟨s(⟨p.1,h1⟩,⟨p.2,(q53 had).mp h1⟩),had⟩
  let lift2:∀ (e:G.edgeSet),¬ P (e:Sym2 V).out.1->G2.edgeSet:=fun e h1=>by
    let p:=(e:Sym2 V).out;have hp:s(p.1,p.2)=(e:Sym2 V):=Quot.out_eq _;have had:G.Adj p.1 p.2:=by have h:=e.2;rwa [←hp] at h
    exact ⟨s(⟨p.1,h1⟩,⟨p.2,fun h2=>h1 ((q53 had).mpr h2)⟩),had⟩
  have hmem_P:∀ (e:G.edgeSet) (z:V),z∈(e:Sym2 V)->(P z↔P (e:Sym2 V).out.1):=by
    intro e z hz;have hp:s((e:Sym2 V).out.1,(e:Sym2 V).out.2)=(e:Sym2 V):=Quot.out_eq _;have had:G.Adj (e:Sym2 V).out.1 (e:Sym2 V).out.2:=by have h:=e.2;rwa [←hp] at h
    rw [←hp] at hz;rcases Sym2.mem_iff.mp hz with rfl|rfl
    . exact Iff.rfl
    . exact (q53 had).symm
  let c:G.edgeSet->Fin 10:=fun e=>if h:P (e:Sym2 V).out.1 then c1 (lift1 e h) else c2 (lift2 e h)
  refine ⟨c,?_⟩
  intro e1 e2 hne hcq a ha b hb;by_cases h1:P (e1:Sym2 V).out.1<;>by_cases h2:P (e2:Sym2 V).out.1
  . dsimp only [c] at hcq;rw [dif_pos h1,dif_pos h2] at hcq
    have haP:P a:=(hmem_P e1 a ha).mpr h1;have hbP:P b:=(hmem_P e2 b hb).mpr h2;have hml1:∀ (e:G.edgeSet) (he:P (e:Sym2 V).out.1) (w:{u:V // P u}),
        w∈(lift1 e he:Sym2 {u:V // P u})↔w.val∈(e:Sym2 V):=fun e he w=>by
      dsimp only [lift1];have hp:s((e:Sym2 V).out.1,(e:Sym2 V).out.2)=(e:Sym2 V):=Quot.out_eq _;conv_rhs=>rw [←hp]
      simp only [Sym2.mem_iff,Subtype.ext_iff]
    have hne':lift1 e1 h1≠lift1 e2 h2:=fun heq=>hne (by
      apply Subtype.ext;apply Sym2.ext;intro z
      by_cases hz:P z
      . rw [←hml1 e1 h1 ⟨z,hz⟩,←hml1 e2 h2 ⟨z,hz⟩,heq]
      . exact iff_of_false (fun hm=>hz ((hmem_P e1 z hm).mpr h1)) (fun hm=>hz ((hmem_P e2 z hm).mpr h2)))
    have hst:=hc1 _ _ hne' hcq ⟨a,haP⟩ ((hml1 e1 h1 ⟨a,haP⟩).mpr ha) ⟨b,hbP⟩ ((hml1 e2 h2 ⟨b,hbP⟩).mpr hb);exact ⟨fun h=>hst.1 (Subtype.ext h),hst.2⟩
  . have haP:P a:=(hmem_P e1 a ha).mpr h1;have hbP:¬ P b:=fun h=>h2 ((hmem_P e2 b hb).mp h)
    exact ⟨fun h=>hbP (h▸haP),fun had=>hbP ((q53 had).mp haP)⟩
  . have haP:¬ P a:=fun h=>h1 ((hmem_P e1 a ha).mp h);have hbP:P b:=(hmem_P e2 b hb).mpr h2
    exact ⟨fun h=>haP (h.symm▸hbP),fun had=>haP ((q53 had).mpr hbP)⟩
  . dsimp only [c] at hcq;rw [dif_neg h1,dif_neg h2] at hcq
    have haP:¬ P a:=fun h=>h1 ((hmem_P e1 a ha).mp h);have hbP:¬ P b:=fun h=>h2 ((hmem_P e2 b hb).mp h)
    have hml2:∀ (e:G.edgeSet) (he:¬ P (e:Sym2 V).out.1) (w:{u:V // ¬ P u}),
        w∈(lift2 e he:Sym2 {u:V // ¬ P u})↔w.val∈(e:Sym2 V):=fun e he w=>by
      dsimp only [lift2];have hp:s((e:Sym2 V).out.1,(e:Sym2 V).out.2)=(e:Sym2 V):=Quot.out_eq _;conv_rhs=>rw [←hp]
      simp only [Sym2.mem_iff,Subtype.ext_iff]
    have hne':lift2 e1 h1≠lift2 e2 h2:=fun heq=>hne (by
      apply Subtype.ext;apply Sym2.ext;intro z
      by_cases hz:P z
      . exact iff_of_false (fun hm=>h1 ((hmem_P e1 z hm).mp hz)) (fun hm=>h2 ((hmem_P e2 z hm).mp hz))
      . rw [←hml2 e1 h1 ⟨z,hz⟩,←hml2 e2 h2 ⟨z,hz⟩,heq])
    have hst:=hc2 _ _ hne' hcq ⟨a,haP⟩ ((hml2 e1 h1 ⟨a,haP⟩).mpr ha) ⟨b,hbP⟩ ((hml2 e2 h2 ⟨b,hbP⟩).mpr hb);exact ⟨fun h=>hst.1 (Subtype.ext h),hst.2⟩
theorem exSC {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (hdeg2:∀ x:V,2<=G.degree x) :
    ∃ (n:ℕ) (_hn:3<=n),HGAL G n /\
      ∃ v:Fin n->V,Function.Injective v /\
        ∀ i:Fin n,G.Adj (v i) (v ⟨(i.val+1) % n,Nat.mod_lt _ (by omega)⟩):=by
  classical
  have hex_any:∃ k:ℕ,3<=k/\∃ v:Fin k->V,Function.Injective v /\
      ∀ i:Fin k,G.Adj (v i) (v ⟨(i.val+1) % k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩):=by
    let P:ℕ->Prop:=fun m=>∃ f:Fin (m+1)->V,Function.Injective f /\
      ∀ i:Fin m,G.Adj (f ⟨i.val,by omega⟩) (f ⟨i.val+1,by omega⟩)
    let S:Finset ℕ:=(Finset.range (Fintype.card V)).filter P;have h0S:0∈S:=by
      refine mem_filter.mpr ⟨mem_range.mpr Fintype.card_pos,?_⟩
      exact ⟨fun _=>Classical.arbitrary V,fun a b _=>Fin.ext (by omega),fun i=>Fin.elim0 i⟩
    let m:=S.max' ⟨0,h0S⟩;have hmS:m∈S:=max'_mem S ⟨0,h0S⟩;obtain ⟨f,hf_inj,hf_adj⟩:=(mem_filter.mp hmS).2;have hm_max:∀ k,P k->k<=m:=fun k hk=>by
      have hk_lt:k<Fintype.card V:=by
        obtain ⟨g,hg_inj,_⟩:=hk;have:=Fintype.card_le_of_injective g hg_inj
        rw [Fintype.card_fin] at this;omega
      exact le_max' S k (mem_filter.mpr ⟨mem_range.mpr hk_lt,hk⟩)
    let last:=f ⟨m,by omega⟩
    have q125:∀ w,G.Adj last w->∃ j:Fin (m+1),f j=w:=by
      intro w had;by_contra hnt;push Not at hnt;have hPm1:P (m+1):=by
        let f':Fin (m+2)->V:=fun i=>if h:i.val<=m then f ⟨i.val,by omega⟩ else w
        refine ⟨f',?_,?_⟩
        . intro a b hab;dsimp only [f'] at hab
          by_cases ha:a.val<=m<;>by_cases hb:b.val<=m
          . rw [dif_pos ha,dif_pos hb] at hab
            have h1:=congrArg Fin.val (hf_inj hab);exact Fin.ext h1
          . rw [dif_pos ha,dif_neg hb] at hab;exact absurd hab (hnt _)
          . rw [dif_neg ha,dif_pos hb] at hab;exact absurd hab.symm (hnt _)
          . exact Fin.ext (by omega)
        . intro i;dsimp only [f']
          by_cases hi:i.val < m
          . rw [dif_pos (by omega),dif_pos (by omega)];exact hf_adj ⟨i.val,hi⟩
          . have him:i.val=m:=by omega
            rw [dif_pos (by omega),dif_neg (by omega)]
            convert had using 1;exact congrArg f (Fin.ext him)
      have:=hm_max (m+1) hPm1;omega
    have hm_ge1:1<=m:=by
      have hpos:0<(G.neighborFinset last).card:=by rw [G.card_neighborFinset_eq_degree];have:=hdeg2 last;omega
      obtain ⟨w,hw⟩:=card_pos.mp hpos;have had:=(G.mem_neighborFinset _ _).mp hw;obtain ⟨j,hj⟩:=q125 w had;by_contra h0;have hm0:m=0:=by omega
      have hjm:j=⟨m,by omega⟩:=Fin.ext (by omega)
      rw [hjm] at hj;have hwl:w=last:=hj.symm;exact G.loopless.irrefl last (hwl▸had)
    have hex_w:∃ w,G.Adj last w/\w≠f ⟨m - 1,by omega⟩:=by
      have hcard:2<=(G.neighborFinset last).card:=by rw [G.card_neighborFinset_eq_degree];exact hdeg2 last
      obtain ⟨w,hw,hne⟩:=exSd (s:=G.neighborFinset last) (t:={f ⟨m - 1,by omega⟩})
        (by rw [card_singleton];omega)
      exact ⟨w,(G.mem_neighborFinset _ _).mp hw,by simpa using hne⟩
    obtain ⟨w,hadj_w,q192⟩:=hex_w;obtain ⟨j,hj⟩:=q125 w hadj_w;have hj_ne_m:j.val≠m:=fun h=>by
      have hEq:f j=last:=congrArg f (Fin.ext h);exact G.loopless.irrefl last ((hEq.symm.trans hj)▸hadj_w)
    have hj_ne_prev:j.val≠m - 1:=fun h=>q192 (hj.symm.trans (congrArg f (Fin.ext h)))
    have hj_le:j.val+2<=m:=by omega
    let k:=m - j.val+1;refine ⟨k,by omega,fun t=>f ⟨j.val+t.val,by omega⟩,?_,?_⟩
    . intro a b hab;have h1:=congrArg Fin.val (hf_inj hab);dsimp at h1;exact Fin.ext (by omega)
    . intro t
      by_cases ht:t.val < m - j.val
      . have hmod:(t.val+1) % k=t.val+1:=Nat.mod_eq_of_lt (by omega)
        simp only [hmod];have hstep:=hf_adj ⟨j.val+t.val,by omega⟩
        convert hstep using 2;exact Fin.ext (by dsimp;omega)
      . have ht_eq:t.val=m - j.val:=by omega
        have htk:t.val+1=k:=by omega
        have hmod:(t.val+1) % k=0:=by rw [htk,Nat.mod_self]
        simp only [hmod];have h1:f ⟨j.val+t.val,by omega⟩=last:=congrArg f (Fin.ext (by dsimp;omega))
        have h2:f ⟨j.val+0,by omega⟩=w:=(congrArg f (Fin.ext (by simp))).trans hj
        rw [h1,h2];exact hadj_w
  let n:=Nat.find hex_any;have hspec:=Nat.find_spec hex_any;refine ⟨n,hspec.1,?_,hspec.2⟩
  intro k hk3 hkn w hw_inj hw_adj;exact Nat.find_min hex_any hkn ⟨hk3,w,hw_inj,hw_adj⟩
end Drv
end BlockDriver
namespace Asm
open SimpleGraph Finset
private lemma noTri {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} (hn:4<=n)
    (hgirth:BlockDriver.Drv.HGAL G n) :
    ∀ a b c:V,G.Adj a b->G.Adj b c->¬ G.Adj a c:=by
  intro a b c hab hbc hac;have hne_ab:a≠b:=G.ne_of_adj hab;have hne_bc:b≠c:=G.ne_of_adj hbc;have hne_ac:a≠c:=G.ne_of_adj hac;let w:Fin 3->V:=fun i=>match i.val with|0=>a|1=>b|_=>c
  have hw_inj:Function.Injective w:=by
    intro i j h;fin_cases i<;>fin_cases j<;>simp [w] at h ⊢
    all_goals first|exact absurd h hne_ab|exact absurd h.symm hne_ab|exact absurd h hne_bc|exact absurd h.symm hne_bc|exact absurd h hne_ac|exact absurd h.symm hne_ac
  have hw_adj:∀ i:Fin 3,G.Adj (w i) (w ⟨(i.val+1) % 3,Nat.mod_lt _ (by decide)⟩):=by
    intro i;fin_cases i<;>dsimp [w]
    . exact hab
    . exact hbc
    . exact hac.symm
  exact hgirth 3 (by decide) (by omega) w hw_inj hw_adj
private lemma noC4 {V:Type} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {n:ℕ} (hn:5<=n)
    (hgirth:BlockDriver.Drv.HGAL G n) :
    ∀ a b c d:V,G.Adj a b->G.Adj b c->G.Adj c d->G.Adj d a->a=c\/b=d:=by
  intro a b c d hab hbc hcd hda;by_contra hnt;push Not at hnt
  rcases hnt with ⟨hac,hbd⟩;have hne_ab:a≠b:=G.ne_of_adj hab;have hne_bc:b≠c:=G.ne_of_adj hbc;have hne_cd:c≠d:=G.ne_of_adj hcd;have hne_da:d≠a:=G.ne_of_adj hda;let w:Fin 4->V:=fun i=>match i.val with|0=>a|1=>b|2=>c|_=>d
  have hw_inj:Function.Injective w:=by
    intro i j h;fin_cases i<;>fin_cases j<;>simp [w] at h ⊢
    all_goals first|exact absurd h hne_ab|exact absurd h.symm hne_ab|exact absurd h hne_bc|exact absurd h.symm hne_bc|exact absurd h hne_cd|exact absurd h.symm hne_cd|exact absurd h hne_da|exact absurd h.symm hne_da|exact absurd h hac|exact absurd h.symm hac|exact absurd h hbd|exact absurd h.symm hbd
  have hw_adj:∀ i:Fin 4,G.Adj (w i) (w ⟨(i.val+1) % 4,Nat.mod_lt _ (by decide)⟩):=by
    intro i;fin_cases i<;>dsimp [w]
    . exact hab
    . exact hbc
    . exact hcd
    . exact hda
  exact hgirth 4 (by decide) (by omega) w hw_inj hw_adj
private lemma f5s (i:Fin 5):(⟨(i.val+1) % 5,Nat.mod_lt _ (by decide)⟩:Fin 5)=i+1:=by fin_cases i<;>decide
private theorem scD3 :
    ∀ (N:ℕ) (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V=N->(∀ x:V,G.degree x<=3) ->
      ∃ c:G.edgeSet->Fin 10,OMA.S_opg_strong_edge_colouring_conjecture.IsStrongEdgeColouring G c:=by
  intro N;induction N using Nat.strong_induction_on with
 |h N ih =>
    intro V _ _ G _ hcard hΔ;have hIH:∀ (W:Type) [Fintype W] [DecidableEq W] (G':SimpleGraph W) [DecidableRel G'.Adj],
        Fintype.card W<Fintype.card V->(∀ w:W,G'.degree w<=3) ->
        ∃ c':G'.edgeSet->Fin 10,OMA.S_opg_strong_edge_colouring_conjecture.IsStrongEdgeColouring G' c' :=
      fun W _ _ G' _ hlt hΔ'=>ih (Fintype.card W) (by omega) W G' rfl hΔ'
    by_cases hne:Nonempty V
    . by_cases hconn:G.Connected
      . by_cases hlow:∃ x:V,G.degree x<=2
        . obtain ⟨x0,hx0⟩:=hlow
          exact BlockC4.C4G.scR2 G hΔ
            (fun y=>⟨x0,hconn y x0,hx0⟩)
        . push Not at hlow
          have hrg:∀ x:V,G.degree x=3:=fun x=>by have:=hΔ x;have:=hlow x;omega
          have hdeg2:∀ x:V,2<=G.degree x:=fun x=>by rw [hrg x];decide
          obtain ⟨n,hn3,hgirth,v,hv_inj,hv_adj⟩ :=
            BlockDriver.Drv.exSC G hdeg2
          by_cases hn3':n=3
          . subst hn3'
            exact BlockDriver.Drv.scK3 G hrg
              (v 0) (v 1) (v 2) (hv_adj 0) (hv_adj 1) (hv_adj 2) hIH
          by_cases hn4:n=4
          . subst hn4
            have htri:=noTri G (by decide) hgirth
            exact BlockC4.C4G.scC4 G hconn hrg htri
              (v 0) (v 1) (v 2) (v 3) (hv_adj 0) (hv_adj 1) (hv_adj 2) (hv_adj 3)
              (fun h=>absurd (hv_inj h) (by decide)) (fun h=>absurd (hv_inj h) (by decide))
          by_cases hn5:n=5
          . subst hn5
            have htri:=noTri G (by decide) hgirth
            have hc4:=noC4 G (by decide) hgirth
            exact BlockC5.C5G.scC5 G hconn hrg htri hc4
              v hv_inj (fun i=>by rw [←f5s i];exact hv_adj i)
          by_cases hn6:n=6
          . subst hn6
            exact BlockC6.C6M.c6SI G hrg hgirth v hv_inj hv_adj hIH
          . exact BlockCase4.C7M.c4SI G (by omega) hrg hgirth v hv_inj hv_adj hIH
      . have q193:∃ x y:V,¬ G.Reachable x y:=by
          by_contra hall;push Not at hall
          exact hconn ⟨hall⟩
        obtain ⟨x,y,hnt⟩:=q193;exact BlockDriver.Drv.scDc G hΔ x y hnt hIH
    . refine ⟨fun e=>False.elim (hne ⟨(e:Sym2 V).out.1⟩),fun e=>False.elim (hne ⟨(e:Sym2 V).out.1⟩)⟩
end Asm
theorem OMA.solution:OMA.R_opg_strong_edge_colouring_conjecture_R1.H1:=by
  intro V _ G _ hmin hmax;classical
  have hcases:G.maxDegree=2\/G.maxDegree=3:=by omega
  rcases hcases with h2|h3
  . have hdeg2:∀ x:V,G.degree x<=2:=fun x=>(G.degree_le_maxDegree x).trans (by omega)
    obtain ⟨c,hc⟩:=BlockDriver.Drv.scD2 G hdeg2;refine ⟨5,c,hc,?_,?_⟩
    . intro _;rw [h2];norm_num
    . intro hodd;rw [h2] at hodd;exact absurd hodd (by decide)
  . have hdeg3:∀ x:V,G.degree x<=3:=fun x=>(G.degree_le_maxDegree x).trans (by omega)
    obtain ⟨c,hc⟩:=Asm.scD3 (Fintype.card V) V G rfl hdeg3;refine ⟨10,c,hc,?_,?_⟩
    . intro heven;rw [h3] at heven;exact absurd heven (by decide)
    . intro _;rw [h3];norm_num
