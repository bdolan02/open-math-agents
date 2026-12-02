import OMAStatements.S_mo_290942

/-!
# Proof of MathOverflow 290942

For `0 ≤ i < j ≤ m + 1`, we prove all three assertions about simplicial homotopies
`h : Δ[m] ⊗ Δ[1] ⟶ Δ[m + 1]` between the coface maps `δ i` and `δ j`:

1. No morphism satisfies `ι₀ ≫ h = δ i` and `ι₁ ≫ h = δ j`, because evaluating `h` on the
   1-simplex `(const a₀, id)` with `a₀ = i` forces `i + 1 = δ_i(a₀) ≤ δ_j(a₀) = i`.
2. There is a unique morphism `h` with `ι₀ ≫ h = δ j` and `ι₁ ≫ h = δ i`: existence comes
   from the monotone poset map `H(a, 0) = j.succAbove a`, `H(a, 1) = i.succAbove a` (using
   `j.succAbove a ≤ i.succAbove a` for `i < j`), and uniqueness follows because every
   morphism into `Δ[m + 1]` is determined by its action on 0-simplices.
3. For every `k`, `h` is surjective on `k`-simplices: any monotone `φ : Fin (k + 1) →o Fin (m + 2)`
   lifts to `(f, g)` where `g t = 0` when `φ t < j` (with `f t = φ t`) and `g t = 1` when
   `j ≤ φ t` (with `f t = φ t - 1`).
-/

namespace OMA_mo_290942

open CategoryTheory MonoidalCategory Simplicial

universe u

private lemma succAbove_val {m : ℕ} (k : Fin (m + 2)) (a : Fin (m + 1)) :
    (k.succAbove a).val = if a.val < k.val then a.val else a.val + 1 := by
  by_cases h : a.val < k.val
  · have hlt : a.castSucc < k := h
    rw [if_pos h, Fin.succAbove_of_castSucc_lt k a hlt]
    rfl
  · have hge : k ≤ a.castSucc := Nat.le_of_not_lt h
    rw [if_neg h, Fin.succAbove_of_le_castSucc k a hge]
    rfl

private lemma succAbove_le_of_lt {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) (a : Fin (m + 1)) :
    j.succAbove a ≤ i.succAbove a := by
  change (j.succAbove a).val ≤ (i.succAbove a).val
  rw [succAbove_val, succAbove_val]
  have hijv : i.val < j.val := hij
  split_ifs <;> omega

private def prismMap {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    Fin (m + 1) × Fin 2 →o Fin (m + 2) where
  toFun p := if p.2 = 0 then j.succAbove p.1 else i.succAbove p.1
  monotone' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
    have hja : j.succAbove a₁ ≤ j.succAbove a₂ := (Fin.strictMono_succAbove j).monotone ha
    have hia : i.succAbove a₁ ≤ i.succAbove a₂ := (Fin.strictMono_succAbove i).monotone ha
    fin_cases b₁ <;> fin_cases b₂
    · simpa using hja
    · simpa using le_trans hja (succAbove_le_of_lt hij a₂)
    · simp at hb
    · simpa using hia

private def prismHom {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1] where
  app := fun ⟨⟨k⟩⟩ => TypeCat.ofHom fun z =>
    SSet.stdSimplex.objMk ((prismMap hij).comp (SSet.prodStdSimplex.objEquiv z))
  naturality := by
    rintro ⟨⟨k₁⟩⟩ ⟨⟨k₂⟩⟩ f
    apply ConcreteCategory.hom_ext
    intro z
    apply SSet.stdSimplex.ext
    intro t
    rfl

private lemma prismHom_app_apply {m k : ℕ} {i j : Fin (m + 2)} (hij : i < j)
    (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋k⦌) (t : Fin (k + 1)) :
    ((prismHom.{u} hij).app (Opposite.op ⦋k⦌) z) t = prismMap hij (z.1 t, z.2 t) :=
  rfl

private lemma stdSimplex_δ_app_apply {m k : ℕ} (r : Fin (m + 2))
    (x : (Δ[m] : SSet.{u}) _⦋k⦌) (t : Fin (k + 1)) :
    ((SSet.stdSimplex.δ r).app (Opposite.op ⦋k⦌) x) t = r.succAbove (x t) :=
  rfl

private lemma prismHom_ι₀ {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    SSet.ι₀ ≫ prismHom.{u} hij = SSet.stdSimplex.δ j := by
  apply NatTrans.ext
  funext ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro t
  rfl

private lemma prismHom_ι₁ {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    SSet.ι₁ ≫ prismHom.{u} hij = SSet.stdSimplex.δ i := by
  apply NatTrans.ext
  funext ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro t
  rfl

private def vertexMap {k : ℕ} (t : Fin (k + 1)) : (⦋0⦌ : SimplexCategory) ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk ⟨fun _ => t, fun _ _ _ => le_refl t⟩

private lemma eval_at_vertex {m k : ℕ} (h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1])
    (r₀ r₁ : Fin (m + 2))
    (h₀ : SSet.ι₀ ≫ h = SSet.stdSimplex.δ r₀)
    (h₁ : SSet.ι₁ ≫ h = SSet.stdSimplex.δ r₁)
    (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋k⦌) (t : Fin (k + 1)) :
    (h.app (Opposite.op ⦋k⦌) z) t =
      if z.2 t = 0 then r₀.succAbove (z.1 t) else r₁.succAbove (z.1 t) := by
  let vt := vertexMap t
  have hnat := ConcreteCategory.congr_hom (h.naturality vt.op) z
  have hval : (h.app (Opposite.op ⦋k⦌) z) t =
      (h.app (Opposite.op ⦋0⦌) ((Δ[m] ⊗ Δ[1] : SSet.{u}).map vt.op z)) 0 := by
    have := congrArg (fun (y : (Δ[m + 1] : SSet.{u}) _⦋0⦌) => y 0) hnat
    exact this.symm
  rw [hval]
  let z₀ : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ := (Δ[m] ⊗ Δ[1] : SSet.{u}).map vt.op z
  have hz₀_fst : z₀.1 0 = z.1 t := rfl
  have hz₀_snd : z₀.2 0 = z.2 t := rfl
  by_cases hb : z.2 t = 0
  · rw [if_pos hb]
    have hz₀_eq : z₀ = SSet.ι₀.app (Opposite.op ⦋0⦌) z₀.1 := by
      apply Prod.ext
      · rfl
      · apply SSet.stdSimplex.ext
        intro s
        have hs : s = 0 := Fin.ext (by omega)
        subst hs
        exact hz₀_snd.trans hb
    change (h.app (Opposite.op ⦋0⦌) z₀) 0 = r₀.succAbove (z.1 t)
    rw [hz₀_eq]
    have hcomp := ConcreteCategory.congr_hom
      (congrArg (fun f => NatTrans.app f (Opposite.op ⦋0⦌)) h₀) z₀.1
    have happ := congrArg (fun (y : (Δ[m + 1] : SSet.{u}) _⦋0⦌) => y 0) hcomp
    have happ' : (h.app (Opposite.op ⦋0⦌) (SSet.ι₀.app (Opposite.op ⦋0⦌) z₀.1)) 0 =
        r₀.succAbove (z₀.1 0) := happ
    rwa [hz₀_fst] at happ'
  · rw [if_neg hb]
    have hb1 : z.2 t = 1 := by
      generalize z.2 t = b at hb ⊢
      fin_cases b
      · exact absurd rfl hb
      · rfl
    have hz₀_eq : z₀ = SSet.ι₁.app (Opposite.op ⦋0⦌) z₀.1 := by
      apply Prod.ext
      · rfl
      · apply SSet.stdSimplex.ext
        intro s
        have hs : s = 0 := Fin.ext (by omega)
        subst hs
        exact hz₀_snd.trans hb1
    change (h.app (Opposite.op ⦋0⦌) z₀) 0 = r₁.succAbove (z.1 t)
    rw [hz₀_eq]
    have hcomp := ConcreteCategory.congr_hom
      (congrArg (fun f => NatTrans.app f (Opposite.op ⦋0⦌)) h₁) z₀.1
    have happ := congrArg (fun (y : (Δ[m + 1] : SSet.{u}) _⦋0⦌) => y 0) hcomp
    have happ' : (h.app (Opposite.op ⦋0⦌) (SSet.ι₁.app (Opposite.op ⦋0⦌) z₀.1)) 0 =
        r₁.succAbove (z₀.1 0) := happ
    rwa [hz₀_fst] at happ'

private lemma no_forward_homotopy {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    ¬ ∃ h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1],
      SSet.ι₀ ≫ h = SSet.stdSimplex.δ i ∧ SSet.ι₁ ≫ h = SSet.stdSimplex.δ j := by
  rintro ⟨h, h₀, h₁⟩
  have hijv : i.val < j.val := hij
  have ha0_lt : i.val < m + 1 := by omega
  let a₀ : Fin (m + 1) := ⟨i.val, ha0_lt⟩
  let z1 : (Δ[m] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objMk (OrderHom.const (Fin 2) a₀)
  let z2 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objMk OrderHom.id
  let z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋1⦌ := (z1, z2)
  have hmono : (h.app (Opposite.op ⦋1⦌) z) 0 ≤ (h.app (Opposite.op ⦋1⦌) z) 1 :=
    SSet.stdSimplex.monotone_apply (h.app (Opposite.op ⦋1⦌) z) (by decide : (0 : Fin 2) ≤ 1)
  have hv0 := eval_at_vertex h i j h₀ h₁ z 0
  have hv1 := eval_at_vertex h i j h₀ h₁ z 1
  have hz20 : z.2 0 = 0 := rfl
  have hz21 : z.2 1 = 1 := rfl
  have hz10 : z.1 0 = a₀ := rfl
  have hz11 : z.1 1 = a₀ := rfl
  rw [hv0, hv1, hz20, hz21, hz10, hz11] at hmono
  simp only [ite_true, one_ne_zero, ite_false] at hmono
  change (i.succAbove a₀).val ≤ (j.succAbove a₀).val at hmono
  rw [succAbove_val, succAbove_val] at hmono
  simp only [a₀, lt_irrefl, ite_false, if_pos hijv] at hmono
  omega

private lemma unique_backward_homotopy {m : ℕ} {i j : Fin (m + 2)} (hij : i < j)
    (h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1])
    (h₀ : SSet.ι₀ ≫ h = SSet.stdSimplex.δ j)
    (h₁ : SSet.ι₁ ≫ h = SSet.stdSimplex.δ i) :
    h = prismHom.{u} hij := by
  apply NatTrans.ext
  funext ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro t
  rw [eval_at_vertex h j i h₀ h₁ z t, prismHom_app_apply]
  rfl

private lemma prismHom_surjective {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) (k : ℕ) :
    Function.Surjective ((prismHom.{u} hij).app (Opposite.op ⦋k⦌)) := by
  intro φ
  have hijv : i.val < j.val := hij
  let f : Fin (k + 1) →o Fin (m + 1) :=
    { toFun := fun t =>
        if hlt : (φ t).val < j.val then ⟨(φ t).val, by omega⟩
        else ⟨(φ t).val - 1, by omega⟩
      monotone' := by
        intro t₁ t₂ ht
        have hφ : (φ t₁).val ≤ (φ t₂).val := SSet.stdSimplex.monotone_apply φ ht
        dsimp only
        split_ifs <;> simp only [Fin.mk_le_mk] <;> omega }
  let g : Fin (k + 1) →o Fin 2 :=
    { toFun := fun t => if (φ t).val < j.val then 0 else 1
      monotone' := by
        intro t₁ t₂ ht
        have hφ : (φ t₁).val ≤ (φ t₂).val := SSet.stdSimplex.monotone_apply φ ht
        dsimp only
        split_ifs with h1 h2
        · exact le_refl 0
        · decide
        · omega
        · exact le_refl 1 }
  let z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋k⦌ :=
    (SSet.stdSimplex.objMk f, SSet.stdSimplex.objMk g)
  refine ⟨z, ?_⟩
  apply SSet.stdSimplex.ext
  intro t
  apply Fin.ext
  have hpt : ((prismHom.{u} hij).app (Opposite.op ⦋k⦌) z) t =
      (if g t = 0 then j.succAbove (f t) else i.succAbove (f t)) := rfl
  rw [hpt]
  have hf_def : f t =
      if hlt : (φ t).val < j.val then ⟨(φ t).val, by omega⟩
      else ⟨(φ t).val - 1, by omega⟩ := rfl
  by_cases hlt : (φ t).val < j.val
  · have hg : g t = 0 := if_pos hlt
    have hf : (f t).val = (φ t).val := by rw [hf_def, dif_pos hlt]
    rw [if_pos hg, succAbove_val, hf, if_pos hlt]
  · have hg : g t = 1 := if_neg hlt
    have hf : (f t).val = (φ t).val - 1 := by rw [hf_def, dif_neg hlt]
    rw [if_neg (by rw [hg]; decide), succAbove_val, hf]
    have hnot : ¬ ((φ t).val - 1 < i.val) := by omega
    rw [if_neg hnot]
    omega

end OMA_mo_290942

theorem OMA.solution : type_of% @OMA.S_mo_290942.main := by
  intro m i j hij
  refine ⟨OMA_mo_290942.no_forward_homotopy hij, ?_, ?_⟩
  · refine ⟨OMA_mo_290942.prismHom hij,
      ⟨OMA_mo_290942.prismHom_ι₀ hij, OMA_mo_290942.prismHom_ι₁ hij⟩, ?_⟩
    rintro h ⟨h₀, h₁⟩
    exact OMA_mo_290942.unique_backward_homotopy hij h h₀ h₁
  · intro h h₀ h₁ k
    rw [OMA_mo_290942.unique_backward_homotopy hij h h₀ h₁]
    exact OMA_mo_290942.prismHom_surjective hij k
