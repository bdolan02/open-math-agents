import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

/-!
# Proof of `Erdos7.erdos_7.R3.H2`

Normalizes the two exceptional residue classes modulo `p` in an assumed odd squarefree double
covering `F` so that `(p, 0) ∈ F'` and `(p, 1) ∈ F'`, while preserving every modulus and all
double-covering invariants.

## Attribution
- Residue-swapping normalization: Joshua Hammer, Joshua Harrington, and Kristin Marotta;
  applied in Joshua Harrington, Yewen Sun, and Tony W. H. Wong, *Covering systems with odd moduli*
  (`arXiv:2104.00602`, Lemma 3.1 and proof of Theorem 3.2).
- Parent reduction `Erdos7.erdos_7.R3`: `@markbentzjr`.
- Step formalization `Erdos7.erdos_7.R3.H2`: `@bdolan02`.
-/

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H2 := by
  intro p F hF
  rcases hF with ⟨hp, hp3, hcov, hmod, hcard2, hdiffp, huniq⟩
  -- Step 1: Name the two exceptional classes `(p, a)` and `(p, b)` modulo `p`
  obtain ⟨c₁, c₂, hc₁₂, hfilt_eq⟩ := Finset.card_eq_two.mp hcard2
  have hc₁_filt : c₁ ∈ F.filter (fun c => c.1 = p) := by rw [hfilt_eq]; simp
  have hc₂_filt : c₂ ∈ F.filter (fun c => c.1 = p) := by rw [hfilt_eq]; simp
  obtain ⟨hc₁, hc₁_fst⟩ := Finset.mem_filter.mp hc₁_filt
  obtain ⟨hc₂, hc₂_fst⟩ := Finset.mem_filter.mp hc₂_filt
  let a : ℤ := c₁.2
  let b : ℤ := c₂.2
  have hndvd : ¬ (p : ℤ) ∣ b - a :=
    hdiffp c₂ hc₂ c₁ hc₁ hc₂_fst hc₁_fst hc₁₂.symm
  -- Step 2: Choose `u₀ : ℕ` with `u₀ * (b - a) ≡ 1 (mod p)`
  have : Fact p.Prime := ⟨hp⟩
  have hba_ne : ((b - a : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (b - a) p).mp h0)
  let z₀ : ZMod p := (((b - a : ℤ) : ZMod p))⁻¹
  let u₀ : ℕ := z₀.val
  have hu₀_dvd : (p : ℤ) ∣ (u₀ : ℤ) * (b - a) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_one, ZMod.natCast_zmod_val]
    dsimp only [z₀]
    rw [inv_mul_cancel₀ hba_ne, sub_self]
  -- Step 3: Build a common period `p * B` with `Nat.Coprime p B` using squarefreeness
  let stripP : ℕ → ℕ := fun m => if p ∣ m then m / p else m
  let B : ℕ := (F.image Prod.fst).prod stripP
  have hcop_pB : Nat.Coprime p B := by
    refine Nat.Coprime.prod_right fun m hm => ?_
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
    have hsq : Squarefree c.1 := (hmod c hc).2.2
    refine hp.coprime_iff_not_dvd.mpr ?_
    split_ifs with hpm
    · intro hdiv
      have hpp : p * p ∣ c.1 := by
        calc
          p * p ∣ p * (c.1 / p) := Nat.mul_dvd_mul_left p hdiv
          _ = c.1 := Nat.mul_div_cancel' hpm
      exact hp.not_isUnit (hsq p hpp)
    · exact hpm
  have hdvd_pB : ∀ c ∈ F, c.1 ∣ p * B := by
    intro c hc
    have hstrip_dvd : stripP c.1 ∣ B :=
      Finset.dvd_prod_of_mem stripP (Finset.mem_image_of_mem Prod.fst hc)
    dsimp only [stripP] at hstrip_dvd
    split_ifs at hstrip_dvd with hpm
    · calc
        c.1 = p * (c.1 / p) := (Nat.mul_div_cancel' hpm).symm
        _ ∣ p * B := Nat.mul_dvd_mul_left p hstrip_dvd
    · exact dvd_mul_of_dvd_right hstrip_dvd p
  -- Step 4: Use CRT to lift `u₀ (mod p)` and `1 (mod B)` to a unit `u` modulo `p * B`
  let u : ℕ := (Nat.chineseRemainder hcop_pB u₀ 1).1
  have hu_p : u ≡ u₀ [MOD p] := (Nat.chineseRemainder hcop_pB u₀ 1).2.1
  have hu_B : u ≡ 1 [MOD B] := (Nat.chineseRemainder hcop_pB u₀ 1).2.2
  have hu_sub_u₀ : (p : ℤ) ∣ (u : ℤ) - (u₀ : ℤ) :=
    Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hu_p.symm)
  have hu_ba : (p : ℤ) ∣ (u : ℤ) * (b - a) - 1 := by
    have h1 : (p : ℤ) ∣ ((u : ℤ) - (u₀ : ℤ)) * (b - a) := dvd_mul_of_dvd_left hu_sub_u₀ (b - a)
    have h2 : (u : ℤ) * (b - a) - 1 = ((u : ℤ) - (u₀ : ℤ)) * (b - a) + ((u₀ : ℤ) * (b - a) - 1) := by ring
    rw [h2]
    exact dvd_add h1 hu₀_dvd
  have hu_cop_p : Nat.Coprime u p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpu
    have hpuZ : (p : ℤ) ∣ (u : ℤ) * (b - a) := dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpu) (b - a)
    have h1 : (p : ℤ) ∣ (1 : ℤ) := by
      have : (1 : ℤ) = (u : ℤ) * (b - a) - ((u : ℤ) * (b - a) - 1) := by ring
      rw [this]
      exact dvd_sub hpuZ hu_ba
    have h1N : p ∣ 1 := Int.ofNat_dvd.mp h1
    have := Nat.le_of_dvd Nat.one_pos h1N
    omega
  have hu_cop_B : Nat.Coprime u B := by
    have hB_dvd : (B : ℤ) ∣ (u : ℤ) - 1 := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hu_B.symm)
    have hgd : Nat.gcd u B ∣ 1 := by
      have hd1 : ((Nat.gcd u B : ℕ) : ℤ) ∣ (u : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left u B)
      have hd2 : ((Nat.gcd u B : ℕ) : ℤ) ∣ (B : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right u B)
      have hd3 : ((Nat.gcd u B : ℕ) : ℤ) ∣ (u : ℤ) - 1 := dvd_trans hd2 hB_dvd
      have hd4 : ((Nat.gcd u B : ℕ) : ℤ) ∣ (1 : ℤ) := by
        have : (1 : ℤ) = (u : ℤ) - ((u : ℤ) - 1) := by ring
        rw [this]
        exact dvd_sub hd1 hd3
      exact Int.ofNat_dvd.mp hd4
    exact Nat.dvd_one.mp hgd
  have hu_cop : Nat.Coprime u (p * B) := hu_cop_p.mul_right hu_cop_B
  let v : ℤ := Nat.gcdA u (p * B)
  have huv_dvd : ((p * B : ℕ) : ℤ) ∣ (u : ℤ) * v - 1 := by
    have hbez := Nat.gcd_eq_gcd_ab u (p * B)
    rw [hu_cop] at hbez
    refine ⟨-Nat.gcdB u (p * B), ?_⟩
    dsimp only [v]
    push_cast at hbez ⊢
    linarith
  -- Step 5: Define normalized family `F'` with canonical residues modulo each modulus
  let φ : ℕ × ℤ → ℕ × ℤ := fun c => (c.1, ((u : ℤ) * (c.2 - a)) % (c.1 : ℤ))
  let F' : Finset (ℕ × ℤ) := F.image φ
  have hφ_c₁ : φ c₁ = (p, (0 : ℤ)) := by
    dsimp only [φ]
    rw [hc₁_fst]
    change (p, ((u : ℤ) * (a - a)) % (p : ℤ)) = (p, 0)
    simp
  have hφ_c₂ : φ c₂ = (p, (1 : ℤ)) := by
    dsimp only [φ]
    rw [hc₂_fst]
    change (p, ((u : ℤ) * (b - a)) % (p : ℤ)) = (p, 1)
    obtain ⟨k, hk⟩ := hu_ba
    have hval : (u : ℤ) * (b - a) = 1 + (p : ℤ) * k := by linarith
    rw [hval, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < p))]
  have h0_mem : (p, (0 : ℤ)) ∈ F' := hφ_c₁ ▸ Finset.mem_image_of_mem φ hc₁
  have h1_mem : (p, (1 : ℤ)) ∈ F' := hφ_c₂ ▸ Finset.mem_image_of_mem φ hc₂
  have hfilt'_eq : F'.filter (fun c => c.1 = p) = {(p, (0 : ℤ)), (p, (1 : ℤ))} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxF', hxp⟩
      obtain ⟨c, hcF, rfl⟩ := Finset.mem_image.mp hxF'
      have hcp : c.1 = p := hxp
      have hc_in : c ∈ ({c₁, c₂} : Finset (ℕ × ℤ)) := by
        rw [← hfilt_eq]
        exact Finset.mem_filter.mpr ⟨hcF, hcp⟩
      rcases Finset.mem_insert.mp hc_in with rfl | hc_in2
      · exact Or.inl hφ_c₁
      · rw [Finset.mem_singleton.mp hc_in2]; exact Or.inr hφ_c₂
    · rintro (rfl | rfl)
      · exact ⟨h0_mem, rfl⟩
      · exact ⟨h1_mem, rfl⟩
  refine ⟨F', ⟨hp, hp3, ?_, ?_, ?_, ?_, ?_⟩, h0_mem, h1_mem⟩
  · -- Covering property
    intro z
    obtain ⟨c, hcF, hcw⟩ := hcov (v * z + a)
    refine ⟨φ c, Finset.mem_image_of_mem φ hcF, ?_⟩
    dsimp only [φ]
    have hcm : (c.1 : ℤ) ∣ ((p * B : ℕ) : ℤ) := Int.ofNat_dvd.mpr (hdvd_pB c hcF)
    have hc_uv : (c.1 : ℤ) ∣ ((u : ℤ) * v - 1) * z :=
      dvd_mul_of_dvd_left (dvd_trans hcm huv_dvd) z
    have hc_uw : (c.1 : ℤ) ∣ (u : ℤ) * (v * z + a - c.2) :=
      dvd_mul_of_dvd_right hcw (u : ℤ)
    have hc_mod : (c.1 : ℤ) ∣ (u : ℤ) * (c.2 - a) - ((u : ℤ) * (c.2 - a)) % (c.1 : ℤ) :=
      ⟨((u : ℤ) * (c.2 - a)) / (c.1 : ℤ), by
        linarith [Int.emod_add_mul_ediv ((u : ℤ) * (c.2 - a)) (c.1 : ℤ)]⟩
    have hid : z - ((u : ℤ) * (c.2 - a)) % (c.1 : ℤ) =
        ((u : ℤ) * (v * z + a - c.2) - ((u : ℤ) * v - 1) * z) +
          ((u : ℤ) * (c.2 - a) - ((u : ℤ) * (c.2 - a)) % (c.1 : ℤ)) := by ring
    rw [hid]
    exact dvd_add (dvd_sub hc_uw hc_uv) hc_mod
  · -- Moduli remain `> 1`, odd, and squarefree
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    exact hmod c hc
  · -- Filtered cardinality at `p` equals `2`
    rw [hfilt'_eq, Finset.card_pair]
    intro heq
    have : (0 : ℤ) = 1 := congrArg Prod.snd heq
    omega
  · -- Distinct classes at `p` are incongruent modulo `p`
    intro c' hc' d' hd' hcp hdp hcd hdvd
    have hc'_in : c' ∈ ({(p, (0 : ℤ)), (p, (1 : ℤ))} : Finset (ℕ × ℤ)) := by
      rw [← hfilt'_eq]; exact Finset.mem_filter.mpr ⟨hc', hcp⟩
    have hd'_in : d' ∈ ({(p, (0 : ℤ)), (p, (1 : ℤ))} : Finset (ℕ × ℤ)) := by
      rw [← hfilt'_eq]; exact Finset.mem_filter.mpr ⟨hd', hdp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc'_in hd'_in
    rcases hc'_in with rfl | rfl <;> rcases hd'_in with rfl | rfl
    · exact hcd rfl
    · have h1 : (p : ℤ) ∣ (1 : ℤ) := by
        simpa using dvd_neg.mpr hdvd
      have := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd.mp h1)
      omega
    · have h1 : (p : ℤ) ∣ (1 : ℤ) := by simpa using hdvd
      have := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd.mp h1)
      omega
    · exact hcd rfl
  · -- Non-`p` moduli remain unique
    intro c' hc' d' hd' hcd hcp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
    have hEq : c = d := huniq c hc d hd hcd hcp
    rw [hEq]
