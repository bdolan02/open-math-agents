import Mathlib

/-!
# The (1,5) gap in equal-width decimal Kaprekar five-cycles

Formalization and certificate construction by bdolan02 with OpenAI Codex (gpt-6.2-astra).
The main results are `FiveCert.Gap15.eleven_cover`, `FiveCert.Gap15.no_mirror_gap_one_five`
and `FiveCert.Gap15.candidate_verdict`. The width and all digit multiplicities are arbitrary.
Each of the 24 incoming pairs has a concrete example of two subtractions. Thirteen have preceding
gaps (5,6) or (5,7). Four further iterations from the first successor exclude a five-step
return for all 24 pairs. See `exact_raw`, `regular_exact` and `two_actual_steps`.

Joseph Myers contributed OEIS A164736. Chai Wah Wu proposed its recurrence and generating
function. The ordinary decimal map and the equal-width period-five conventions below follow
Sudharsan Rajendiran's registered statement, lefttosolve2/open-math-agents PR 51494.
The column subtraction formula is due to Prichett, Ludington and Lapenta and is also
presented by Mayne, Shapiro and Van Cott. The nested-digit and histogram proofs adapt
bdolan02's earlier formalization for two-cycles in PR 101088. Kay and Downes-Ward studied
symmetric cases. Mapika's adjacent period-three work informed the initial search.
The theorem in this file settles one gap pair of the five-cycle problem.

For example, 743000 maps to 742653 and then to 530865. The sorted digits 234567 of
the middle number give positive differences 5, 3 and 1 from the outside in.
The finite certificates below cover every natural choice of the column multiplicities.

Reproduce with Lean v4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.
From that Mathlib directory, run `lake env lean -j1 -DElab.async=false <path-to-this-file>`.

Sources: https://oeis.org/A164736
https://github.com/lefttosolve2/open-math-agents/pull/51494
https://github.com/lefttosolve2/open-math-agents/pull/101088
https://arxiv.org/abs/2408.12257
https://arxiv.org/abs/2608.22564
https://github.com/Mapika/open-math-agents/blob/3049a00a3e97e624ca6aa9ac95b74235c801ca3a/research/kaprekar-fixed-period/exact.md
-/

namespace OMA.S_oeis_a164734

def kap (x : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 x).insertionSort (· ≤ ·)) -
    Nat.ofDigits 10 ((Nat.digits 10 x).insertionSort (· ≥ ·))
end OMA.S_oeis_a164734

namespace OMA.S_oeis_a164736

/-- The Kaprekar map A151949: digits sorted descending minus digits sorted ascending. (`Nat.digits`
is little-endian, so sorting the digit list ascending gives the descending arrangement.) -/
def K (x : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 x).mergeSort fun a b => decide (a ≤ b)) -
    Nat.ofDigits 10 ((Nat.digits 10 x).mergeSort fun a b => decide (b ≤ a))

open Classical in
/-- The points of minimal period 5 under `K` whose whole orbit consists of n-digit numbers. -/
noncomputable def pts (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter fun x =>
    Function.minimalPeriod K x = 5 ∧ ∀ i < 5, (Nat.digits 10 (K^[i] x)).length = n
end OMA.S_oeis_a164736

/-! Run-length words for the decimal Kaprekar map. Digits are little endian.
The second component of a run is its multiplicity. -/

namespace KaprekarRuns
open OMA.S_oeis_a164734

abbrev Runs := List (ℕ × ℕ)

def expand : Runs → List ℕ
  | [] => []
  | (d, n) :: r => List.replicate n d ++ expand r

theorem expand_append (a b : Runs) : expand (a ++ b) = expand a ++ expand b := by
  induction a with
  | nil => simp [expand]
  | cons v t ih => simp [expand, ih, List.append_assoc]

theorem expand_reverse (a : Runs) : expand a.reverse = (expand a).reverse := by
  induction a with
  | nil => rfl
  | cons v t ih => simp [List.reverse_cons, expand_append, expand, ih]

theorem mem_expand {d : ℕ} {a : Runs} (h : d ∈ expand a) :
    ∃ v ∈ a, v.1 = d := by
  induction a with
  | nil => simp [expand] at h
  | cons v t ih =>
    rcases List.mem_append.mp h with h | h
    · exact ⟨v, .head _, (List.mem_replicate.mp h).2.symm⟩
    · obtain ⟨w, hw, rfl⟩ := ih h
      exact ⟨w, .tail _ hw, rfl⟩

theorem sorted_expand (r : Runs) (h : r.Pairwise (fun a b => a.1 ≤ b.1)) :
    (expand r).Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [expand]
  | cons v t ih =>
    have ⟨hv, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨by simp, ih ht, ?_⟩
    intro a ha b hb
    obtain ⟨w, hw, he⟩ := mem_expand hb
    exact (List.mem_replicate.mp ha).2 ▸ he ▸ hv w hw

def value (r : Runs) : ℕ := Nat.ofDigits 10 (expand r)

def weight : Runs → ℤ
  | [] => 0
  | (d, n) :: r => (10:ℤ)^n * (weight r + d) - d

theorem nine_replicate (n d : ℕ) :
    9 * ((Nat.ofDigits (10 : ℕ) (List.replicate n d) : ℕ) : ℤ) = (10:ℤ)^n * d - d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, pow_succ]
    simp only [Nat.cast_ofNat]
    linear_combination 10 * ih

theorem weight_eq (r : Runs) : weight r = 9 * (value r : ℤ) := by
  induction r with
  | nil => rfl
  | cons v t ih =>
    rcases v with ⟨d,n⟩
    simp only [weight, value, expand, Nat.ofDigits_append, List.length_replicate, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ih ⊢
    rw [ih, mul_add 9, nine_replicate]
    ring

theorem difference {x : ℕ} {r w : Runs}
    (p : (Nat.digits 10 x).Perm (expand r))
    (hs : r.Pairwise (fun a b => a.1 ≤ b.1))
    (hw : weight r = weight r.reverse + weight w) : kap x = value w := by
  have h := sorted_expand r hs
  have ha := ((List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)).trans p).eq_of_pairwise'
    (List.pairwise_insertionSort _ _) h
  have hd := ((List.perm_insertionSort (· ≥ ·) (Nat.digits 10 x)).trans
    (p.trans (List.reverse_perm _).symm)).eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_reverse.mpr h : (expand r).reverse.Pairwise (· ≥ ·))
  rw [weight_eq, weight_eq, weight_eq] at hw
  unfold kap
  rw [ha, hd, ← expand_reverse]
  change value r - value r.reverse = value w
  omega

theorem digits_value {r : Runs} {last : ℕ}
    (hr : ∀ v ∈ r, v.1 < 10) (hl : 0 < last) (hb : last < 10) :
    Nat.digits 10 (value (r ++ [(last,1)])) = expand (r ++ [(last,1)]) := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_expand hd
    rcases List.mem_append.mp hv with h | h
    · exact hr _ h
    · simp only [List.mem_singleton] at h
      simpa [h] using hb
  · simp [expand_append, expand, hl.ne']

theorem count_expand (d : ℕ) (r : Runs) :
    (expand r).count d = (r.map fun v => if v.1 = d then v.2 else 0).sum := by
  induction r with
  | nil => simp [expand]
  | cons v r ih =>
    simp only [expand, List.count_append, List.count_replicate, beq_iff_eq, List.map_cons, List.sum_cons, ih]


end KaprekarRuns

/-! The column formula of Mayne, Shapiro and Van Cott, equation (1), for an
arbitrary number of decimal digits. A pair stores its low digit first. -/
namespace KaprekarColumns
open OMA.S_oeis_a164734

abbrev Pair := ℕ × ℕ
def gap (p : Pair) := p.2 - p.1
def comp (p : Pair) := 9 - gap p
def good (p : Pair) : Prop := p.1 < p.2 ∧ p.2 < 10
abbrev V := Nat.ofDigits (10 : ℕ)

def input (ps : List Pair) (m k : ℕ) :=
  ps.map Prod.fst ++ List.replicate k m ++ ps.reverse.map Prod.snd

def lowered : List ℕ → List ℕ
  | [] => []
  | x :: t => (x-1) :: t

def output (p : Pair) (ps : List Pair) (k : ℕ) :=
  ((10-gap p) :: ps.map comp) ++ List.replicate k 9 ++ lowered ((p::ps).reverse.map gap)

theorem gaps_below (ps : List Pair) (h : ∀ p ∈ ps, good p) :
    V (ps.map Prod.snd) = V (ps.map Prod.fst) + V (ps.map gap) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := (h _ (.head _)).1
    have ht := ih (fun v hv => h v (.tail _ hv))
    simp only [V, List.map_cons, Nat.ofDigits_cons, gap] at *
    omega

theorem borrowed_lower (ps : List Pair) (h : ∀ p ∈ ps, good p) :
    V (ps.map Prod.fst) + 10^ps.length = V (ps.map Prod.snd) + V (ps.map comp) + 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ⟨ha,hb⟩ := h _ (.head _)
    have ht := ih (fun v hv => h v (.tail _ hv))
    simp only [V, List.map_cons, List.length_cons, Nat.ofDigits_cons, pow_succ, comp, gap] at *
    omega

theorem lower_start (p : Pair) (ps : List Pair) (h : ∀ v ∈ p::ps, good v) :
    V ((p::ps).map Prod.fst) + 10^(p::ps).length =
      V ((p::ps).map Prod.snd) + V ((10-gap p)::ps.map comp) := by
  have hh := borrowed_lower (p::ps) h
  have ⟨ha,hb⟩ := h p (.head _)
  simp only [V, List.map_cons, Nat.ofDigits_cons, comp, gap] at *
  omega

theorem lowered_one (ds : List ℕ) (ne : ds ≠ []) (h : ∀ d ∈ ds, 0 < d) :
    V ds = V (lowered ds) + 1 := by
  cases ds with
  | nil => contradiction
  | cons d t =>
    have hp := h d (.head _)
    simp only [lowered, Nat.ofDigits_cons]
    omega

theorem nines (k : ℕ) : V (List.replicate k 9) + 1 = 10^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [V, List.replicate_succ, Nat.ofDigits_cons, pow_succ] at *; omega

theorem assemble (l r b mid e u v a c d : ℕ) (hl : l+b=r+a)
    (hh : u=v+d+1) (hn : c+1=e) :
    l + b*mid + b*e*u = r + b*mid + b*e*v + (a + b*c + b*e*d) := by
  nlinarith only [hl, congrArg (fun x : ℕ => b*e*x) hh, congrArg (fun x : ℕ => b*x) hn]

theorem digit_subtraction (p : Pair) (ps : List Pair) (m k : ℕ)
    (h : ∀ q ∈ p::ps, good q) :
    V (input (p::ps) m k) - V (input (p::ps) m k).reverse = V (output p ps k) := by
  let P := p::ps
  have hr : ∀ q ∈ P.reverse, good q := fun q hq => h q (List.mem_reverse.mp hq)
  have hl := lower_start p ps h
  have hh := gaps_below P.reverse hr
  have hd := lowered_one (P.reverse.map gap) (by simp [P]) (by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
    have hq := (hr q hq).1
    simp [gap]; omega)
  have hh' : V (P.reverse.map Prod.snd) =
      V (P.reverse.map Prod.fst) + V (lowered (P.reverse.map gap)) + 1 := by
    rw [hh,hd]; omega
  have eq := assemble _ _ _ (V (List.replicate k m)) _ _ _ _ _ _ hl hh' (nines k)
  have rev : (input P m k).reverse =
      P.map Prod.snd ++ List.replicate k m ++ P.reverse.map Prod.fst := by
    simp [input, List.map_reverse, List.append_assoc]
  change V (input P m k) - V (input P m k).reverse = _
  rw [rev]
  apply Nat.sub_eq_of_eq_add
  simp only [P, input, output, V, Nat.ofDigits_append, List.length_append, List.length_map,
    List.length_reverse, List.length_replicate, List.length_cons, pow_add] at eq ⊢
  ring_nf at eq ⊢
  omega

theorem kap_columns {x : ℕ} {p : Pair} {ps : List Pair} {m k : ℕ}
    (ha : (Nat.digits 10 x).insertionSort (· ≤ ·) = input (p::ps) m k)
    (hgood : ∀ q ∈ p::ps, good q) :
    kap x = V (output p ps k) := by
  have sorted := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
  have perm := List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [ha] at sorted perm
  have hd := ((List.perm_insertionSort (· ≥ ·) (Nat.digits 10 x)).trans
    (perm.symm.trans (List.reverse_perm _).symm)).eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_reverse.mpr sorted : (input (p::ps) m k).reverse.Pairwise (· ≥ ·))
  rw [kap, ha, hd]
  exact digit_subtraction _ _ _ _ hgood

/-- Peeling the two ends of a sorted decimal word finds positive pairs until
the middle is constant. This includes empty words and repdigits. -/
theorem sorted_decomposition (l : List ℕ) (hs : l.Pairwise (· ≤ ·))
    (hd : ∀ d ∈ l, d < 10) :
    ∃ ps m k, l = input ps m k ∧ ∀ q ∈ ps, good q := by
  induction l using List.bidirectionalRecOn with
  | H0 => exact ⟨[],0,0,rfl,by simp⟩
  | H1 a => exact ⟨[],a,1,rfl,by simp⟩
  | Hn a t b ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    obtain ⟨hst,_,hb⟩ := List.pairwise_append.mp ht
    have hab : a ≤ b := ha b (by simp)
    by_cases eq : a = b
    · subst b
      refine ⟨[], a, (a::(t++[a])).length, ?_, by simp⟩
      simp only [input, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil]
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, ?_⟩
      intro d h
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      rcases List.mem_append.mp h with ht | ht
      · exact le_antisymm (hb d ht a (by simp)) (ha d (List.mem_append_left _ ht))
      · simpa using ht
    · obtain ⟨ps,m,k,hh,hgood⟩ := ih hst (fun d h => hd d (by simp [h]))
      refine ⟨(a,b)::ps,m,k,?_,?_⟩
      · rw [hh]
        simp [input, List.reverse_cons, List.append_assoc]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨lt_of_le_of_ne hab eq, hd b (by simp)⟩
        · exact hgood q hq

theorem sorted_input (x : ℕ) :
    ∃ ps m k, (Nat.digits 10 x).insertionSort (· ≤ ·) = input ps m k ∧
      ∀ q ∈ ps, good q := by
  apply sorted_decomposition _ (List.pairwise_insertionSort _ _)
  intro d hd
  exact Nat.digits_lt_base (by decide) ((List.perm_insertionSort _ _).mem_iff.mp hd)

/-- A nontrivial orbit never begins at a repdigit. -/
theorem nontrivial_columns {x : ℕ} (hcycle : kap (kap x) = x) (hproper : x ≠ kap x) :
    ∃ p ps m k, (Nat.digits 10 x).insertionSort (· ≤ ·) = input (p::ps) m k ∧
      (∀ q ∈ p::ps, good q) ∧ kap x = V (output p ps k) := by
  obtain ⟨ps,m,k,h,g⟩ := sorted_input x
  cases ps with
  | nil =>
    have perm := List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)
    rw [h] at perm
    have hp : (Nat.digits 10 x).Perm (List.replicate k m) := by simpa [input] using perm.symm
    have hg := ((List.perm_insertionSort (· ≥ ·) (Nat.digits 10 x)).trans hp).eq_of_pairwise'
      (List.pairwise_insertionSort _ _) (by simp : (List.replicate k m).Pairwise (· ≥ ·))
    have hz : kap x = 0 := by simp [kap, h, input, hg]
    rw [hz] at hcycle
    have hzero : kap 0 = 0 := by decide
    rw [hzero] at hcycle
    exact False.elim (hproper (hcycle.symm.trans hz.symm))
  | cons p ps => exact ⟨p,ps,m,k,h,g,kap_columns h g⟩

theorem kap_length_le (x : ℕ) : (Nat.digits 10 (kap x)).length ≤ (Nat.digits 10 x).length := by
  apply (Nat.digits_length_le_iff (by decide) _).mpr
  let a := (Nat.digits 10 x).insertionSort (· ≤ ·)
  have perm : a.Perm (Nat.digits 10 x) := List.perm_insertionSort _ _
  have hb : ∀ d ∈ a, d < 10 := fun d hd => Nat.digits_lt_base (by decide) (perm.mem_iff.mp hd)
  have h := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hb
  rw [perm.length_eq] at h
  exact lt_of_le_of_lt (Nat.sub_le (V a) _) h

theorem cycle_length {x : ℕ} (h : kap (kap x) = x) :
    (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length := by
  have h' := kap_length_le (kap x)
  rw [h] at h'
  exact le_antisymm (kap_length_le _) h'

theorem lowered_length (ds : List ℕ) : (lowered ds).length = ds.length := by
  cases ds <;> rfl

theorem same_length (p : Pair) (ps : List Pair) (m k : ℕ) :
    (input (p::ps) m k).length = (output p ps k).length := by
  simp [input, output, lowered_length] <;> omega

theorem output_bounds (p : Pair) (ps : List Pair) (k : ℕ) (h : ∀ q ∈ p::ps, good q) :
    ∀ d ∈ output p ps k, d < 10 := by
  have hp := (h p (.head _)).1
  have hlist : ∀ d ∈ (p::ps).reverse.map gap, d < 10 := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
    have ⟨_,h₉⟩ := h q (List.mem_reverse.mp hq)
    unfold gap
    omega
  have hl : ∀ d ∈ lowered ((p::ps).reverse.map gap), d < 10 := by
    cases hh : (p::ps).reverse.map gap with
    | nil => simp [lowered]
    | cons e t =>
      rw [hh] at hlist
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (hlist e (.head _))
      · exact hlist d (.tail _ hd)
  intro d hd
  simp only [output, List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate] at hd
  rcases hd with ((rfl | ⟨q,_,rfl⟩) | ⟨_,rfl⟩) | hlast
  · unfold gap
    omega
  · unfold comp
    omega
  · decide
  · exact hl d hlast

/-- The decimal word from the column rule is the full, unpadded digit list
on every genuine numerical two-cycle. -/
theorem cycle_digits {x : ℕ} (hc : kap (kap x) = x) (hne : x ≠ kap x) :
    ∃ p ps m k, (Nat.digits 10 x).insertionSort (· ≤ ·) = input (p::ps) m k ∧
      (∀ q ∈ p::ps, good q) ∧ Nat.digits 10 (kap x) = output p ps k := by
  obtain ⟨p,ps,m,k,hi,hg,ho⟩ := nontrivial_columns hc hne
  refine ⟨p,ps,m,k,hi,hg,?_⟩
  apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) _ (fun _ h => Nat.digits_lt_base (by decide) h)
    (output_bounds p ps k hg)
  · rw [Nat.ofDigits_digits]
    exact ho
  · rw [cycle_length hc, ← List.length_insertionSort (· ≤ ·) (Nat.digits 10 x), hi, same_length]

end KaprekarColumns

namespace KaprekarColumns
open OMA.S_oeis_a164734

def hit (a d : ℕ) : ℕ := if a=d then 1 else 0

theorem count_head (a d : ℕ) (t : List ℕ) : (a::t).count d = t.count d + hit a d := by
  by_cases h : a=d <;> simp [List.count_cons, hit, h]
end KaprekarColumns

namespace KaprekarColumns
open OMA.S_oeis_a164734

def lowerAt : List Pair → ℕ → ℕ
  | [], _ => 0
  | p::ps, d => max (p.1 - (d - gap p)) (lowerAt ps d)

theorem lowerAt_step (ps : List Pair) (d : ℕ) :
    lowerAt ps (d+1) ≤ lowerAt ps d ∧ lowerAt ps d ≤ lowerAt ps (d+1)+1 := by
  induction ps with
  | nil => simp [lowerAt]
  | cons q ps ih => simp only [lowerAt]; omega

theorem lowerAt_step_choice (ps : List Pair) (d : ℕ) :
    lowerAt ps (d+1) = lowerAt ps d ∨ lowerAt ps (d+1)+1 = lowerAt ps d := by
  have := lowerAt_step ps d
  omega

theorem lowerAt_le {ps : List Pair} (d b : ℕ)
    (h : ∀ q ∈ ps, q.1-(d-gap q) ≤ b) : lowerAt ps d ≤ b := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih => exact max_le (h p (.head _)) (ih (fun q hq => h q (.tail _ hq)))

theorem member_le_lowerAt {q : Pair} {ps : List Pair} (hq : q∈ps) (d : ℕ) :
    q.1-(d-gap q) ≤ lowerAt ps d := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_max_left _ _
    · exact le_trans (ih hq) (le_max_right _ _)

def within (a b : Pair) := b.1 ≤ a.1 ∧ a.2 ≤ b.2

theorem comparable {ps : List Pair}
    (h : ps.Pairwise (fun a b => a.1 ≤ b.1 ∧ b.2 ≤ a.2)) {p q : Pair}
    (hp : p∈ps) (hq : q∈ps) : within p q ∨ within q p := by
  induction ps with
  | nil => contradiction
  | cons r ps ih =>
    obtain ⟨hr,ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with hpr | hpt
    · rcases List.mem_cons.mp hq with hqr | hqt
      · rw [hpr,hqr]
        exact Or.inl ⟨le_rfl,le_rfl⟩
      · rw [hpr]
        exact Or.inr (hr _ hqt)
    · rcases List.mem_cons.mp hq with hqr | hqt
      · rw [hqr]
        exact Or.inl (hr _ hpt)
      · exact ih ht hpt hqt

theorem lowerAt_exact {ps : List Pair}
    (h : ps.Pairwise (fun a b => a.1 ≤ b.1 ∧ b.2 ≤ a.2)) (g : ∀ q∈ps, good q)
    {p : Pair} (hp : p∈ps) : lowerAt ps (gap p) = p.1 := by
  apply le_antisymm
  · apply lowerAt_le
    intro q hq
    obtain ⟨hl,_⟩ := g p hp
    obtain ⟨hl',_⟩ := g q hq
    rcases comparable h hp hq with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> unfold gap <;> omega
  · simpa using member_le_lowerAt hp (gap p)

end KaprekarColumns

namespace KaprekarColumns
open OMA.S_oeis_a164734

def frequency (ps : List Pair) (d : Fin 10) := (ps.map gap).count d.val

theorem weighted_sum (ps : List Pair) (hg : ∀ q∈ps, gap q < 10) (f : ℕ → ℕ) :
    ∑ d : Fin 10, frequency ps d * f d = (ps.map (fun q => f (gap q))).sum := by
  induction ps with
  | nil => simp [frequency]
  | cons q ps ih =>
    let j : Fin 10 := ⟨gap q,hg q (.head _)⟩
    have he (d : Fin 10) : frequency (q::ps) d * f d =
        frequency ps d * f d + if d=j then f d else 0 := by
      unfold frequency
      simp only [List.map_cons,count_head]
      by_cases h : d=j
      · subst d; simp [j,hit,add_mul]
      · have hne : gap q ≠ d.val := fun e => h (Fin.ext e.symm)
        simp [h,hne,hit]
    simp_rw [he]
    rw [Finset.sum_add_distrib, ih (fun p h => hg p (.tail _ h))]
    simp [j,add_comm]

theorem count_weights {ps : List Pair} (hg : ∀ q∈ps, gap q < 10)
    (f : Pair → ℕ) (g : ℕ → ℕ) (agree : ∀ q∈ps, f q = g (gap q)) (d : ℕ) :
    (ps.map f).count d = ∑ j : Fin 10, frequency ps j * hit (g j) d := by
  rw [weighted_sum ps hg (fun i => hit (g i) d)]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,count_head]
    rw [ih (fun q h => hg q (.tail _ h)) (fun q h => agree q (.tail _ h)), agree p (.head _), add_comm]

end KaprekarColumns

namespace KaprekarColumns

structure Layout where
  lower : ℕ
  outerWidth : ℕ
  innerWidth : ℕ
  moves : List Bool
  center : ℕ
  deriving DecidableEq, Repr

def allPaths : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (allPaths n).flatMap fun t => [false::t,true::t]

theorem path_mem {p : List Bool} {n : ℕ} (hp : p.length=n) : p∈allPaths n := by
  subst n
  induction p with
  | nil => simp [allPaths]
  | cons b t ih =>
    apply List.mem_flatMap.mpr
    exact ⟨t,ih,by cases b <;> simp⟩

def path (L : ℕ → ℕ) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => decide (L (i+n) = L (i+n+1)+1) :: path L i n

theorem path_length (L : ℕ → ℕ) (i n : ℕ) : (path L i n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [path,ih]

theorem path_end (L : ℕ → ℕ) (h : ∀ d, L (d+1)=L d ∨ L (d+1)+1=L d)
    (i n : ℕ) : L (i+n) + (path L i n).count true = L i := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    change L (i+n+1) + (decide (L (i+n) = L (i+n+1)+1) :: path L i n).count true = L i
    rcases h (i+n) with eq | eq
    · have hn : ¬ L (i+n) = L (i+n+1)+1 := by omega
      rw [decide_eq_false hn, List.count_cons_of_ne (by decide : false ≠ true), eq,ih]
    · rw [decide_eq_true eq.symm, List.count_cons_self]
      omega

def catalogue : List Layout :=
  (List.range 9).flatMap fun lo =>
  (List.range (9-lo)).flatMap fun outerPred =>
  (List.range (outerPred+1)).flatMap fun innerPred =>
  (allPaths ((outerPred+1)-(innerPred+1))).flatMap fun moves =>
  (List.range (innerPred+2)).map fun offset =>
    ⟨lo,outerPred+1,innerPred+1,moves,lo+moves.count true+offset⟩
theorem in_catalogue (L : ℕ → ℕ) (step : ∀ d, L (d+1)=L d ∨ L (d+1)+1=L d)
    (i M c : ℕ) (hi : 1 ≤ i) (hm : i ≤ M) (hdec : L M+M < 10)
    (hlo : L i ≤ c) (hhi : c ≤ L i+i) :
    ⟨L M,M,i,path L i (M-i),c⟩ ∈ catalogue := by
  have ends := path_end L step i (M-i)
  rw [show i+(M-i)=M by omega] at ends
  unfold catalogue
  apply List.mem_flatMap.mpr
  refine ⟨L M, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨M-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨i-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨path L i (M-i),path_mem (by rw [path_length];omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨c-L i,List.mem_range.mpr (by omega),?_⟩
  congr 1 <;> omega

end KaprekarColumns

namespace KaprekarColumns
open OMA.S_oeis_a164734

theorem path_join (L : ℕ → ℕ) (i a b : ℕ) :
    path L i (a+b) = path L (i+a) b ++ path L i a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (decide (L (i+(a+b)) = L (i+(a+b)+1)+1) :: path L i (a+b)) =
      (decide (L ((i+a)+b) = L ((i+a)+b+1)+1) :: (path L (i+a) b ++ path L i a))
    rw [ih,Nat.add_assoc i a b]

def Layout.leftAt (l : Layout) (j : ℕ) :=
  l.lower + (l.moves.take (l.outerWidth-j)).count true

theorem leftAt_exact (L : ℕ → ℕ) (step : ∀ d, L (d+1)=L d ∨ L (d+1)+1=L d)
    {i j M : ℕ} (hij : i≤j) (hjm : j≤M) (c : ℕ) :
    (Layout.mk (L M) M i (path L i (M-i)) c).leftAt j = L j := by
  unfold Layout.leftAt
  change L M + ((path L i (M-i)).take (M-j)).count true = L j
  rw [show M-i = (j-i)+(M-j) by omega,path_join, show i+(j-i)=j by omega,
      List.take_left' (path_length L j (M-j))]
  simpa only [show j+(M-j)=M by omega] using path_end L step j (M-j)

abbrev Counts := Fin 10 → ℕ

structure LinearHist where
  base : Counts
  col : Fin 10 → Counts

def LinearHist.value (h : LinearHist) (u : Counts) (d : Fin 10) :=
  h.base d + ∑ j : Fin 10, u j * h.col j d

def Layout.inputColumn (l : Layout) (j d : Fin 10) : ℕ :=
  if j=0 then hit l.center d else hit (l.leftAt j) d + hit (l.leftAt j + j.val) d

def outputColumn (j d : Fin 10) : ℕ :=
  if j=0 then hit 9 d else hit j.val d + hit (9-j.val) d

def Layout.input (l : Layout) : LinearHist :=
  ⟨fun d => hit (l.leftAt l.outerWidth) d + hit (l.leftAt l.outerWidth+l.outerWidth) d +
    (if l.innerWidth=l.outerWidth then 0 else hit (l.leftAt l.innerWidth) d + hit (l.leftAt l.innerWidth+l.innerWidth) d),
   l.inputColumn⟩

def Layout.output (l : Layout) : LinearHist :=
  ⟨fun d => hit (10-l.outerWidth) d + hit (l.innerWidth-1) d +
    (if l.innerWidth=l.outerWidth then 0 else hit l.outerWidth d + hit (9-l.innerWidth) d),
   outputColumn⟩

def Layout.enabled (l : Layout) (j : Fin 10) : Prop :=
  j=0 ∨ (l.innerWidth ≤ j.val ∧ j.val ≤ l.outerWidth)

def observed (x : ℕ) : Counts := fun d => (Nat.digits 10 x).count d.val

def Layout.models (l : Layout) (x y : ℕ) (u : Counts) : Prop :=
  (∀ j, 0 < u j → l.enabled j) ∧ (∀ d, observed x d = l.input.value u d) ∧
    (∀ d, observed y d = l.output.value u d)

/-- Redistribute the guaranteed outer and inner pair into the constant part
of a histogram. A single occupied width contributes only one guaranteed pair. -/
theorem split_widths (w : Counts) (i M : Fin 10) (hi : 0<w i) (hM : 0<w M)
    (f : Fin 10 → ℕ) :
    (∑ j, w j*f j) =
      (∑ j, (w j - (if j=M ∨ j=i then 1 else 0))*f j) +
      f M + (if i=M then 0 else f i) := by
  classical
  have extra (j : Fin 10) (hj : 0<w j) : w j*f j=(w j-1)*f j+f j := by
    calc w j*f j = (w j-1+1)*f j := by congr 1; omega
         _ = _ := by simp [Nat.add_mul]
  have split (j : Fin 10) : w j*f j =
      (w j-(if j=M ∨ j=i then 1 else 0))*f j +
        (if j=M then f j else 0) + (if j=i ∧ i≠M then f j else 0) := by
    by_cases hm : j=M
    · subst j
      simpa [show ¬ (M=i ∧ i≠M) by tauto] using extra M hM
    · by_cases h : j=i
      · subst j
        simpa [hm] using extra i hi
      · simp [h,hm]
  simp_rw [split,Finset.sum_add_distrib]
  by_cases h : i=M <;> simp [h]

theorem center_sum (u : Counts) (hu : u 0=0) (k : ℕ) (f : Fin 10 → ℕ) (v : ℕ) :
    (∑ j : Fin 10, (if j=0 then k else u j)*(if j=0 then v else f j)) =
      (∑ j : Fin 10, u j*f j) + k*v := by
  have eq (j : Fin 10) : (if j=0 then k else u j)*(if j=0 then v else f j) =
      u j*f j + (if j=0 then k*v else 0) := by
    by_cases h : j=0 <;> simp [h,hu]
  simp_rw [eq,Finset.sum_add_distrib]
  simp

theorem mul_hit (z m d : ℕ) : z*hit m d = (if m=d then z else 0) := by
  by_cases h : m=d <;> simp [hit,h]
end KaprekarColumns

/-! Width-preserving decimal steps. The nested-pair and histogram arguments are
adapted from bdolan02's two-cycle formalization in PR 101088, using the
column rule of Prichett, Ludington and Lapenta. -/
namespace KaprekarColumns
open OMA.S_oeis_a164734
theorem five_map_eq (x : ℕ) : OMA.S_oeis_a164736.K x = kap x := by
  unfold OMA.S_oeis_a164736.K kap
  rw [List.mergeSort_eq_insertionSort (· ≤ ·), List.mergeSort_eq_insertionSort (· ≥ ·)]

theorem nontrivial_columns_step {x : ℕ} (hw : (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length) (hn : kap x ≠ 0) :
    ∃ p ps m k, (Nat.digits 10 x).insertionSort (· ≤ ·) = input (p::ps) m k ∧
      (∀ q ∈ p::ps, good q) ∧ kap x = V (output p ps k) := by
  obtain ⟨ps,m,k,h,g⟩ := sorted_input x
  cases ps with
  | nil =>
    have perm := List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)
    rw [h] at perm
    have hp : (Nat.digits 10 x).Perm (List.replicate k m) := by simpa [input] using perm.symm
    have hg := ((List.perm_insertionSort (· ≥ ·) (Nat.digits 10 x)).trans hp).eq_of_pairwise'
      (List.pairwise_insertionSort _ _) (by simp : (List.replicate k m).Pairwise (· ≥ ·))
    have hz : kap x = 0 := by simp [kap, h, input, hg]
    exact (hn hz).elim
  | cons p ps => exact ⟨p,ps,m,k,h,g,kap_columns h g⟩

theorem cycle_digits_step {x : ℕ} (hw : (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length) (hn : kap x ≠ 0) :
    ∃ p ps m k, (Nat.digits 10 x).insertionSort (· ≤ ·) = input (p::ps) m k ∧
      (∀ q ∈ p::ps, good q) ∧ Nat.digits 10 (kap x) = output p ps k := by
  obtain ⟨p,ps,m,k,hi,hg,ho⟩ := nontrivial_columns_step hw hn
  refine ⟨p,ps,m,k,hi,hg,?_⟩
  apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) _ (fun _ h => Nat.digits_lt_base (by decide) h)
    (output_bounds p ps k hg)
  · rw [Nat.ofDigits_digits]
    exact ho
  · rw [hw, ← List.length_insertionSort (· ≤ ·) (Nat.digits 10 x), hi, same_length]

theorem balance_step {x : ℕ} (hw : (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length) (hn : kap x ≠ 0) :
    ∃ (p : Pair) (ps : List Pair) (m k inner : ℕ),
      (Nat.digits 10 x).insertionSort (· ≤ ·) = input (p::ps) m k ∧
      (∀ q ∈ p::ps, good q) ∧
      (p::ps).Pairwise (fun a b => a.1 ≤ b.1 ∧ b.2 ≤ a.2) ∧
      inner ∈ ((p::ps).map gap) ∧
      (∀ q ∈ p::ps, inner ≤ gap q ∧ gap q ≤ gap p) ∧
      (∀ d, (Nat.digits 10 x).count d =
        ((p::ps).map Prod.fst).count d + ((p::ps).map Prod.snd).count d + (if m=d then k else 0)) ∧
      (∀ d, (Nat.digits 10 (kap x)).count d + hit (comp p) d + hit inner d =
        ((p::ps).map gap).count d + ((p::ps).map comp).count d +
         (if 9=d then k else 0) + hit (10-gap p) d + hit (inner-1) d) := by
  obtain ⟨p,ps,m,k,hi,hg,ho⟩ := cycle_digits_step hw hn
  let P := p::ps
  have hs := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [hi] at hs
  have hs' : (P.map Prod.fst).Pairwise (· ≤ ·) ∧
      (P.reverse.map Prod.snd).Pairwise (· ≤ ·) :=
    ⟨(List.pairwise_append.mp (List.pairwise_append.mp hs).1).1,(List.pairwise_append.mp hs).2.1⟩
  have hL : P.Pairwise (fun a b => a.1 ≤ b.1) := List.pairwise_map.mp hs'.1
  have hR : P.Pairwise (fun a b => b.2 ≤ a.2) := List.pairwise_reverse.mp (List.pairwise_map.mp hs'.2)
  have pairwiseBoth {l : List Pair} (a : l.Pairwise (fun u v => u.1≤v.1))
      (b : l.Pairwise (fun u v => v.2≤u.2)) :
      l.Pairwise (fun u v => u.1≤v.1 ∧ v.2≤u.2) := by
    induction l with
    | nil => simp
    | cons u t ih =>
      obtain ⟨a,at'⟩ := List.pairwise_cons.mp a
      obtain ⟨b,bt'⟩ := List.pairwise_cons.mp b
      exact List.pairwise_cons.mpr ⟨fun v h => ⟨a v h,b v h⟩, ih at' bt'⟩
  have both := pairwiseBoth hL hR
  obtain ⟨r,t,hr⟩ := List.exists_cons_of_ne_nil (show P.reverse ≠ [] by simp [P])
  have rev : P = t.reverse ++ [r] := by simpa using congrArg List.reverse hr
  have mem : r ∈ P := List.mem_reverse.mp (hr ▸ List.mem_cons_self)
  have hip := List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [hi] at hip
  refine ⟨p,ps,m,k,gap r,hi,hg,both,List.mem_map.mpr ⟨r,mem,rfl⟩,?_,?_,?_⟩
  · intro q hq
    constructor
    · have e := both
      change q ∈ P at hq
      rw [rev] at e hq
      rcases List.mem_append.mp hq with hq | hq
      · have ⟨ha,hb⟩ := (List.pairwise_append.mp e).2.2 q hq r (by simp)
        unfold gap
        omega
      · simpa [List.mem_singleton.mp hq]
    · rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · have ⟨ha,hb⟩ := (List.pairwise_cons.mp both).1 q hq
        unfold gap
        omega
  · intro d
    rw [← hip.count_eq d]
    simp only [input, List.count_append, List.count_replicate, beq_iff_eq, List.map_reverse, List.count_reverse]
    omega
  · intro d
    have raw : (P.map gap).count d = (t.map gap).count d + hit (gap r) d := by
      rw [← List.count_reverse, ← List.map_reverse, hr]
      exact count_head _ _ _
    rw [ho]
    change (output p ps k).count d + hit (comp p) d + hit (gap r) d =
      (P.map gap).count d + ((p::ps).map comp).count d + _ + _ + _
    rw [raw]
    simp only [output]
    change (((10 - gap p)::ps.map comp) ++ List.replicate k 9 ++ lowered (P.reverse.map gap)).count d +
       hit (comp p) d + hit (gap r) d = _
    rw [hr]
    simp only [List.map_cons, lowered, List.count_append, List.count_replicate, beq_iff_eq, count_head]
    omega

theorem cycle_layout_step {x : ℕ} (hw : (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length) (hn : kap x ≠ 0) :
    ∃ (p : Pair) (ps : List Pair) (m k inner : ℕ) (L : ℕ → ℕ),
      1 ≤ inner ∧ inner ≤ gap p ∧ gap p ≤ 9 ∧
      (∀ d, L (d+1) = L d ∨ L (d+1)+1 = L d) ∧
      (∀ q∈p::ps, inner ≤ gap q ∧ gap q ≤ gap p ∧ q=(L (gap q),L (gap q)+gap q)) ∧
      (∀ d, (Nat.digits 10 x).count d =
        ((p::ps).map Prod.fst).count d + ((p::ps).map Prod.snd).count d + (if m=d then k else 0)) ∧
      (∀ d, (Nat.digits 10 (kap x)).count d + hit (comp p) d + hit inner d =
        ((p::ps).map gap).count d + ((p::ps).map comp).count d + (if 9=d then k else 0) +
        hit (10-gap p) d + hit (inner-1) d) := by
  obtain ⟨p,ps,m,k,i,_,g,sorted,hi,bounds,hx,hy⟩ := balance_step hw hn
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  have ⟨hlr,_⟩ := g r hr
  have ⟨hlp,hbp⟩ := g p (.head _)
  refine ⟨p,ps,m,k,gap r,lowerAt (p::ps),by unfold gap;omega,(bounds r hr).2,
    by unfold gap;omega,lowerAt_step_choice _,?_,hx,hy⟩
  intro q hq
  have h := lowerAt_exact sorted g hq
  have hq' := (g q hq).1
  refine ⟨(bounds _ hq).1,(bounds _ hq).2,Prod.ext h.symm ?_⟩
  change q.2 = lowerAt (p::ps) (gap q) + gap q
  rw [h]
  unfold gap
  omega

theorem cycle_weights_step {x : ℕ} (hw : (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length) (hn : kap x ≠ 0) :
    ∃ (L : ℕ → ℕ) (w : Fin 10 → ℕ) (i M : Fin 10) (m k : ℕ),
      1 ≤ i.val ∧ i.val ≤ M.val ∧ 0 < w i ∧ 0 < w M ∧ L M + M.val < 10 ∧
      (∀ d, L (d+1) = L d ∨ L (d+1)+1 = L d) ∧
      (∀ d, 0 < w d → i.val ≤ d.val ∧ d.val ≤ M.val) ∧
      (0 < k → L i ≤ m ∧ m ≤ L i+i.val) ∧
      (∀ d, (Nat.digits 10 x).count d =
        (∑ j : Fin 10, w j * hit (L j) d) + (∑ j : Fin 10, w j * hit (L j+j.val) d) +
         (if m=d then k else 0)) ∧
      (∀ d, (Nat.digits 10 (kap x)).count d + hit (9-M.val) d + hit i.val d =
        (∑ j : Fin 10, w j * hit j.val d) + (∑ j : Fin 10, w j * hit (9-j.val) d) +
         (if 9=d then k else 0) + hit (10-M.val) d + hit (i.val-1) d) := by
  obtain ⟨p,ps,m,k,inner,sortEq,goodPairs,ord,hm,extremes,hx,hy⟩ := balance_step hw hn
  let P := p::ps
  let L := lowerAt P
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have hgap : ∀ q∈P, gap q < 10 := by
    intro q h
    have hq := (goodPairs q h).2
    unfold gap; omega
  let i : Fin 10 := ⟨gap r,hgap r hr⟩
  let M : Fin 10 := ⟨gap p,hgap p (.head _)⟩
  have pc {q : Pair} (hq : q∈P) : L (gap q) = q.1 := lowerAt_exact ord goodPairs hq
  have ph {q : Pair} (hq : q∈P) : L (gap q)+gap q = q.2 := by
    rw [pc hq]
    have g := (goodPairs q hq).1
    unfold gap; omega
  have pos {q : Pair} (hq : q∈P) : 0 < frequency P ⟨gap q,hgap q hq⟩ :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have gr := (goodPairs r hr).1
  refine ⟨L, frequency P,i,M,m,k,by change 1 ≤ gap r;unfold gap;omega,(extremes r hr).2,
    pos hr,pos (.head _),?_,lowerAt_step_choice P,?_,?_,?_,?_⟩
  · change L (gap p)+gap p < 10
    rw [ph (.head _)]
    exact (goodPairs p (.head _)).2
  · intro d hd
    obtain ⟨q,hq,he⟩ := List.mem_map.mp (List.count_pos_iff.mp hd)
    change gap r ≤ d.val ∧ d.val ≤ gap p
    rw [← he]
    exact extremes q hq
  · intro hk
    change L (gap r) ≤ m ∧ m ≤ L (gap r)+gap r
    rw [ph hr,pc hr]
    have sorted := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
    rw [sortEq] at sorted
    have hmem : m ∈ List.replicate k m := List.mem_replicate.mpr ⟨by omega,rfl⟩
    have lo : r.1 ∈ P.map Prod.fst := List.mem_map.mpr ⟨r,hr,rfl⟩
    have hi : r.2 ∈ P.reverse.map Prod.snd := List.mem_map.mpr ⟨r,List.mem_reverse.mpr hr,rfl⟩
    exact ⟨(List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2 _ lo _ hmem,
      (List.pairwise_append.mp sorted).2.2 _ (List.mem_append_right _ hmem) _ hi⟩
  · intro d
    rw [hx]
    change (P.map Prod.fst).count d + (P.map Prod.snd).count d + _ = _
    rw [count_weights hgap Prod.fst L (fun q h => (pc h).symm),
      count_weights hgap Prod.snd (fun n => L n+n) (fun q h => (ph h).symm)]
  · intro d
    change (Nat.digits 10 (kap x)).count d + hit (comp p) d + hit (gap r) d = _
    rw [hy]
    rw [count_weights hgap gap id (fun _ _ => rfl),
      count_weights hgap comp (fun n => 9-n) (fun _ _ => rfl)]
    rfl

theorem cycle_catalogue_step {x : ℕ} (hw : (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length)
    (hn : kap x ≠ 0) :
    ∃ (l : Layout) (L : ℕ → ℕ) (w : Fin 10 → ℕ) (i M : Fin 10) (k : ℕ),
      l∈catalogue ∧ l.lower=L M ∧ l.innerWidth=i.val ∧ l.outerWidth=M.val ∧
      l.moves=path L i (M.val-i.val) ∧
      (∀ d, L (d+1) = L d ∨ L (d+1)+1 = L d) ∧
      0 < w i ∧ 0 < w M ∧ (∀ j, 0 < w j → i.val ≤ j.val ∧ j.val ≤ M.val) ∧
      (∀ d, (Nat.digits 10 x).count d =
        (∑ j : Fin 10, w j * hit (L j) d) + (∑ j : Fin 10, w j * hit (L j+j.val) d) +
         (if l.center=d then k else 0)) ∧
      (∀ d, (Nat.digits 10 (OMA.S_oeis_a164734.kap x)).count d + hit (9-M.val) d + hit i.val d =
        (∑ j : Fin 10, w j * hit j.val d) + (∑ j : Fin 10, w j * hit (9-j.val) d) +
         (if 9=d then k else 0) + hit (10-M.val) d + hit (i.val-1) d) := by
  obtain ⟨L,w,i,M,m,k,hi,hm,wi,wM,hdec,step,occupied,center,hx,hy⟩ := cycle_weights_step hw hn
  let c := if k=0 then L i else m
  have hcenter : L i ≤ c ∧ c ≤ L i+i.val := by
    by_cases h : k=0
    · simp [c,h]
    · simpa [c,h] using center (by omega)
  let l : Layout := ⟨L M,M,i,path L i (M.val-i.val),c⟩
  refine ⟨l,L,w,i,M,k,in_catalogue L step _ _ c hi hm hdec hcenter.1 hcenter.2,
    rfl,rfl,rfl,rfl,step,wi,wM,occupied,?_,hy⟩
  intro d
  rw [hx]
  change _ = _ + (if c=d then k else 0)
  by_cases h : k=0 <;> simp [c,h]

theorem cycle_models_step {x : ℕ} (hw : (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length) (hn : kap x ≠ 0) :
    ∃ l ∈ catalogue, ∃ u, l.models x (kap x) u := by
  obtain ⟨L,w,i,M,m,k,hi,hiM,wi,wM,dec,step,occ,ctr,hx,hy⟩ := cycle_weights_step hw hn
  let c := if k=0 then L i else m
  let l : Layout := ⟨L M,M.val,i.val,path L i (M.val-i.val),c⟩
  have center : L i ≤ c ∧ c ≤ L i+i.val := by
    by_cases h : k=0
    · simp [c,h]
    · simpa [c,h] using ctr (by omega)
  have lef {j : Fin 10} (hj : i.val ≤ j.val ∧ j.val ≤ M.val) : l.leftAt j = L j :=
    leftAt_exact L step hj.1 hj.2 c
  let rem : Counts := fun j => w j - if j=M ∨ j=i then 1 else 0
  let u : Counts := fun j => if j=0 then k else rem j
  have z : w 0=0 := by by_contra h; have hh := (occ 0 (by omega)).1; change i.val ≤ 0 at hh; omega
  have rz : rem 0=0 := by simp [rem,z]
  refine ⟨l,in_catalogue L step _ _ _ hi hiM dec center.1 center.2,u,?_,?_,?_⟩
  · intro j h
    by_cases hj : j=0
    · exact Or.inl hj
    · have pos : 0 < w j := by simp [u,rem,hj] at h; omega
      exact Or.inr (occ j pos)
  · intro d
    let f (j : Fin 10) := hit (l.leftAt j) d + hit (l.leftAt j+j.val) d
    have same (j : Fin 10) : w j*(hit (L j) d + hit (L j+j.val) d) = w j*f j := by
      by_cases h : 0<w j
      · simp [f,lef (occ j h)]
      · simp [show w j=0 by omega]
    have sumEq := split_widths w i M wi wM f
    have cc : (if m=d.val then k else 0) = k*hit c d := by
      rw [mul_hit]; by_cases h : k=0 <;> simp [c,h]
    change (Nat.digits 10 x).count d.val = l.input.base d + _
    rw [hx,← Finset.sum_add_distrib]
    simp_rw [← Nat.mul_add,same]
    rw [sumEq,cc]
    change _ = l.input.base d + ∑ j : Fin 10, (if j=0 then k else rem j)*(if j=0 then hit c d else f j)
    rw [center_sum rem rz]
    have fi : (i=M) ↔ i.val=M.val := Fin.ext_iff
    simp only [Layout.input,l,← fi]
    dsimp [f,l,rem]
    split <;> omega
  · intro d
    let f (j : Fin 10) := hit j.val d + hit (9-j.val) d
    have sumEq := split_widths w i M wi wM f
    have eq := hy d.val
    rw [← Finset.sum_add_distrib] at eq
    simp_rw [← Nat.mul_add] at eq
    change _ = (∑ j, w j*f j) + _ + _ + _ at eq
    rw [sumEq,← mul_hit] at eq
    change _ = l.output.base d + ∑ j : Fin 10, (if j=0 then k else rem j)*(if j=0 then hit 9 d else f j)
    rw [center_sum rem rz]
    change (Nat.digits 10 (kap x)).count d.val = _
    have fi : (i=M) ↔ i.val=M.val := Fin.ext_iff
    simp only [Layout.output,l,← fi]
    by_cases he : i=M
    · subst M; simp only [if_true,add_zero] at *
      dsimp [f,rem] at *; omega
    · simp only [he,if_false] at *
      dsimp [f,rem] at *; omega

end KaprekarColumns

namespace KaprekarColumns
open OMA.S_oeis_a164734

abbrev Mask := Fin 10 → Bool

def allowedBy (u : Counts) (v : Mask) : Prop := ∀ j, 0<u j → v j=true

def mayHave (a : LinearHist) (v : Mask) (d : Fin 10) : Bool :=
  decide (0<a.base d ∨ ∃ j, v j=true ∧ 0<a.col j d)

def requiredFits (a b : LinearHist) (v : Mask) : Bool :=
  decide (∀ d, 0<a.base d → mayHave b v d=true)
theorem base_le_value (a : LinearHist) (u : Counts) (d : Fin 10) : a.base d ≤ a.value u d :=
  Nat.le_add_right ..
theorem column_le_value (a : LinearHist) (u : Counts) (j d : Fin 10) :
    u j * a.col j d ≤ a.value u d := by
  apply (Finset.single_le_sum (f:=fun j => u j * a.col j d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
  exact Nat.le_add_left ..

theorem mayHave_of_pos {a : LinearHist} {u : Counts} {v : Mask} (ad : allowedBy u v)
    {d : Fin 10} (h : 0<a.value u d) : mayHave a v d=true := by
  apply decide_eq_true
  unfold LinearHist.value at h
  rcases Nat.add_pos_iff_pos_or_pos.mp h with h | h
  · exact Or.inl h
  · obtain ⟨j,_,hj⟩ := Finset.sum_pos_iff.mp h
    have hu : 0<u j := by by_contra! hz; simp [show u j=0 by omega] at hj
    have hc : 0<a.col j d := by by_contra! hz; simp [show a.col j d=0 by omega] at hj
    exact Or.inr ⟨j,ad j hu,hc⟩

theorem preserve_base {a b : LinearHist} {u w : Counts} {v : Mask}
    (eq : ∀ d, a.value u d=b.value w d) (hw : allowedBy w v) : requiredFits a b v=true := by
  apply decide_eq_true
  intro d hd
  exact mayHave_of_pos hw (eq d ▸ (hd.trans_le (base_le_value a u d)))
def initial (a : Layout) : Mask := fun j => decide (j=0 ∨ (a.innerWidth≤j.val ∧ j.val≤a.outerWidth))
end KaprekarColumns

namespace FiveCert
open KaprekarColumns
open OMA.S_oeis_a164734

abbrev Block := Pair × ℕ
def pairs (bs : List Block) : List Pair := bs.flatMap fun b => List.replicate b.2 b.1
def labels (bs : List Block) (f : Pair → ℕ) : KaprekarRuns.Runs :=
  bs.map fun b => (f b.1,b.2)
def total (bs : List Block) (f : Pair → ℕ) (d : ℕ) : ℕ :=
  (bs.map fun b => if f b.1=d then b.2 else 0).sum

theorem map_pairs (bs : List Block) (f : Pair → ℕ) :
    (pairs bs).map f = KaprekarRuns.expand (labels bs f) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [pairs,labels,KaprekarRuns.expand] at ih ⊢; exact ih

theorem count_pairs (bs : List Block) (f : Pair → ℕ) (d : ℕ) :
    ((pairs bs).map f).count d = total bs f d := by
  rw [map_pairs, KaprekarRuns.count_expand]
  simp [labels,total,Function.comp_def]

theorem reverse_pairs (bs : List Block) : (pairs bs).reverse = pairs bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b t ih => simp [pairs, List.reverse_cons] at ih ⊢; exact ih

theorem first_pairs {bs : List Block} {p : Pair} {n : ℕ} (h : bs.head?=some (p,n))
    (hn : 0<n) : ∃ t, pairs bs=p::t := by
  cases bs with
  | nil => simp at h
  | cons b bs =>
    have hb : b=(p,n) := Option.some.inj h
    subst b
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact ⟨List.replicate k p ++ pairs bs,by simp [pairs,List.replicate_succ]⟩

def src (bs : List Block) (m k : ℕ) : KaprekarRuns.Runs :=
  labels bs Prod.fst ++ [(m,k)] ++ labels bs.reverse Prod.snd

theorem input_src (bs : List Block) (m k : ℕ) :
    input (pairs bs) m k = KaprekarRuns.expand (src bs m k) := by
  simp [src,input,KaprekarRuns.expand_append,KaprekarRuns.expand,reverse_pairs,map_pairs,List.append_assoc]

theorem scalar_step {x : ℕ} {bs : List Block} {p r : Pair} {np nr m k : ℕ}
    (first : bs.head?=some (p,np)) (last : bs.reverse.head?=some (r,nr))
    (hfp : 0<np) (hlp : 0<nr) (hm : m<10)
    (bounds : ∀ b∈bs, good b.1)
    (sorted : (src bs m k).Pairwise (fun a b => a.1≤b.1))
    (width : (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length)
    (hin : ∀ d : Fin 10, observed x d =
      total bs Prod.fst d + total bs Prod.snd d + (if m=d.val then k else 0)) :
    ∀ d : Fin 10, observed (kap x) d + hit (comp p) d + hit (gap r) d =
      total bs gap d + total bs comp d + (if 9=d.val then k else 0) +
      hit (10-gap p) d + hit (gap r-1) d := by
  let P := pairs bs
  obtain ⟨ps,hps⟩ := first_pairs first hfp
  obtain ⟨t,ht⟩ := first_pairs last hlp
  have hr : P.reverse=r::t := (reverse_pairs bs).trans ht
  have hg : ∀ q∈P, good q := by
    intro q h
    obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp h
    exact (List.mem_replicate.mp hq).2 ▸ bounds b hb
  have digitbound : ∀ d∈input P m k, d<10 := by
    intro d hd
    simp only [input,List.mem_append,List.mem_map,List.mem_replicate,List.mem_reverse] at hd
    rcases hd with (⟨q,hq,rfl⟩ | ⟨_,rfl⟩) | ⟨q,hq,rfl⟩
    · exact (hg q hq).1.trans (hg q hq).2
    · exact hm
    · exact (hg q hq).2
  have hperm : (Nat.digits 10 x).Perm (input P m k) := by
    apply List.perm_iff_count.mpr
    intro d
    by_cases hd : d<10
    · have hh := hin ⟨d,hd⟩
      simpa only [observed, input, List.count_append, List.map_reverse, List.count_reverse,
        List.count_replicate, beq_iff_eq, P, count_pairs, add_assoc, add_left_comm, add_comm] using hh
    · rw [List.count_eq_zero_of_not_mem (fun h => hd (Nat.digits_lt_base (by decide) h)),
          List.count_eq_zero_of_not_mem (fun h => hd (digitbound _ h))]
  have hpairs : (input P m k).Pairwise (· ≤ ·) := by
    rw [show P=pairs bs from rfl, input_src]
    exact KaprekarRuns.sorted_expand _ sorted
  have heq := ((List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)).trans hperm).eq_of_pairwise'
    (List.pairwise_insertionSort _ _) hpairs
  have hhead : P=p::ps := hps
  rw [hhead] at heq hg
  have cap := kap_columns heq hg
  have hword : Nat.digits 10 (kap x) = output p ps k := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1<10) _ (fun _ h => Nat.digits_lt_base (by decide) h)
      (output_bounds p ps k hg)
    · simpa only [Nat.ofDigits_digits] using cap
    · rw [width, ← List.length_insertionSort (· ≤ ·) (Nat.digits 10 x), heq,same_length]
  intro d
  have raw : (P.map gap).count d.val = (t.map gap).count d.val + hit (gap r) d := by
    rw [← List.count_reverse, ← List.map_reverse, hr]
    exact count_head _ _ _
  change (Nat.digits 10 (kap x)).count d.val + _ + _ = _
  rw [hword, ← count_pairs, ← count_pairs]
  change (output p ps k).count d.val + _ + _ =
    (P.map gap).count d.val + (P.map comp).count d.val + _ + _ + _
  rw [raw,hhead]
  rw [hhead] at hr
  simp only [output,hr,List.map_cons,lowered,List.count_append,List.count_replicate,
    beq_iff_eq,count_head]
  omega

end FiveCert

namespace FiveCert
open KaprekarColumns
theorem path_width {p : List Bool} {n : ℕ} (h : p∈allPaths n) : p.length=n := by
  induction n generalizing p with
  | zero => simpa [allPaths] using congrArg List.length (show p=[] by simpa [allPaths] using h)
  | succ n ih =>
    simp only [allPaths,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at h
    obtain ⟨a,ha,h|h⟩ := h <;> subst p <;> simp [ih ha]

structure LayoutBounds (l : Layout) : Prop where
  positive : 0<l.innerWidth
  order : l.innerWidth≤l.outerWidth
  maximum : l.lower+l.outerWidth<10
  contains : ∀ j : ℕ, l.innerWidth≤j → j≤l.outerWidth →
    l.leftAt j ≤ l.center ∧ l.center ≤ l.leftAt j+j ∧ l.leftAt j+j<10

theorem layoutBounds {l : Layout} (hl : l∈catalogue) : LayoutBounds l := by
  simp only [catalogue,List.mem_flatMap,List.mem_range,List.mem_map] at hl
  obtain ⟨a,ha,b,hb,c,hc,m,hm,d,hd,rfl⟩ := hl
  have sz := path_width hm
  constructor
  · exact Nat.zero_lt_succ _
  · dsimp; omega
  · dsimp; omega
  · intro j low high
    dsimp [Layout.leftAt] at *
    have cc := congrArg (List.count true) (List.take_append_drop (b+1-j) m)
    rw [List.count_append] at cc
    have takeLe := List.count_le_length (a:=true) (l:=m.take (b+1-j))
    have dropLe := List.count_le_length (a:=true) (l:=m.drop (b+1-j))
    rw [List.length_take] at takeLe
    rw [List.length_drop] at dropLe
    omega

end FiveCert

namespace FiveCert
open KaprekarColumns

abbrev GapID := ℕ × ℕ
def gapID (l : Layout) : GapID := (l.innerWidth,l.outerWidth)
def gapOrder : List GapID := [(4, 5), (5, 6), (3, 5), (5, 7), (2, 5), (5, 8), (1, 5), (5, 9), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (1, 2), (2, 3), (3, 4), (6, 7), (7, 8), (8, 9), (1, 3), (2, 4), (4, 6), (6, 8), (7, 9), (1, 4), (3, 6), (4, 7), (6, 9), (2, 6), (3, 7), (4, 8), (1, 6), (2, 7), (3, 8), (4, 9), (1, 7), (3, 9), (2, 8), (2, 9), (1, 8), (1, 9)]

theorem ordered_gaps (i H : Fin 10) (lo : (1 : ℕ) ≤ i.val) (hi : i.val≤H.val) :
    (i.val,H.val)∈gapOrder := by
  revert lo hi
  fin_cases i <;> fin_cases H <;> decide +kernel
end FiveCert

namespace FiveCert
open KaprekarColumns OMA.S_oeis_a164736

open Classical in
attribute [-instance] Nat.decidableBallLT in
theorem mem_pts_iff {n x : ℕ} : x ∈ pts n ↔ x<10^n ∧ Function.minimalPeriod K x=5 ∧
    ∀ i : ℕ, i<5 → (Nat.digits 10 ((K^[i]) x)).length=n := by
  classical
  simp only [pts,Finset.mem_filter,Finset.mem_range]
end FiveCert

namespace FiveCert
open KaprekarColumns OMA.S_oeis_a164734
open OMA.S_oeis_a164736 (K pts)

theorem orbit_mem {n x : ℕ} (hx : x∈pts n) (j : ℕ) : ((K^[j]) x)∈pts n := by
  obtain ⟨_,hp,ws⟩ := mem_pts_iff.mp hx
  have per := Function.isPeriodicPt_minimalPeriod K x
  rw [hp] at per
  have len (i : ℕ) : (Nat.digits 10 ((K^[i]) x)).length=n := by
    rw [← per.iterate_mod_apply i]
    exact ws _ (Nat.mod_lt _ (by decide))
  apply mem_pts_iff.mpr
  refine ⟨?_,?_,?_⟩
  · simpa only [len] using Nat.lt_base_pow_length_digits (m:=(K^[j]) x) (by decide : 1<10)
  · exact (Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts (by decide : 0<5) per) j).trans hp
  · intro i _
    rw [← Function.iterate_add_apply]
    exact len _
end FiveCert

namespace FiveCert
open OMA.S_oeis_a164734

def Width (x : ℕ) := (Nat.digits 10 (kap x)).length=(Nat.digits 10 x).length
end FiveCert

namespace FiveCert
open KaprekarColumns OMA.S_oeis_a164736

theorem periodic_widths_of_points {n y : ℕ} (hy : y∈pts n) :
    Function.IsPeriodicPt OMA.S_oeis_a164734.kap 5 y ∧
    ∀ t : ℕ, t<5 → Width ((OMA.S_oeis_a164734.kap^[t]) y) := by
  have maps : K=OMA.S_oeis_a164734.kap := funext five_map_eq
  obtain ⟨_,hp,ws⟩ := mem_pts_iff.mp hy
  have per := Function.isPeriodicPt_minimalPeriod K y
  rw [hp] at per
  have len (t : ℕ) : (Nat.digits 10 ((K^[t]) y)).length=n := by
    rw [←per.iterate_mod_apply t];exact ws _ (Nat.mod_lt _ (by decide))
  rw [←maps]
  refine ⟨per,?_⟩
  intro t _
  unfold Width
  rw [←maps]
  simpa only [Function.iterate_succ_apply'] using (len (t+1)).trans (len t).symm
end FiveCert

namespace FiveCert.Gap25
open KaprekarColumns OMA.S_oeis_a164736

theorem preceding_step {n x : ℕ} (hx : x∈pts n) :
    ∃ z∈pts n, ∃ p∈catalogue, ∃ v, K z=x ∧ p.models z x v := by
  let z := (K^[4]) x
  have hz : z∈pts n := orbit_mem hx 4
  have per := Function.isPeriodicPt_minimalPeriod K x
  rw [(mem_pts_iff.mp hx).2.1] at per
  have ret : OMA.S_oeis_a164734.kap z=x := (five_map_eq z).symm.trans per.eq
  have nz : x≠0 := by
    intro eq
    have hp := (mem_pts_iff.mp hx).2.1
    rw [eq] at hp
    have fixed : Function.IsFixedPt K 0 := by rw [Function.IsFixedPt,five_map_eq];decide
    have := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr fixed
    omega
  have width : Width z := (periodic_widths_of_points hz).2 0 (by decide)
  obtain ⟨p,hp,v,step⟩ := cycle_models_step (x:=z) width (by rwa [ret])
  rw [ret] at step
  exact ⟨z,hz,p,hp,v,per.eq,step⟩
end FiveCert.Gap25

namespace FiveCert.Gap35
open KaprekarColumns

abbrev Cell := Layout × GapID

/-- The output matrix and the allowed weights depend only on these two endpoints. -/
def previous (g : GapID) : Layout := ⟨0,g.2,g.1,[],0⟩

def fits (s : Cell) : Bool :=
  requiredFits s.1.input (previous s.2).output (initial (previous s.2)) &&
  requiredFits (previous s.2).output s.1.input (initial s.1)
def matched (s : Cell) (u v : Counts) : Prop :=
  allowedBy u (initial s.1) ∧ allowedBy v (initial (previous s.2)) ∧
  s.1.input.value u = (previous s.2).output.value v
def masked (l : Layout) (h : LinearHist) (u : Counts) (d : Fin 10) :=
  h.base d + ∑ j : Fin 10, (if initial l j then h.col j d else 0) * u j

theorem masked_eq {l : Layout} {h : LinearHist} {u : Counts} (ok : allowedBy u (initial l))
    (d : Fin 10) : masked l h u d=h.value u d := by
  unfold masked LinearHist.value
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  cases e : initial l j with
  | true => simp [Nat.mul_comm]
  | false =>
    have z : u j=0 := by
      by_contra nz
      have := ok j (Nat.pos_of_ne_zero nz)
      simp [e] at this
    simp [z]

theorem matched_digit {s : Cell} {u v : Counts} (ok : matched s u v) (d : Fin 10) :
    masked s.1 s.1.input u d = masked (previous s.2) (previous s.2).output v d := by
  rw [masked_eq ok.1, masked_eq ok.2.1]
  exact congrFun ok.2.2 d
end FiveCert.Gap35

namespace FiveCert.Gap35
open KaprekarColumns

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
abbrev DigitMasks := ℕ × ℕ

def describes (h : LinearHist) (v : Mask) (m : DigitMasks) := (List.finRange 10).all fun d =>
  decide ((0<h.base d ↔ m.1.testBit d.val=true) ∧ (mayHave h v d=m.2.testBit d.val))

def compatibleMasks (m n : DigitMasks) := (List.finRange 10).all fun d =>
  decide ((m.1.testBit d.val=true → n.2.testBit d.val=true) ∧
    (n.1.testBit d.val=true → m.2.testBit d.val=true))

theorem compatible_of_fits {l : Layout} {g : GapID} {m n : DigitMasks}
    (curr : describes l.input (initial l) m=true)
    (prev : describes (previous g).output (initial (previous g)) n=true)
    (ok : fits (l,g)=true) : compatibleMasks m n=true := by
  have both := Bool.and_eq_true_iff.mp ok
  have f : ∀ d, 0<l.input.base d → mayHave (previous g).output (initial (previous g)) d=true :=
    of_decide_eq_true both.1
  have r : ∀ d, 0<(previous g).output.base d → mayHave l.input (initial l) d=true :=
    of_decide_eq_true both.2
  apply List.all_eq_true.mpr
  intro d hd
  have a := of_decide_eq_true (List.all_eq_true.mp curr d hd)
  have b := of_decide_eq_true (List.all_eq_true.mp prev d hd)
  exact decide_eq_true ⟨fun p => b.2 ▸ f d (a.1.mpr p), fun p => a.2 ▸ r d (b.1.mpr p)⟩


def incomingMasks : List (GapID × DigitMasks) := [
  ((3,5),(100,636)), ((5,7),(152,764)), ((2,5),(162,766)), ((5,8),(276,1022)), ((1,5),(289,1023)), ((5,9),(530,1023)), ((1,1),(513,771)), ((2,2),(258,902)), ((3,3),(132,716)), ((4,4),(72,632)), ((5,5),(48,560)), ((6,6),(48,632)), ((7,7),(72,716)), ((8,8),(132,902)), ((9,9),(258,771)), ((1,2),(261,903)), ((2,3),(138,718)), ((3,4),(84,636)), ((6,7),(168,748)), ((7,8),(324,966)), ((8,9),(642,899)), ((1,3),(393,975)), ((2,4),(210,766)), ((4,6),(120,632)), ((6,8),(300,1006)), ((7,9),(582,967)), ((1,4),(337,1023)), ((3,6),(84,636)), ((4,7),(168,764)), ((6,9),(554,1007)), ((2,6),(210,766)), ((3,7),(204,764)), ((4,8),(300,1022)), ((1,6),(337,1023)), ((2,7),(138,766)), ((3,8),(324,1022)), ((4,9),(554,1023)), ((1,7),(393,1023)), ((3,9),(582,1023)), ((2,8),(390,1022)), ((2,9),(642,1023)), ((1,8),(261,1023)), ((1,9),(771,1023))
]
theorem incoming_correct : (incomingMasks.all fun q => describes (previous q.1).output (initial (previous q.1)) q.2)=true := by decide +kernel
end FiveCert.Gap35

namespace FiveCert.Gap57
open KaprekarColumns OMA.S_oeis_a164736
open Gap35 (Cell DigitMasks previous matched fits describes)

theorem previous_listed {p : Layout} (listed : p∈catalogue) : gapID p∈gapOrder := by
  have b := layoutBounds listed
  have upper := b.maximum
  have ord := b.order
  exact ordered_gaps ⟨p.innerWidth,by omega⟩ ⟨p.outerWidth,by omega⟩ b.positive ord
theorem fits_of_match {l : Layout} {g : GapID} {u v : Counts} (h : matched (l,g) u v) :
    fits (l,g)=true :=
  Bool.and_eq_true_iff.mpr ⟨preserve_base (congrFun h.2.2) h.2.1, preserve_base (congrFun h.2.2.symm) h.1⟩
def incomingMasks : List (GapID × DigitMasks) := [((4,5),(40,568)), ((5,6),(80,632))] ++ Gap35.incomingMasks

theorem incoming_all : incomingMasks.map Prod.fst=gapOrder := by decide +kernel

theorem incoming_correct : (incomingMasks.all fun q =>
    describes (previous q.1).output (initial (previous q.1)) q.2)=true := by
  change (_ && (_ && (Gap35.incomingMasks.all _) ))=true
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, Bool.and_eq_true_iff.mpr
    ⟨by decide +kernel, Gap35.incoming_correct⟩⟩
def before (g : GapID) : Layout := ⟨0,g.2,g.1,List.replicate (g.2-g.1) false,0⟩
def occursInFive (cell : Cell) : Prop :=
  ∃ (n z : ℕ) (p : Layout) (v u : Counts), z∈pts n ∧ p∈catalogue ∧ gapID p=cell.2 ∧
    p.models z (K z) v ∧ cell.1∈catalogue ∧ cell.1.models (K z) (K (K z)) u
end FiveCert.Gap57

namespace FiveCert.Chamber
structure F where
  c : ℤ
  a : ℤ
  b : ℤ
  s : ℤ
  d : ℤ
  k : ℤ
  deriving DecidableEq, Inhabited
structure W where
  a : ℕ
  b : ℕ
  s : ℕ
  d : ℕ
  k : ℕ

def lit (n : ℤ) : F := ⟨n,0,0,0,0,0⟩
def add (f h : F) : F := ⟨f.c+h.c,f.a+h.a,f.b+h.b,f.s+h.s,f.d+h.d,f.k+h.k⟩
def sub (f h : F) : F := ⟨f.c-h.c,f.a-h.a,f.b-h.b,f.s-h.s,f.d-h.d,f.k-h.k⟩
def mul (n : ℕ) (f : F) : F := ⟨n*f.c,n*f.a,n*f.b,n*f.s,n*f.d,n*f.k⟩
def ev (w : W) (f : F) : ℤ := f.c + f.a*w.a + f.b*w.b + f.s*w.s + f.d*w.d + f.k*w.k
@[simp] theorem ev_lit (w : W) (n : ℤ) : ev w (lit n)=n := by simp [ev,lit]
@[simp] theorem ev_add (w : W) (f g : F) : ev w (add f g)=ev w f+ev w g := by simp [add,ev];ring
@[simp] theorem ev_sub (w : W) (f g : F) : ev w (sub f g)=ev w f-ev w g := by simp [sub,ev];ring
@[simp] theorem ev_mul (w : W) (k : ℕ) (f : F) : ev w (mul k f)=k*ev w f := by simp [mul,ev];ring

def basic (f : F) : Bool := decide (0≤f.c ∧ 0≤f.a ∧ 0≤f.b ∧ 0≤f.s ∧ 0≤f.d ∧ 0≤f.k)
theorem basic_sound {f : F} (h : basic f=true) (w : W) : 0≤ev w f := by
  obtain ⟨hc,ha,hb,hs,hd,hk⟩ := of_decide_eq_true h
  unfold ev
  positivity

abbrev Context := List F
def bounds (w : W) (cs : Context) := ∀ f∈cs, 0≤ev w f
def atF (cs : List F) (i : ℕ) : F := cs[i]?.getD (lit 0)
theorem bound_at {w : W} {cs : Context} (h : bounds w cs) (i : ℕ) : 0≤ev w (atF cs i) := by
  unfold atF
  cases eq : cs[i]? with
  | none => simp
  | some f => exact h f (List.mem_of_getElem? eq)

abbrev Dual := ℕ × List (ℕ × ℕ)
def combo (cs : Context) : List (ℕ × ℕ) → F
  | [] => lit 0
  | (i,k)::ts => add (mul k (atF cs i)) (combo cs ts)

theorem combo_sound {w : W} {cs : Context} (h : bounds w cs) (ts : List (ℕ × ℕ)) : 0≤ev w (combo cs ts) := by
  induction ts with
  | nil => simp [combo]
  | cons t ts ih =>
    obtain ⟨i,k⟩ := t
    simp only [combo,ev_add,ev_mul]
    exact add_nonneg (mul_nonneg (by positivity) (bound_at h i)) ih

def validDual (cs : Context) (f : F) (p : Dual) : Bool :=
  decide (0<p.1) && basic (sub (mul p.1 f) (combo cs p.2))
theorem dual_sound {w : W} {cs : Context} (h : bounds w cs) {f : F} {p : Dual} (ok : validDual cs f p=true) : 0≤ev w f := by
  obtain ⟨pos,ok⟩ := Bool.and_eq_true_iff.mp ok
  have he := basic_sound ok w
  simp only [ev_sub,ev_mul] at he
  have hc := combo_sound h p.2
  have hp : (0:ℤ)<p.1 := by exact_mod_cast (of_decide_eq_true pos : 0<p.1)
  exact nonneg_of_mul_nonneg_right (by omega) hp

def guards (cs : Context) : List F → List Dual → Bool
  | [],ps => ps.isEmpty
  | f::fs,ps =>
    if basic f then guards cs fs ps else
      match ps with
      | [] => false
      | p::rest => validDual cs f p && guards cs fs rest

theorem guards_sound {w : W} {cs : Context} (h : bounds w cs) (fs : List F) (ps : List Dual)
    (ok : guards cs fs ps=true) : bounds w fs := by
  induction fs generalizing ps with
  | nil => intro f mem; simp at mem
  | cons f fs ih =>
    by_cases easy : basic f=true
    · simp only [guards,easy,if_true] at ok
      exact fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ basic_sound easy w) (ih ps ok x)
    · cases ps with
      | nil => simp [guards,easy] at ok
      | cons p ps =>
        simp [guards,easy] at ok
        exact fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ dual_sound h ok.1) (ih ps ok.2 x)

end FiveCert.Chamber

namespace FiveCert.Chamber
open KaprekarColumns OMA.S_oeis_a164734

abbrev Group := Pair × F
abbrev Row := List F
def represents (w : W) (x : ℕ) (r : Row) := ∀ d : Fin 10, (observed x d : ℤ)=ev w (atF r d.val)

def amount (bs : List Group) (f : Pair → ℕ) (d : ℕ) : F :=
  bs.foldr (fun b rest => if f b.1=d then add b.2 rest else rest) (lit 0)
def material (w : W) (bs : List Group) : List Block := bs.map fun b => (b.1,(ev w b.2).toNat)
theorem ev_amount (w : W) (bs : List Group) (f : Pair → ℕ) (d : ℕ)
    (pos : ∀ b∈bs,0≤ev w b.2) :
    ev w (amount bs f d)=(total (material w bs) f d : ℤ) := by
  induction bs with
  | nil => simp [amount,material,total]
  | cons b bs ih =>
    have head := pos b List.mem_cons_self
    have tail := ih (fun t ht => pos t (List.mem_cons_of_mem _ ht))
    by_cases eq : f b.1=d <;>
      simpa [amount,material,total,eq,Int.toNat_of_nonneg head] using tail

def center (i d : ℕ) (v : F) : F := if i=d then v else lit 0
@[simp] theorem ev_center (w : W) (i d : ℕ) (v : F) : ev w (center i d v) = if i=d then ev w v else 0 := by
  by_cases h : i=d <;> simp [center,h]
structure Plan where
  bs : List Group
  mid : ℕ
  extra : F
  deriving Inhabited
def front (bs : List Group) : Group := bs.headD ((0,0),lit 0)
def input (p : Plan) (d : ℕ) := add (add (amount p.bs Prod.fst d) (amount p.bs Prod.snd d)) (center p.mid d p.extra)
def output (p : Plan) (d : ℕ) : F :=
  let a := (front p.bs).1
  let b := (front p.bs.reverse).1
  let base := add (add (amount p.bs gap d) (amount p.bs comp d)) (center 9 d p.extra)
  add base (lit ((hit (10-gap a) d : ℤ) + hit (gap b-1) d - hit (comp a) d - hit (gap b) d))
def outRow (p : Plan) := (List.finRange 10).map fun d => output p d.val
def diffs (r : Row) (f : ℕ → F) := (List.finRange 10).flatMap fun d =>
  let a := sub (atF r d.val) (f d.val)
  [a,sub (lit 0) a]

theorem diffs_sound {w : W} {r : Row} {f : ℕ → F} (b : bounds w (diffs r f)) (d : Fin 10) :
    ev w (atF r d.val)=ev w (f d.val) := by
  have hi := b _ (List.mem_flatMap.mpr ⟨d,List.mem_finRange d,List.mem_cons_self⟩)
  have lo := b _ (List.mem_flatMap.mpr ⟨d,List.mem_finRange d,List.mem_cons_of_mem _ List.mem_cons_self⟩)
  simp only [ev_sub,ev_lit] at hi lo
  omega

def needs (r : Row) (p : Plan) :=
  (p.bs.map (fun b => sub b.2 (lit 1))) ++ [p.extra] ++ diffs r (input p)
def labelsInOrder (p : Plan) := p.bs.map (fun b => b.1.1) ++ [p.mid] ++ p.bs.reverse.map (fun b => b.1.2)
def checkMove (cs : Context) (r : Row) (p : Plan) (ps : List Dual) : Bool :=
  decide (p.bs≠[] ∧ p.mid<10) && (p.bs.all fun b => decide (b.1.1<b.1.2 ∧ b.1.2<10)) &&
    decide ((labelsInOrder p).Pairwise (·≤·)) && guards cs (needs r p) ps

theorem verified_move {w : W} {x : ℕ} {cs r} {p : Plan} {ps}
    (checked : checkMove cs r p ps=true) (b : bounds w cs) (rep : represents w x r)
    (width : (Nat.digits 10 (kap x)).length=(Nat.digits 10 x).length) : represents w (kap x) (outRow p) := by
  simp only [checkMove,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨nonempty,hm⟩,hg⟩,hs⟩,guarded⟩ := checked
  have all := guards_sound b _ _ guarded
  have pos (z : Group) (hz : z∈p.bs) : 0<ev w z.2 := by
    have := all _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨z,hz,rfl⟩)))))
    simp only [ev_sub,ev_lit] at this
    omega
  have middle : 0≤ev w p.extra := all _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr List.mem_cons_self))))
  have eqs := diffs_sound (w:=w) (r:=r) (f:=input p) (fun t ht => all t (List.mem_append.mpr (Or.inr ht)))
  let bs := material w p.bs
  let a := front p.bs
  let z := front p.bs.reverse
  have first {t : List Group} (ne : t≠[]) : t.head?=some (front t) := by cases t <;> simp_all [front]
  have ha := first nonempty
  have hb := first (show p.bs.reverse≠[] by simpa using nonempty)
  have hf : bs.head?=some (a.1,(ev w a.2).toNat) := by simp [bs,material,List.head?_map,ha,a]
  have hl : bs.reverse.head?=some (z.1,(ev w z.2).toNat) := by
    simp [bs,material,←List.map_reverse,List.head?_map,hb,z]
  have hfa := pos a (List.mem_of_mem_head? (by simp [ha,a]))
  have hlb := pos z (List.mem_reverse.mp (List.mem_of_mem_head? (by simp [hb,z])))
  have goodBlocks : ∀ t∈bs, good t.1 := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact hg v hv
  have sorted : (src bs p.mid (ev w p.extra).toNat).Pairwise (fun a b => a.1≤b.1) := by
    apply (List.pairwise_map (R:=((· ≤ ·) : ℕ → ℕ → Prop)) (f:=Prod.fst)).mp
    simpa [src,bs,material,labels,labelsInOrder,List.map_append,List.map_map,←List.map_reverse,Function.comp_def] using hs
  have amt := fun f d => ev_amount w p.bs f d (fun t ht => (pos t ht).le)
  have castIf (i d : ℕ) : ((if i=d then (ev w p.extra).toNat else 0 : ℕ) : ℤ) =
      if i=d then ev w p.extra else 0 := by split <;> simp [Int.toNat_of_nonneg middle]
  have step := scalar_step hf hl (by omega) (by omega) hm goodBlocks sorted width (fun d => by
    have e := (rep d).trans (eqs d)
    simp only [input,ev_add,ev_center,amt] at e
    exact_mod_cast (show (observed x d : ℤ) = ((total bs Prod.fst d + total bs Prod.snd d +
          (if p.mid=d.val then (ev w p.extra).toNat else 0) : ℕ) : ℤ) by
      simpa only [Nat.cast_add,castIf,bs] using e))
  intro d
  have out := congrArg (fun n : ℕ => (n : ℤ)) (step d)
  simp only [Nat.cast_add,castIf] at out
  change (observed (kap x) d : ℤ)=ev w (atF (outRow p) d.val)
  have atD : atF (outRow p) d.val=output p d.val := by simp [atF,outRow,d.isLt]
  rw [atD]
  simp only [output,ev_add,ev_lit,ev_center,amt]
  dsimp only [bs,a,z] at out
  omega

end FiveCert.Chamber

namespace FiveCert.Chamber
open KaprekarColumns OMA.S_oeis_a164734

def opposite (f : F) : F := sub (lit (-1)) f
def finalContext (cs : Context) (r goal : Row) : Context := (diffs r (atF goal)).reverse ++ cs

def Safe (cs : Context) (r goal : Row) (n : ℕ) := ∀ w x,
  bounds w cs → represents w x r → (∀ i : ℕ, i<n → Width ((kap^[i]) x)) →
  represents w ((kap^[n]) x) goal → False

theorem safeCut {cs r goal n} (f : F) (l : Safe (f::cs) r goal n)
    (q : Safe (opposite f::cs) r goal n) : Safe cs r goal n := by
  intro w x hb hr hw he
  by_cases sign : 0≤ev w f
  · exact l w x (fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ sign) (hb t)) hr hw he
  · have neg : 0≤ev w (opposite f) := by simp [opposite];omega
    exact q w x (fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ neg) (hb t)) hr hw he

theorem safeMove {cs r goal n} (p : Plan) (ps : List Dual)
    (pass : checkMove cs r p ps=true) (tail : Safe cs (outRow p) goal n) : Safe cs r goal (n+1) := by
  intro w x hb hr hw he
  apply tail w (kap x) hb (verified_move pass hb hr (hw 0 (by omega)))
  · intro i hi
    simpa only [Function.iterate_succ_apply] using hw (i+1) (by omega)
  · simpa only [Function.iterate_succ_apply] using he

theorem safeBad {cs r goal n} (p : Dual) (pass : validDual cs (lit (-1)) p=true) : Safe cs r goal n := by
  intro w x hb _ _ _
  simpa using dual_sound hb pass

theorem safeEnd {cs r goal} (p : Dual) (pass : validDual (finalContext cs r goal) (lit (-1)) p=true) :
    Safe cs r goal 0 := by
  intro w x hb hr hw he
  have g : represents w x goal := he
  have b : bounds w (finalContext cs r goal) := by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · obtain ⟨d,_,mem⟩ := List.mem_flatMap.mp (List.mem_reverse.mp h)
      have eq := (hr d).symm.trans (g d)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> simp [eq]
    · exact hb f h
  simpa using dual_sound b pass

inductive Tree where
  | bad (p : Dual)
  | endAt (p : Dual)
  | cut (f : F) (yes no : Tree)
  | step (plan : Plan) (ps : List Dual) (next : Tree)

def checks (t : Tree) (cs : Context) (h goal : Row) (n : ℕ) : Bool :=
  match t with
  | .bad p => validDual cs (lit (-1)) p
  | .endAt p => decide (n=0) && validDual (finalContext cs h goal) (lit (-1)) p
  | .cut f l r => checks l (f::cs) h goal n && checks r (opposite f::cs) h goal n
  | .step p ps child => match n with
    | 0 => false
    | k+1 => checkMove cs h p ps && checks child cs (outRow p) goal k

theorem checks_sound (t : Tree) {cs h goal n} (pass : checks t cs h goal n=true) : Safe cs h goal n := by
  induction t generalizing cs h n with
  | bad p => exact safeBad p pass
  | endAt p =>
    obtain ⟨z,ok⟩ := Bool.and_eq_true_iff.mp pass
    have e : n=0 := of_decide_eq_true z
    subst n
    exact safeEnd p ok
  | cut f l r il ir =>
    obtain ⟨ll,rr⟩ := Bool.and_eq_true_iff.mp pass
    exact safeCut f (il ll) (ir rr)
  | step p ps child ih =>
    cases n with
    | zero => contradiction
    | succ k =>
      obtain ⟨here,below⟩ := Bool.and_eq_true_iff.mp pass
      exact safeMove p ps here (ih below)

end FiveCert.Chamber
namespace FiveCert.Chamber
open KaprekarColumns OMA.S_oeis_a164736
open Gap35 (Cell matched)

def times (i : ℤ) (f : F) : F := ⟨i*f.c,i*f.a,i*f.b,i*f.s,i*f.d,i*f.k⟩
@[simp] theorem ev_times (w : W) (i : ℤ) (f : F) : ev w (times i f)=i*ev w f := by simp [ev,times];ring
def CaseClosed (c : Cell) := ∀ {n x : ℕ} {u v : Counts}, x∈pts n → matched c u v → c.1.models x (K x) u → False
end FiveCert.Chamber

namespace FiveCert.Gap15
open KaprekarColumns OMA.S_oeis_a164736 Chamber
open Gap35 (Cell matched masked masked_eq)

/-- Six multiplicities: one for each positive gap 1 through 5, then the central digit. -/
structure Six where
  one : Chamber.F
  two : Chamber.F
  three : Chamber.F
  four : Chamber.F
  five : Chamber.F
  center : Chamber.F

def agrees15 (u : Counts) (w : Chamber.W) (s : Six) : Prop :=
  Chamber.ev w s.one=u 1 ∧ Chamber.ev w s.two=u 2 ∧ Chamber.ev w s.three=u 3 ∧ Chamber.ev w s.four=u 4 ∧
  Chamber.ev w s.five=u 5 ∧ Chamber.ev w s.center=u 0

def digitForm (s : Six) (v : LinearHist) (d : Fin 10) : Chamber.F :=
  Chamber.add (Chamber.add (Chamber.add (Chamber.add (Chamber.add (Chamber.add (Chamber.lit (v.base d)) (Chamber.times (v.col 1 d) s.one))
    (Chamber.times (v.col 2 d) s.two)) (Chamber.times (v.col 3 d) s.three)) (Chamber.times (v.col 4 d) s.four))
    (Chamber.times (v.col 5 d) s.five)) (Chamber.times (v.col 0 d) s.center)
def row15 (s : Six) (v : LinearHist) : Chamber.Row := (List.finRange 10).map (digitForm s v)

theorem row_rep {l : Layout} {u : Counts} {x : ℕ} {v : LinearHist} {w : Chamber.W} {s : Six}
    (lo : l.innerWidth=1) (hi : l.outerWidth=5) (en : allowedBy u (initial l))
    (observedRow : observed x=v.value u) (ag : agrees15 u w s) : Chamber.represents w x (row15 s v) := by
  intro d
  have pos : Chamber.atF (row15 s v) d.val=digitForm s v d := by simp [Chamber.atF,row15,d.isLt]
  obtain ⟨a,b,c,e,f,g⟩ := ag
  rw [pos,observedRow,←masked_eq en]
  simp only [digitForm,Chamber.ev_add,Chamber.ev_lit,Chamber.ev_times,a,b,c,e,f,g]
  simp [masked,Fin.sum_univ_succ,initial,lo,hi] <;> ring

theorem use15 {c : Cell} (lo : c.1.innerWidth=1) (hi : c.1.outerWidth=5)
    (w : Counts → Chamber.W) (s : Six) (cs : Chamber.Context)
    (fit : ∀ {u v}, matched c u v → agrees15 u (w u) s ∧ Chamber.bounds (w u) cs)
    (close : Chamber.Safe cs (row15 s c.1.output) (row15 s c.1.input) 4) : Chamber.CaseClosed c := by
  intro n x u v hx join model
  obtain ⟨ag,hb⟩ := fit join
  have ho := row_rep lo hi join.1 (funext model.2.2) ag
  have pre := row_rep lo hi join.1 (funext model.2.1) ag
  obtain ⟨_,ws⟩ := periodic_widths_of_points (orbit_mem hx 1)
  have per := (periodic_widths_of_points hx).1
  have endAt : (OMA.S_oeis_a164734.kap^[4]) (K x)=x := by rw [five_map_eq];exact per.eq
  apply close (w u) (K x) hb ho (fun i hi => ws i (by omega))
  rwa [endAt]

end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns OMA.S_oeis_a164734

/-- Sort the ordinary decimal digits, pair them from opposite ends, and keep
the positive larger-minus-smaller differences. Each unequal pair contributes once. -/
def positiveMirrorGaps (x : ℕ) : List ℕ :=
  let ds := (Nat.digits 10 x).insertionSort (· ≤ ·)
  (List.zipWith (fun a b : ℕ => b-a) ds ds.reverse).filter (fun d => decide (0<d))

private theorem mirror_input (ps : List Pair) (m k : ℕ) (hg : ∀ q∈ps,good q) :
    (List.zipWith (fun a b : ℕ => b-a) (input ps m k) (input ps m k).reverse).filter
      (fun d => decide (0<d))=ps.map gap := by
  induction ps with
  | nil => simp [input]
  | cons q rest ih =>
    have hq := (hg q List.mem_cons_self).1
    have inner := ih (fun a ha => hg a (List.mem_cons_of_mem _ ha))
    have outer : input (q::rest) m k=q.1::(input rest m k++[q.2]) := by
      simp [input,List.reverse_cons,List.append_assoc]
    rw [outer]
    simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,
      List.cons_append,List.zipWith_cons_cons]
    rw [List.zipWith_append (show (input rest m k).length=(input rest m k).reverse.length by simp)]
    simp [inner,gap,Nat.sub_eq_zero_of_le hq.le,Nat.sub_pos_of_lt hq]

private theorem weights_of_mirrors {x : ℕ} (hw : (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length) (hn : kap x ≠ 0)
    (hmin : (positiveMirrorGaps x).min?=some 1) (hmax : (positiveMirrorGaps x).max?=some 5) :
    ∃ (L : ℕ → ℕ) (w : Fin 10 → ℕ) (i M : Fin 10) (m k : ℕ),
      i.val=1 ∧ M.val=5 ∧ 1 ≤ i.val ∧ i.val ≤ M.val ∧ 0 < w i ∧ 0 < w M ∧ L M + M.val < 10 ∧
      (∀ d, L (d+1) = L d ∨ L (d+1)+1 = L d) ∧
      (∀ d, 0 < w d → i.val ≤ d.val ∧ d.val ≤ M.val) ∧
      (0 < k → L i ≤ m ∧ m ≤ L i+i.val) ∧
      (∀ d, (Nat.digits 10 x).count d =
        (∑ j : Fin 10, w j * hit (L j) d) + (∑ j : Fin 10, w j * hit (L j+j.val) d) +
         (if m=d then k else 0)) ∧
      (∀ d, (Nat.digits 10 (kap x)).count d + hit (9-M.val) d + hit i.val d =
        (∑ j : Fin 10, w j * hit j.val d) + (∑ j : Fin 10, w j * hit (9-j.val) d) +
         (if 9=d then k else 0) + hit (10-M.val) d + hit (i.val-1) d) := by
  obtain ⟨p,ps,m,k,inner,sortEq,goodPairs,ord,hm,extremes,hx,hy⟩ := balance_step hw hn
  let P := p::ps
  let L := lowerAt P
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have hgap : ∀ q∈P, gap q < 10 := by
    intro q h
    have hq := (goodPairs q h).2
    unfold gap; omega
  let i : Fin 10 := ⟨gap r,hgap r hr⟩
  let M : Fin 10 := ⟨gap p,hgap p (.head _)⟩
  have pc {q : Pair} (hq : q∈P) : L (gap q) = q.1 := lowerAt_exact ord goodPairs hq
  have ph {q : Pair} (hq : q∈P) : L (gap q)+gap q = q.2 := by
    rw [pc hq]
    have g := (goodPairs q hq).1
    unfold gap; omega
  have pos {q : Pair} (hq : q∈P) : 0 < frequency P ⟨gap q,hgap q hq⟩ :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have gr := (goodPairs r hr).1
  have actual : positiveMirrorGaps x=P.map gap := by
    unfold positiveMirrorGaps
    rw [sortEq]
    exact mirror_input (p::ps) m k goodPairs
  rw [actual] at hmin hmax
  obtain ⟨one,lower⟩ := List.min?_eq_some_iff.mp hmin
  obtain ⟨five,upper⟩ := List.max?_eq_some_iff.mp hmax
  obtain ⟨s,hs,se⟩ := List.mem_map.mp one
  obtain ⟨t,ht,te⟩ := List.mem_map.mp five
  have low : gap r=1 := le_antisymm ((extremes s hs).1.trans se.le) (lower _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  have high : gap p=5 := le_antisymm (upper _ (List.mem_map.mpr ⟨p,List.mem_cons_self,rfl⟩))
    (te ▸ (extremes t ht).2)
  refine ⟨L, frequency P,i,M,m,k,low,high,by change 1 ≤ gap r;unfold gap;omega,(extremes r hr).2,
    pos hr,pos (.head _),?_,lowerAt_step_choice P,?_,?_,?_,?_⟩
  · change L (gap p)+gap p < 10
    rw [ph (.head _)]
    exact (goodPairs p (.head _)).2
  · intro d hd
    obtain ⟨q,hq,he⟩ := List.mem_map.mp (List.count_pos_iff.mp hd)
    change gap r ≤ d.val ∧ d.val ≤ gap p
    rw [← he]
    exact extremes q hq
  · intro hk
    change L (gap r) ≤ m ∧ m ≤ L (gap r)+gap r
    rw [ph hr,pc hr]
    have sorted := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
    rw [sortEq] at sorted
    have hmem : m ∈ List.replicate k m := List.mem_replicate.mpr ⟨by omega,rfl⟩
    have lo : r.1 ∈ P.map Prod.fst := List.mem_map.mpr ⟨r,hr,rfl⟩
    have hi : r.2 ∈ P.reverse.map Prod.snd := List.mem_map.mpr ⟨r,List.mem_reverse.mpr hr,rfl⟩
    exact ⟨(List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2 _ lo _ hmem,
      (List.pairwise_append.mp sorted).2.2 _ (List.mem_append_right _ hmem) _ hi⟩
  · intro d
    rw [hx]
    change (P.map Prod.fst).count d + (P.map Prod.snd).count d + _ = _
    rw [count_weights hgap Prod.fst L (fun q h => (pc h).symm),
      count_weights hgap Prod.snd (fun n => L n+n) (fun q h => (ph h).symm)]
  · intro d
    change (Nat.digits 10 (kap x)).count d + hit (comp p) d + hit (gap r) d = _
    rw [hy]
    rw [count_weights hgap gap id (fun _ _ => rfl),
      count_weights hgap comp (fun n => 9-n) (fun _ _ => rfl)]
    rfl

theorem model_of_mirror_gaps {x : ℕ} (hw : (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length) (hn : kap x ≠ 0)
    (hmin : (positiveMirrorGaps x).min?=some 1) (hmax : (positiveMirrorGaps x).max?=some 5) :
    ∃ l ∈ catalogue, ∃ u, l.innerWidth=1 ∧ l.outerWidth=5 ∧ l.models x (kap x) u := by
  obtain ⟨L,w,i,M,m,k,low,high,hi,hiM,wi,wM,dec,step,occ,ctr,hx,hy⟩ := weights_of_mirrors hw hn hmin hmax
  let c := if k=0 then L i else m
  let l : Layout := ⟨L M,M.val,i.val,path L i (M.val-i.val),c⟩
  have center : L i ≤ c ∧ c ≤ L i+i.val := by
    by_cases h : k=0
    · simp [c,h]
    · simpa [c,h] using ctr (by omega)
  have lef {j : Fin 10} (hj : i.val ≤ j.val ∧ j.val ≤ M.val) : l.leftAt j = L j :=
    leftAt_exact L step hj.1 hj.2 c
  let rem : Counts := fun j => w j - if j=M ∨ j=i then 1 else 0
  let u : Counts := fun j => if j=0 then k else rem j
  have z : w 0=0 := by by_contra h; have hh := (occ 0 (by omega)).1; change i.val ≤ 0 at hh; omega
  have rz : rem 0=0 := by simp [rem,z]
  refine ⟨l,in_catalogue L step _ _ _ hi hiM dec center.1 center.2,u,low,high,?_,?_,?_⟩
  · intro j h
    by_cases hj : j=0
    · exact Or.inl hj
    · have pos : 0 < w j := by simp [u,rem,hj] at h; omega
      exact Or.inr (occ j pos)
  · intro d
    let f (j : Fin 10) := hit (l.leftAt j) d + hit (l.leftAt j+j.val) d
    have same (j : Fin 10) : w j*(hit (L j) d + hit (L j+j.val) d) = w j*f j := by
      by_cases h : 0<w j
      · simp [f,lef (occ j h)]
      · simp [show w j=0 by omega]
    have sumEq := split_widths w i M wi wM f
    have cc : (if m=d.val then k else 0) = k*hit c d := by
      rw [mul_hit]; by_cases h : k=0 <;> simp [c,h]
    change (Nat.digits 10 x).count d.val = l.input.base d + _
    rw [hx,← Finset.sum_add_distrib]
    simp_rw [← Nat.mul_add,same]
    rw [sumEq,cc]
    change _ = l.input.base d + ∑ j : Fin 10, (if j=0 then k else rem j)*(if j=0 then hit c d else f j)
    rw [center_sum rem rz]
    have fi : (i=M) ↔ i.val=M.val := Fin.ext_iff
    simp only [Layout.input,l,← fi]
    dsimp [f,l,rem]
    split <;> omega
  · intro d
    let f (j : Fin 10) := hit j.val d + hit (9-j.val) d
    have sumEq := split_widths w i M wi wM f
    have eq := hy d.val
    rw [← Finset.sum_add_distrib] at eq
    simp_rw [← Nat.mul_add] at eq
    change _ = (∑ j, w j*f j) + _ + _ + _ at eq
    rw [sumEq,← mul_hit] at eq
    change _ = l.output.base d + ∑ j : Fin 10, (if j=0 then k else rem j)*(if j=0 then hit 9 d else f j)
    rw [center_sum rem rz]
    change (Nat.digits 10 (kap x)).count d.val = _
    have fi : (i=M) ↔ i.val=M.val := Fin.ext_iff
    simp only [Layout.output,l,← fi]
    by_cases he : i=M
    · subst M; simp only [if_true,add_zero] at *
      dsimp [f,rem] at *; omega
    · simp only [he,if_false] at *
      dsimp [f,rem] at *; omega

end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell DigitMasks)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def layoutsFor (a : ℕ) : List Layout := (allPaths 4).flatMap fun path =>
  (List.range 2).map fun k => ⟨a,5,1,path,a+path.count true+k⟩

theorem in_layouts {l : Layout} (hl : l∈catalogue) (lo : l.innerWidth=1) (hi : l.outerWidth=5) :
    l.lower<5 ∧ l∈layoutsFor l.lower := by
  simp only [catalogue,List.mem_flatMap,List.mem_range,List.mem_map] at hl
  obtain ⟨a,ha,b,hb,c,hc,path,hp,off,hd,rfl⟩ := hl
  change c+1=1 at lo
  change b+1=5 at hi
  have hb' : b=4 := by omega
  have hc' : c=0 := by omega
  subst b
  subst c
  exact ⟨by dsimp;omega,List.mem_flatMap.mpr ⟨path,hp,List.mem_map.mpr ⟨off,List.mem_range.mpr hd,rfl⟩⟩⟩


def maskTable : ℕ → List DigitMasks
  | 0 => [(35,63),(35,63),(39,63),(39,63),(39,63),(39,63),(45,63),(45,63),(39,63),(39,63),(45,63),(45,63),(45,63),(45,63),(57,63),(57,63),(39,63),(39,63),(45,63),(45,63),(45,63),(45,63),(57,63),(57,63),(45,63),(45,63),(57,63),(57,63),(57,63),(57,63),(49,63),(49,63)]
  | 1 => [(70,126),(70,126),(78,126),(78,126),(78,126),(78,126),(90,126),(90,126),(78,126),(78,126),(90,126),(90,126),(90,126),(90,126),(114,126),(114,126),(78,126),(78,126),(90,126),(90,126),(90,126),(90,126),(114,126),(114,126),(90,126),(90,126),(114,126),(114,126),(114,126),(114,126),(98,126),(98,126)]
  | 2 => [(140,252),(140,252),(156,252),(156,252),(156,252),(156,252),(180,252),(180,252),(156,252),(156,252),(180,252),(180,252),(180,252),(180,252),(228,252),(228,252),(156,252),(156,252),(180,252),(180,252),(180,252),(180,252),(228,252),(228,252),(180,252),(180,252),(228,252),(228,252),(228,252),(228,252),(196,252),(196,252)]
  | 3 => [(280,504),(280,504),(312,504),(312,504),(312,504),(312,504),(360,504),(360,504),(312,504),(312,504),(360,504),(360,504),(360,504),(360,504),(456,504),(456,504),(312,504),(312,504),(360,504),(360,504),(360,504),(360,504),(456,504),(456,504),(360,504),(360,504),(456,504),(456,504),(456,504),(456,504),(392,504),(392,504)]
  | 4 => [(560,1008),(560,1008),(624,1008),(624,1008),(624,1008),(624,1008),(720,1008),(720,1008),(624,1008),(624,1008),(720,1008),(720,1008),(720,1008),(720,1008),(912,1008),(912,1008),(624,1008),(624,1008),(720,1008),(720,1008),(720,1008),(720,1008),(912,1008),(912,1008),(720,1008),(720,1008),(912,1008),(912,1008),(912,1008),(912,1008),(784,1008),(784,1008)]
  | _ => []
def group0 : List Cell := [
  (⟨2,5,1,[false,false,false,false],2⟩,(5,7)),
  (⟨2,5,1,[false,false,false,false],2⟩,(3,3)),
  (⟨2,5,1,[false,false,false,false],2⟩,(7,7)),
  (⟨2,5,1,[false,false,false,false],2⟩,(6,7)),
  (⟨2,5,1,[false,false,false,false],2⟩,(4,7)),
  (⟨2,5,1,[false,false,false,false],2⟩,(3,7)),
  (⟨2,5,1,[false,false,false,false],3⟩,(5,7)),
  (⟨2,5,1,[false,false,false,false],3⟩,(3,3)),
  (⟨2,5,1,[false,false,false,false],3⟩,(7,7)),
  (⟨2,5,1,[false,false,false,false],3⟩,(6,7)),
  (⟨2,5,1,[false,false,false,false],3⟩,(4,7)),
  (⟨2,5,1,[false,false,false,false],3⟩,(3,7)),
  (⟨2,5,1,[true,false,false,false],3⟩,(5,7)),
  (⟨2,5,1,[true,false,false,false],3⟩,(4,7)),
  (⟨2,5,1,[true,false,false,false],3⟩,(3,7)),
  (⟨2,5,1,[true,false,false,false],4⟩,(5,7)),
  (⟨2,5,1,[true,false,false,false],4⟩,(4,7)),
  (⟨2,5,1,[true,false,false,false],4⟩,(3,7))
]
def group1 : List Cell := [
  (⟨2,5,1,[false,true,false,false],3⟩,(5,7)),
  (⟨2,5,1,[false,true,false,false],3⟩,(4,7)),
  (⟨2,5,1,[false,true,false,false],3⟩,(3,7)),
  (⟨2,5,1,[false,true,false,false],4⟩,(5,7)),
  (⟨2,5,1,[false,true,false,false],4⟩,(4,7)),
  (⟨2,5,1,[false,true,false,false],4⟩,(3,7)),
  (⟨2,5,1,[true,true,false,false],4⟩,(5,7)),
  (⟨2,5,1,[true,true,false,false],4⟩,(4,7)),
  (⟨2,5,1,[true,true,false,false],4⟩,(3,7)),
  (⟨2,5,1,[true,true,false,false],5⟩,(5,7)),
  (⟨2,5,1,[true,true,false,false],5⟩,(4,7)),
  (⟨2,5,1,[true,true,false,false],5⟩,(3,7)),
  (⟨2,5,1,[false,false,true,false],3⟩,(5,7)),
  (⟨2,5,1,[false,false,true,false],3⟩,(4,7)),
  (⟨2,5,1,[false,false,true,false],3⟩,(3,7)),
  (⟨2,5,1,[false,false,true,false],4⟩,(5,7)),
  (⟨2,5,1,[false,false,true,false],4⟩,(4,7)),
  (⟨2,5,1,[false,false,true,false],4⟩,(3,7))
]
def group2 : List Cell := [
  (⟨2,5,1,[true,false,true,false],4⟩,(5,7)),
  (⟨2,5,1,[true,false,true,false],4⟩,(4,7)),
  (⟨2,5,1,[true,false,true,false],4⟩,(3,7)),
  (⟨2,5,1,[true,false,true,false],5⟩,(5,7)),
  (⟨2,5,1,[true,false,true,false],5⟩,(4,7)),
  (⟨2,5,1,[true,false,true,false],5⟩,(3,7)),
  (⟨2,5,1,[false,true,true,false],4⟩,(5,7)),
  (⟨2,5,1,[false,true,true,false],4⟩,(4,7)),
  (⟨2,5,1,[false,true,true,false],4⟩,(3,7)),
  (⟨2,5,1,[false,true,true,false],5⟩,(5,7)),
  (⟨2,5,1,[false,true,true,false],5⟩,(4,7)),
  (⟨2,5,1,[false,true,true,false],5⟩,(3,7)),
  (⟨2,5,1,[true,true,true,false],5⟩,(5,7)),
  (⟨2,5,1,[true,true,true,false],5⟩,(6,7)),
  (⟨2,5,1,[true,true,true,false],5⟩,(4,7)),
  (⟨2,5,1,[true,true,true,false],5⟩,(3,7)),
  (⟨2,5,1,[true,true,true,false],6⟩,(5,7)),
  (⟨2,5,1,[true,true,true,false],6⟩,(6,7))
]
def group3 : List Cell := [
  (⟨2,5,1,[true,true,true,false],6⟩,(4,7)),
  (⟨2,5,1,[true,true,true,false],6⟩,(3,7)),
  (⟨2,5,1,[false,false,false,true],3⟩,(5,7)),
  (⟨2,5,1,[false,false,false,true],3⟩,(4,7)),
  (⟨2,5,1,[false,false,false,true],3⟩,(3,7)),
  (⟨2,5,1,[false,false,false,true],4⟩,(5,7)),
  (⟨2,5,1,[false,false,false,true],4⟩,(4,7)),
  (⟨2,5,1,[false,false,false,true],4⟩,(3,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(5,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(4,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(3,7)),
  (⟨2,5,1,[true,false,false,true],5⟩,(5,7)),
  (⟨2,5,1,[true,false,false,true],5⟩,(4,7)),
  (⟨2,5,1,[true,false,false,true],5⟩,(3,7)),
  (⟨2,5,1,[false,true,false,true],4⟩,(5,7)),
  (⟨2,5,1,[false,true,false,true],4⟩,(4,7)),
  (⟨2,5,1,[false,true,false,true],4⟩,(3,7)),
  (⟨2,5,1,[false,true,false,true],5⟩,(5,7))
]
def group4 : List Cell := [
  (⟨2,5,1,[false,true,false,true],5⟩,(4,7)),
  (⟨2,5,1,[false,true,false,true],5⟩,(3,7)),
  (⟨2,5,1,[true,true,false,true],5⟩,(5,7)),
  (⟨2,5,1,[true,true,false,true],5⟩,(6,7)),
  (⟨2,5,1,[true,true,false,true],5⟩,(4,7)),
  (⟨2,5,1,[true,true,false,true],5⟩,(3,7)),
  (⟨2,5,1,[true,true,false,true],6⟩,(5,7)),
  (⟨2,5,1,[true,true,false,true],6⟩,(6,7)),
  (⟨2,5,1,[true,true,false,true],6⟩,(4,7)),
  (⟨2,5,1,[true,true,false,true],6⟩,(3,7)),
  (⟨2,5,1,[false,false,true,true],4⟩,(5,7)),
  (⟨2,5,1,[false,false,true,true],4⟩,(4,7)),
  (⟨2,5,1,[false,false,true,true],4⟩,(3,7)),
  (⟨2,5,1,[false,false,true,true],5⟩,(5,7)),
  (⟨2,5,1,[false,false,true,true],5⟩,(4,7)),
  (⟨2,5,1,[false,false,true,true],5⟩,(3,7)),
  (⟨2,5,1,[true,false,true,true],5⟩,(5,7)),
  (⟨2,5,1,[true,false,true,true],5⟩,(6,7))
]
def group5 : List Cell := [
  (⟨2,5,1,[true,false,true,true],5⟩,(4,7)),
  (⟨2,5,1,[true,false,true,true],5⟩,(3,7)),
  (⟨2,5,1,[true,false,true,true],6⟩,(5,7)),
  (⟨2,5,1,[true,false,true,true],6⟩,(6,7)),
  (⟨2,5,1,[true,false,true,true],6⟩,(4,7)),
  (⟨2,5,1,[true,false,true,true],6⟩,(3,7)),
  (⟨2,5,1,[false,true,true,true],5⟩,(5,7)),
  (⟨2,5,1,[false,true,true,true],5⟩,(6,7)),
  (⟨2,5,1,[false,true,true,true],5⟩,(4,7)),
  (⟨2,5,1,[false,true,true,true],5⟩,(3,7)),
  (⟨2,5,1,[false,true,true,true],6⟩,(5,7)),
  (⟨2,5,1,[false,true,true,true],6⟩,(6,7)),
  (⟨2,5,1,[false,true,true,true],6⟩,(4,7)),
  (⟨2,5,1,[false,true,true,true],6⟩,(3,7)),
  (⟨2,5,1,[true,true,true,true],6⟩,(5,7)),
  (⟨2,5,1,[true,true,true,true],6⟩,(3,3)),
  (⟨2,5,1,[true,true,true,true],6⟩,(7,7)),
  (⟨2,5,1,[true,true,true,true],6⟩,(6,7))
]
def group6 : List Cell := [
  (⟨2,5,1,[true,true,true,true],6⟩,(4,7)),
  (⟨2,5,1,[true,true,true,true],6⟩,(3,7)),
  (⟨2,5,1,[true,true,true,true],7⟩,(5,7)),
  (⟨2,5,1,[true,true,true,true],7⟩,(3,3)),
  (⟨2,5,1,[true,true,true,true],7⟩,(7,7)),
  (⟨2,5,1,[true,true,true,true],7⟩,(6,7)),
  (⟨2,5,1,[true,true,true,true],7⟩,(4,7)),
  (⟨2,5,1,[true,true,true,true],7⟩,(3,7)),
  (⟨4,5,1,[false,false,false,false],4⟩,(5,6)),
  (⟨4,5,1,[false,false,false,false],4⟩,(5,5)),
  (⟨4,5,1,[false,false,false,false],4⟩,(6,6)),
  (⟨4,5,1,[false,false,false,false],5⟩,(5,6)),
  (⟨4,5,1,[false,false,false,false],5⟩,(5,5)),
  (⟨4,5,1,[false,false,false,false],5⟩,(6,6)),
  (⟨4,5,1,[true,false,false,false],5⟩,(5,6)),
  (⟨4,5,1,[true,false,false,false],5⟩,(6,6)),
  (⟨4,5,1,[true,false,false,false],6⟩,(5,6)),
  (⟨4,5,1,[true,false,false,false],6⟩,(6,6))
]
def group7 : List Cell := [
  (⟨4,5,1,[false,true,false,false],5⟩,(5,6)),
  (⟨4,5,1,[false,true,false,false],5⟩,(6,6)),
  (⟨4,5,1,[false,true,false,false],6⟩,(5,6)),
  (⟨4,5,1,[false,true,false,false],6⟩,(6,6)),
  (⟨4,5,1,[false,false,true,false],5⟩,(5,6)),
  (⟨4,5,1,[false,false,true,false],5⟩,(6,6)),
  (⟨4,5,1,[false,false,true,false],6⟩,(5,6)),
  (⟨4,5,1,[false,false,true,false],6⟩,(6,6)),
  (⟨4,5,1,[false,false,false,true],5⟩,(5,6)),
  (⟨4,5,1,[false,false,false,true],5⟩,(6,6)),
  (⟨4,5,1,[false,false,false,true],6⟩,(5,6)),
  (⟨4,5,1,[false,false,false,true],6⟩,(6,6))
]
def support : ℕ → List Cell
  | 2 => [
  (⟨2,5,1,[false,false,false,false],2⟩,(5,7)),
  (⟨2,5,1,[false,false,false,false],2⟩,(3,3)),
  (⟨2,5,1,[false,false,false,false],2⟩,(7,7)),
  (⟨2,5,1,[false,false,false,false],2⟩,(6,7)),
  (⟨2,5,1,[false,false,false,false],2⟩,(4,7)),
  (⟨2,5,1,[false,false,false,false],2⟩,(3,7)),
  (⟨2,5,1,[false,false,false,false],3⟩,(5,7)),
  (⟨2,5,1,[false,false,false,false],3⟩,(3,3)),
  (⟨2,5,1,[false,false,false,false],3⟩,(7,7)),
  (⟨2,5,1,[false,false,false,false],3⟩,(6,7)),
  (⟨2,5,1,[false,false,false,false],3⟩,(4,7)),
  (⟨2,5,1,[false,false,false,false],3⟩,(3,7)),
  (⟨2,5,1,[true,false,false,false],3⟩,(5,7)),
  (⟨2,5,1,[true,false,false,false],3⟩,(4,7)),
  (⟨2,5,1,[true,false,false,false],3⟩,(3,7)),
  (⟨2,5,1,[true,false,false,false],4⟩,(5,7)),
  (⟨2,5,1,[true,false,false,false],4⟩,(4,7)),
  (⟨2,5,1,[true,false,false,false],4⟩,(3,7)),
  (⟨2,5,1,[false,true,false,false],3⟩,(5,7)),
  (⟨2,5,1,[false,true,false,false],3⟩,(4,7)),
  (⟨2,5,1,[false,true,false,false],3⟩,(3,7)),
  (⟨2,5,1,[false,true,false,false],4⟩,(5,7)),
  (⟨2,5,1,[false,true,false,false],4⟩,(4,7)),
  (⟨2,5,1,[false,true,false,false],4⟩,(3,7)),
  (⟨2,5,1,[true,true,false,false],4⟩,(5,7)),
  (⟨2,5,1,[true,true,false,false],4⟩,(4,7)),
  (⟨2,5,1,[true,true,false,false],4⟩,(3,7)),
  (⟨2,5,1,[true,true,false,false],5⟩,(5,7)),
  (⟨2,5,1,[true,true,false,false],5⟩,(4,7)),
  (⟨2,5,1,[true,true,false,false],5⟩,(3,7)),
  (⟨2,5,1,[false,false,true,false],3⟩,(5,7)),
  (⟨2,5,1,[false,false,true,false],3⟩,(4,7)),
  (⟨2,5,1,[false,false,true,false],3⟩,(3,7)),
  (⟨2,5,1,[false,false,true,false],4⟩,(5,7)),
  (⟨2,5,1,[false,false,true,false],4⟩,(4,7)),
  (⟨2,5,1,[false,false,true,false],4⟩,(3,7)),
  (⟨2,5,1,[true,false,true,false],4⟩,(5,7)),
  (⟨2,5,1,[true,false,true,false],4⟩,(4,7)),
  (⟨2,5,1,[true,false,true,false],4⟩,(3,7)),
  (⟨2,5,1,[true,false,true,false],5⟩,(5,7)),
  (⟨2,5,1,[true,false,true,false],5⟩,(4,7)),
  (⟨2,5,1,[true,false,true,false],5⟩,(3,7)),
  (⟨2,5,1,[false,true,true,false],4⟩,(5,7)),
  (⟨2,5,1,[false,true,true,false],4⟩,(4,7)),
  (⟨2,5,1,[false,true,true,false],4⟩,(3,7)),
  (⟨2,5,1,[false,true,true,false],5⟩,(5,7)),
  (⟨2,5,1,[false,true,true,false],5⟩,(4,7)),
  (⟨2,5,1,[false,true,true,false],5⟩,(3,7)),
  (⟨2,5,1,[true,true,true,false],5⟩,(5,7)),
  (⟨2,5,1,[true,true,true,false],5⟩,(6,7)),
  (⟨2,5,1,[true,true,true,false],5⟩,(4,7)),
  (⟨2,5,1,[true,true,true,false],5⟩,(3,7)),
  (⟨2,5,1,[true,true,true,false],6⟩,(5,7)),
  (⟨2,5,1,[true,true,true,false],6⟩,(6,7)),
  (⟨2,5,1,[true,true,true,false],6⟩,(4,7)),
  (⟨2,5,1,[true,true,true,false],6⟩,(3,7)),
  (⟨2,5,1,[false,false,false,true],3⟩,(5,7)),
  (⟨2,5,1,[false,false,false,true],3⟩,(4,7)),
  (⟨2,5,1,[false,false,false,true],3⟩,(3,7)),
  (⟨2,5,1,[false,false,false,true],4⟩,(5,7)),
  (⟨2,5,1,[false,false,false,true],4⟩,(4,7)),
  (⟨2,5,1,[false,false,false,true],4⟩,(3,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(5,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(4,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(3,7)),
  (⟨2,5,1,[true,false,false,true],5⟩,(5,7)),
  (⟨2,5,1,[true,false,false,true],5⟩,(4,7)),
  (⟨2,5,1,[true,false,false,true],5⟩,(3,7)),
  (⟨2,5,1,[false,true,false,true],4⟩,(5,7)),
  (⟨2,5,1,[false,true,false,true],4⟩,(4,7)),
  (⟨2,5,1,[false,true,false,true],4⟩,(3,7)),
  (⟨2,5,1,[false,true,false,true],5⟩,(5,7)),
  (⟨2,5,1,[false,true,false,true],5⟩,(4,7)),
  (⟨2,5,1,[false,true,false,true],5⟩,(3,7)),
  (⟨2,5,1,[true,true,false,true],5⟩,(5,7)),
  (⟨2,5,1,[true,true,false,true],5⟩,(6,7)),
  (⟨2,5,1,[true,true,false,true],5⟩,(4,7)),
  (⟨2,5,1,[true,true,false,true],5⟩,(3,7)),
  (⟨2,5,1,[true,true,false,true],6⟩,(5,7)),
  (⟨2,5,1,[true,true,false,true],6⟩,(6,7)),
  (⟨2,5,1,[true,true,false,true],6⟩,(4,7)),
  (⟨2,5,1,[true,true,false,true],6⟩,(3,7)),
  (⟨2,5,1,[false,false,true,true],4⟩,(5,7)),
  (⟨2,5,1,[false,false,true,true],4⟩,(4,7)),
  (⟨2,5,1,[false,false,true,true],4⟩,(3,7)),
  (⟨2,5,1,[false,false,true,true],5⟩,(5,7)),
  (⟨2,5,1,[false,false,true,true],5⟩,(4,7)),
  (⟨2,5,1,[false,false,true,true],5⟩,(3,7)),
  (⟨2,5,1,[true,false,true,true],5⟩,(5,7)),
  (⟨2,5,1,[true,false,true,true],5⟩,(6,7)),
  (⟨2,5,1,[true,false,true,true],5⟩,(4,7)),
  (⟨2,5,1,[true,false,true,true],5⟩,(3,7)),
  (⟨2,5,1,[true,false,true,true],6⟩,(5,7)),
  (⟨2,5,1,[true,false,true,true],6⟩,(6,7)),
  (⟨2,5,1,[true,false,true,true],6⟩,(4,7)),
  (⟨2,5,1,[true,false,true,true],6⟩,(3,7)),
  (⟨2,5,1,[false,true,true,true],5⟩,(5,7)),
  (⟨2,5,1,[false,true,true,true],5⟩,(6,7)),
  (⟨2,5,1,[false,true,true,true],5⟩,(4,7)),
  (⟨2,5,1,[false,true,true,true],5⟩,(3,7)),
  (⟨2,5,1,[false,true,true,true],6⟩,(5,7)),
  (⟨2,5,1,[false,true,true,true],6⟩,(6,7)),
  (⟨2,5,1,[false,true,true,true],6⟩,(4,7)),
  (⟨2,5,1,[false,true,true,true],6⟩,(3,7)),
  (⟨2,5,1,[true,true,true,true],6⟩,(5,7)),
  (⟨2,5,1,[true,true,true,true],6⟩,(3,3)),
  (⟨2,5,1,[true,true,true,true],6⟩,(7,7)),
  (⟨2,5,1,[true,true,true,true],6⟩,(6,7)),
  (⟨2,5,1,[true,true,true,true],6⟩,(4,7)),
  (⟨2,5,1,[true,true,true,true],6⟩,(3,7)),
  (⟨2,5,1,[true,true,true,true],7⟩,(5,7)),
  (⟨2,5,1,[true,true,true,true],7⟩,(3,3)),
  (⟨2,5,1,[true,true,true,true],7⟩,(7,7)),
  (⟨2,5,1,[true,true,true,true],7⟩,(6,7)),
  (⟨2,5,1,[true,true,true,true],7⟩,(4,7)),
  (⟨2,5,1,[true,true,true,true],7⟩,(3,7))
]
  | 4 => [
  (⟨4,5,1,[false,false,false,false],4⟩,(5,6)),
  (⟨4,5,1,[false,false,false,false],4⟩,(5,5)),
  (⟨4,5,1,[false,false,false,false],4⟩,(6,6)),
  (⟨4,5,1,[false,false,false,false],5⟩,(5,6)),
  (⟨4,5,1,[false,false,false,false],5⟩,(5,5)),
  (⟨4,5,1,[false,false,false,false],5⟩,(6,6)),
  (⟨4,5,1,[true,false,false,false],5⟩,(5,6)),
  (⟨4,5,1,[true,false,false,false],5⟩,(6,6)),
  (⟨4,5,1,[true,false,false,false],6⟩,(5,6)),
  (⟨4,5,1,[true,false,false,false],6⟩,(6,6)),
  (⟨4,5,1,[false,true,false,false],5⟩,(5,6)),
  (⟨4,5,1,[false,true,false,false],5⟩,(6,6)),
  (⟨4,5,1,[false,true,false,false],6⟩,(5,6)),
  (⟨4,5,1,[false,true,false,false],6⟩,(6,6)),
  (⟨4,5,1,[false,false,true,false],5⟩,(5,6)),
  (⟨4,5,1,[false,false,true,false],5⟩,(6,6)),
  (⟨4,5,1,[false,false,true,false],6⟩,(5,6)),
  (⟨4,5,1,[false,false,true,false],6⟩,(6,6)),
  (⟨4,5,1,[false,false,false,true],5⟩,(5,6)),
  (⟨4,5,1,[false,false,false,true],5⟩,(6,6)),
  (⟨4,5,1,[false,false,false,true],6⟩,(5,6)),
  (⟨4,5,1,[false,false,false,true],6⟩,(6,6))
]
  | _ => []
def allSupport : List Cell := (List.range 5).flatMap support
def raw : List Cell := [
  (⟨2,5,1,[true,true,false,false],4⟩,(5,7)),
  (⟨2,5,1,[true,false,true,false],4⟩,(5,7)),
  (⟨2,5,1,[true,false,true,false],4⟩,(3,7)),
  (⟨2,5,1,[true,false,true,false],5⟩,(3,7)),
  (⟨2,5,1,[false,true,true,false],4⟩,(3,7)),
  (⟨2,5,1,[false,true,true,false],5⟩,(3,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(5,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(4,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(3,7)),
  (⟨2,5,1,[true,false,false,true],5⟩,(4,7)),
  (⟨2,5,1,[true,false,false,true],5⟩,(3,7)),
  (⟨2,5,1,[false,true,false,true],4⟩,(3,7)),
  (⟨2,5,1,[false,true,false,true],5⟩,(3,7)),
  (⟨4,5,1,[false,false,false,false],4⟩,(5,6)),
  (⟨4,5,1,[false,false,false,false],5⟩,(5,6)),
  (⟨4,5,1,[false,false,false,false],5⟩,(5,5)),
  (⟨4,5,1,[true,false,false,false],5⟩,(5,6)),
  (⟨4,5,1,[true,false,false,false],6⟩,(5,6)),
  (⟨4,5,1,[false,true,false,false],5⟩,(5,6)),
  (⟨4,5,1,[false,true,false,false],6⟩,(5,6)),
  (⟨4,5,1,[false,false,true,false],5⟩,(5,6)),
  (⟨4,5,1,[false,false,true,false],6⟩,(5,6)),
  (⟨4,5,1,[false,false,false,true],5⟩,(5,6)),
  (⟨4,5,1,[false,false,false,true],6⟩,(5,6))
]
def candidates : List Cell := [
  (⟨2,5,1,[true,false,true,false],4⟩,(3,7)),
  (⟨2,5,1,[true,false,true,false],5⟩,(3,7)),
  (⟨2,5,1,[false,true,true,false],4⟩,(3,7)),
  (⟨2,5,1,[false,true,true,false],5⟩,(3,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(3,7)),
  (⟨2,5,1,[true,false,false,true],4⟩,(4,7)),
  (⟨2,5,1,[true,false,false,true],5⟩,(3,7)),
  (⟨2,5,1,[true,false,false,true],5⟩,(4,7)),
  (⟨2,5,1,[false,true,false,true],4⟩,(3,7)),
  (⟨2,5,1,[false,true,false,true],5⟩,(3,7)),
  (⟨4,5,1,[false,false,false,false],5⟩,(5,5))
]
def archived : List (ℕ × GapID) := [
  (4542,(3,7)),
  (4543,(3,7)),
  (4544,(3,7)),
  (4545,(3,7)),
  (4550,(3,7)),
  (4550,(4,7)),
  (4551,(3,7)),
  (4551,(4,7)),
  (4552,(3,7)),
  (4553,(3,7)),
  (5585,(5,5))
]
def decoded : List Cell := archived.filterMap fun q => (catalogue[q.1]?).map fun l => (l,q.2)
theorem archive_exact : archived.Nodup ∧ archived.length=11 ∧ decoded=candidates := by decide +kernel
theorem census : ((List.range 5).flatMap layoutsFor).length=160 ∧ gapOrder.length=45 ∧
    allSupport.length=138 ∧ raw.length=24 ∧ raw.Nodup ∧ candidates.length=11 ∧ candidates.Nodup := by decide +kernel
theorem filter_test : raw.all (fun c => decide (c∈candidates ∨ c.2=(5,6) ∨ c.2=(5,7)))=true ∧
    candidates.all (fun c => decide (c∈raw ∧ c.2≠(5,6) ∧ c.2≠(5,7)))=true := by decide +kernel
theorem regular_exact {c : Cell} : c∈candidates ↔ c∈raw ∧ c.2≠(5,6) ∧ c.2≠(5,7) := by
  constructor
  · intro h
    exact of_decide_eq_true (List.all_eq_true.mp filter_test.2 c h)
  · rintro ⟨h,h6,h7⟩
    have key : c∈candidates ∨ c.2=(5,6) ∨ c.2=(5,7) := of_decide_eq_true (List.all_eq_true.mp filter_test.1 c h)
    exact key.resolve_right (not_or.mpr ⟨h6,h7⟩)

theorem group_eq : allSupport=group0++group1++group2++group3++group4++group5++group6++group7 := by decide +kernel
end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell DigitMasks previous matched describes compatibleMasks compatible_of_fits)
open Gap57 (incomingMasks incoming_all incoming_correct fits_of_match)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def currentMasks (a : ℕ) := (layoutsFor a).zip (maskTable a)

theorem current_all {a : ℕ} (ha : a<5) : (currentMasks a).map Prod.fst=layoutsFor a := by
  interval_cases a <;> decide +kernel

theorem current_correct {a : ℕ} (ha : a<5) : ((currentMasks a).all fun q =>
    describes q.1.input (initial q.1) q.2)=true := by
  interval_cases a <;> decide +kernel

def compatible (a : ℕ) : List Cell := (currentMasks a).flatMap fun x =>
  (incomingMasks.filter fun y => compatibleMasks x.2 y.2).map fun y => (x.1,y.1)

theorem table_correct {a : ℕ} (ha : a<5) : compatible a=support a := by
  interval_cases a <;> decide +kernel

theorem support_exact {l : Layout} {g : GapID} {u v : Counts} (hl : l∈catalogue)
    (lo : l.innerWidth=1) (hi : l.outerWidth=5) (hg : g∈gapOrder) (join : matched (l,g) u v) :
    (l,g)∈allSupport := by
  obtain ⟨ha,mem⟩ := in_layouts hl lo hi
  rw [←current_all ha] at mem
  rw [←incoming_all] at hg
  obtain ⟨⟨l',m⟩,hm,e⟩ := List.mem_map.mp mem
  obtain ⟨⟨g',n⟩,hn,rfl⟩ := List.mem_map.mp hg
  have cf := List.all_eq_true.mp (current_correct ha) (l',m) hm
  change describes l'.input (initial l') m=true at cf
  change l'=l at e
  rw [e] at cf
  have good := compatible_of_fits cf (List.all_eq_true.mp incoming_correct _ hn) (fits_of_match join)
  have found : (l,g')∈compatible l.lower :=
    List.mem_flatMap.mpr ⟨_,hm,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hn,good⟩,by simp [e]⟩⟩
  rw [table_correct ha] at found
  exact List.mem_flatMap.mpr ⟨l.lower,List.mem_range.mpr ha,found⟩

end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell previous matched matched_digit masked)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private theorem allow0_0 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],2⟩,(5,7)) u v) : (⟨2,5,1,[false,false,false,false],2⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow0_1 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],2⟩,(3,3)) u v) : (⟨2,5,1,[false,false,false,false],2⟩,(3,3))∈raw := by
  have d2 := matched_digit h 2
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2
  omega
private theorem allow0_2 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],2⟩,(7,7)) u v) : (⟨2,5,1,[false,false,false,false],2⟩,(7,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow0_3 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],2⟩,(6,7)) u v) : (⟨2,5,1,[false,false,false,false],2⟩,(6,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow0_4 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],2⟩,(4,7)) u v) : (⟨2,5,1,[false,false,false,false],2⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow0_5 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],2⟩,(3,7)) u v) : (⟨2,5,1,[false,false,false,false],2⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow0_6 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],3⟩,(5,7)) u v) : (⟨2,5,1,[false,false,false,false],3⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow0_7 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],3⟩,(3,3)) u v) : (⟨2,5,1,[false,false,false,false],3⟩,(3,3))∈raw := by
  have d2 := matched_digit h 2
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2
  omega
private theorem allow0_8 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],3⟩,(7,7)) u v) : (⟨2,5,1,[false,false,false,false],3⟩,(7,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow0_9 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],3⟩,(6,7)) u v) : (⟨2,5,1,[false,false,false,false],3⟩,(6,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow0_10 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],3⟩,(4,7)) u v) : (⟨2,5,1,[false,false,false,false],3⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow0_11 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,false],3⟩,(3,7)) u v) : (⟨2,5,1,[false,false,false,false],3⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow0_12 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,false],3⟩,(5,7)) u v) : (⟨2,5,1,[true,false,false,false],3⟩,(5,7))∈raw := by
  have d3 := matched_digit h 3
  have d4 := matched_digit h 4
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d4 d6
  omega
private theorem allow0_13 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,false],3⟩,(4,7)) u v) : (⟨2,5,1,[true,false,false,false],3⟩,(4,7))∈raw := by
  have d3 := matched_digit h 3
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d4 d5 d6
  omega
private theorem allow0_14 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,false],3⟩,(3,7)) u v) : (⟨2,5,1,[true,false,false,false],3⟩,(3,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow0_15 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,false],4⟩,(5,7)) u v) : (⟨2,5,1,[true,false,false,false],4⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow0_16 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,false],4⟩,(4,7)) u v) : (⟨2,5,1,[true,false,false,false],4⟩,(4,7))∈raw := by
  have d3 := matched_digit h 3
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d4 d5 d6
  omega
private theorem allow0_17 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,false],4⟩,(3,7)) u v) : (⟨2,5,1,[true,false,false,false],4⟩,(3,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
theorem restrictGroup0 {c : Cell} {u v : Counts} (hc : c∈group0) (h : matched c u v) : c∈raw := by
  simp only [group0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact allow0_0 h
  · exact allow0_1 h
  · exact allow0_2 h
  · exact allow0_3 h
  · exact allow0_4 h
  · exact allow0_5 h
  · exact allow0_6 h
  · exact allow0_7 h
  · exact allow0_8 h
  · exact allow0_9 h
  · exact allow0_10 h
  · exact allow0_11 h
  · exact allow0_12 h
  · exact allow0_13 h
  · exact allow0_14 h
  · exact allow0_15 h
  · exact allow0_16 h
  · exact allow0_17 h
end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell previous matched matched_digit masked)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private theorem allow1_0 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,false],3⟩,(5,7)) u v) : (⟨2,5,1,[false,true,false,false],3⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow1_1 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,false],3⟩,(4,7)) u v) : (⟨2,5,1,[false,true,false,false],3⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow1_2 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,false],3⟩,(3,7)) u v) : (⟨2,5,1,[false,true,false,false],3⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow1_3 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,false],4⟩,(5,7)) u v) : (⟨2,5,1,[false,true,false,false],4⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow1_4 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,false],4⟩,(4,7)) u v) : (⟨2,5,1,[false,true,false,false],4⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow1_5 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,false],4⟩,(3,7)) u v) : (⟨2,5,1,[false,true,false,false],4⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow1_6 {u v : Counts} (_h : matched (⟨2,5,1,[true,true,false,false],4⟩,(5,7)) u v) : (⟨2,5,1,[true,true,false,false],4⟩,(5,7))∈raw := by
  decide +kernel
private theorem allow1_7 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,false],4⟩,(4,7)) u v) : (⟨2,5,1,[true,true,false,false],4⟩,(4,7))∈raw := by
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d4 d5
  omega
private theorem allow1_8 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,false],4⟩,(3,7)) u v) : (⟨2,5,1,[true,true,false,false],4⟩,(3,7))∈raw := by
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d4 d5 d6
  omega
private theorem allow1_9 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,false],5⟩,(5,7)) u v) : (⟨2,5,1,[true,true,false,false],5⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d4 d5 d6 d7
  omega
private theorem allow1_10 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,false],5⟩,(4,7)) u v) : (⟨2,5,1,[true,true,false,false],5⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow1_11 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,false],5⟩,(3,7)) u v) : (⟨2,5,1,[true,true,false,false],5⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow1_12 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,false],3⟩,(5,7)) u v) : (⟨2,5,1,[false,false,true,false],3⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow1_13 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,false],3⟩,(4,7)) u v) : (⟨2,5,1,[false,false,true,false],3⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow1_14 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,false],3⟩,(3,7)) u v) : (⟨2,5,1,[false,false,true,false],3⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d6 d7
  omega
private theorem allow1_15 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,false],4⟩,(5,7)) u v) : (⟨2,5,1,[false,false,true,false],4⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow1_16 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,false],4⟩,(4,7)) u v) : (⟨2,5,1,[false,false,true,false],4⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow1_17 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,false],4⟩,(3,7)) u v) : (⟨2,5,1,[false,false,true,false],4⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d6 d7
  omega
theorem restrictGroup1 {c : Cell} {u v : Counts} (hc : c∈group1) (h : matched c u v) : c∈raw := by
  simp only [group1,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact allow1_0 h
  · exact allow1_1 h
  · exact allow1_2 h
  · exact allow1_3 h
  · exact allow1_4 h
  · exact allow1_5 h
  · exact allow1_6 h
  · exact allow1_7 h
  · exact allow1_8 h
  · exact allow1_9 h
  · exact allow1_10 h
  · exact allow1_11 h
  · exact allow1_12 h
  · exact allow1_13 h
  · exact allow1_14 h
  · exact allow1_15 h
  · exact allow1_16 h
  · exact allow1_17 h
end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell previous matched matched_digit masked)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private theorem allow2_0 {u v : Counts} (_h : matched (⟨2,5,1,[true,false,true,false],4⟩,(5,7)) u v) : (⟨2,5,1,[true,false,true,false],4⟩,(5,7))∈raw := by
  decide +kernel
private theorem allow2_1 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,false],4⟩,(4,7)) u v) : (⟨2,5,1,[true,false,true,false],4⟩,(4,7))∈raw := by
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d4 d5
  omega
private theorem allow2_2 {u v : Counts} (_h : matched (⟨2,5,1,[true,false,true,false],4⟩,(3,7)) u v) : (⟨2,5,1,[true,false,true,false],4⟩,(3,7))∈raw := by
  decide +kernel
private theorem allow2_3 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,false],5⟩,(5,7)) u v) : (⟨2,5,1,[true,false,true,false],5⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d4 d5 d6 d7
  omega
private theorem allow2_4 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,false],5⟩,(4,7)) u v) : (⟨2,5,1,[true,false,true,false],5⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow2_5 {u v : Counts} (_h : matched (⟨2,5,1,[true,false,true,false],5⟩,(3,7)) u v) : (⟨2,5,1,[true,false,true,false],5⟩,(3,7))∈raw := by
  decide +kernel
private theorem allow2_6 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,false],4⟩,(5,7)) u v) : (⟨2,5,1,[false,true,true,false],4⟩,(5,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow2_7 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,false],4⟩,(4,7)) u v) : (⟨2,5,1,[false,true,true,false],4⟩,(4,7))∈raw := by
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d4 d5
  omega
private theorem allow2_8 {u v : Counts} (_h : matched (⟨2,5,1,[false,true,true,false],4⟩,(3,7)) u v) : (⟨2,5,1,[false,true,true,false],4⟩,(3,7))∈raw := by
  decide +kernel
private theorem allow2_9 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,false],5⟩,(5,7)) u v) : (⟨2,5,1,[false,true,true,false],5⟩,(5,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow2_10 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,false],5⟩,(4,7)) u v) : (⟨2,5,1,[false,true,true,false],5⟩,(4,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow2_11 {u v : Counts} (_h : matched (⟨2,5,1,[false,true,true,false],5⟩,(3,7)) u v) : (⟨2,5,1,[false,true,true,false],5⟩,(3,7))∈raw := by
  decide +kernel
private theorem allow2_12 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,false],5⟩,(5,7)) u v) : (⟨2,5,1,[true,true,true,false],5⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d4 := matched_digit h 4
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d4 d7
  omega
private theorem allow2_13 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,false],5⟩,(6,7)) u v) : (⟨2,5,1,[true,true,true,false],5⟩,(6,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow2_14 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,false],5⟩,(4,7)) u v) : (⟨2,5,1,[true,true,true,false],5⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow2_15 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,false],5⟩,(3,7)) u v) : (⟨2,5,1,[true,true,true,false],5⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d4 d5 d7
  omega
private theorem allow2_16 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,false],6⟩,(5,7)) u v) : (⟨2,5,1,[true,true,true,false],6⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d4 := matched_digit h 4
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d4 d7
  omega
private theorem allow2_17 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,false],6⟩,(6,7)) u v) : (⟨2,5,1,[true,true,true,false],6⟩,(6,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
theorem restrictGroup2 {c : Cell} {u v : Counts} (hc : c∈group2) (h : matched c u v) : c∈raw := by
  simp only [group2,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact allow2_0 h
  · exact allow2_1 h
  · exact allow2_2 h
  · exact allow2_3 h
  · exact allow2_4 h
  · exact allow2_5 h
  · exact allow2_6 h
  · exact allow2_7 h
  · exact allow2_8 h
  · exact allow2_9 h
  · exact allow2_10 h
  · exact allow2_11 h
  · exact allow2_12 h
  · exact allow2_13 h
  · exact allow2_14 h
  · exact allow2_15 h
  · exact allow2_16 h
  · exact allow2_17 h
end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell previous matched matched_digit masked)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private theorem allow3_0 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,false],6⟩,(4,7)) u v) : (⟨2,5,1,[true,true,true,false],6⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow3_1 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,false],6⟩,(3,7)) u v) : (⟨2,5,1,[true,true,true,false],6⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d4 d5 d7
  omega
private theorem allow3_2 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,true],3⟩,(5,7)) u v) : (⟨2,5,1,[false,false,false,true],3⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow3_3 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,true],3⟩,(4,7)) u v) : (⟨2,5,1,[false,false,false,true],3⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow3_4 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,true],3⟩,(3,7)) u v) : (⟨2,5,1,[false,false,false,true],3⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d6 d7
  omega
private theorem allow3_5 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,true],4⟩,(5,7)) u v) : (⟨2,5,1,[false,false,false,true],4⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow3_6 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,true],4⟩,(4,7)) u v) : (⟨2,5,1,[false,false,false,true],4⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow3_7 {u v : Counts} (h : matched (⟨2,5,1,[false,false,false,true],4⟩,(3,7)) u v) : (⟨2,5,1,[false,false,false,true],4⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d6 d7
  omega
private theorem allow3_8 {u v : Counts} (_h : matched (⟨2,5,1,[true,false,false,true],4⟩,(5,7)) u v) : (⟨2,5,1,[true,false,false,true],4⟩,(5,7))∈raw := by
  decide +kernel
private theorem allow3_9 {u v : Counts} (_h : matched (⟨2,5,1,[true,false,false,true],4⟩,(4,7)) u v) : (⟨2,5,1,[true,false,false,true],4⟩,(4,7))∈raw := by
  decide +kernel
private theorem allow3_10 {u v : Counts} (_h : matched (⟨2,5,1,[true,false,false,true],4⟩,(3,7)) u v) : (⟨2,5,1,[true,false,false,true],4⟩,(3,7))∈raw := by
  decide +kernel
private theorem allow3_11 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,true],5⟩,(5,7)) u v) : (⟨2,5,1,[true,false,false,true],5⟩,(5,7))∈raw := by
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d4 d5
  omega
private theorem allow3_12 {u v : Counts} (_h : matched (⟨2,5,1,[true,false,false,true],5⟩,(4,7)) u v) : (⟨2,5,1,[true,false,false,true],5⟩,(4,7))∈raw := by
  decide +kernel
private theorem allow3_13 {u v : Counts} (_h : matched (⟨2,5,1,[true,false,false,true],5⟩,(3,7)) u v) : (⟨2,5,1,[true,false,false,true],5⟩,(3,7))∈raw := by
  decide +kernel
private theorem allow3_14 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,true],4⟩,(5,7)) u v) : (⟨2,5,1,[false,true,false,true],4⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow3_15 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,true],4⟩,(4,7)) u v) : (⟨2,5,1,[false,true,false,true],4⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow3_16 {u v : Counts} (_h : matched (⟨2,5,1,[false,true,false,true],4⟩,(3,7)) u v) : (⟨2,5,1,[false,true,false,true],4⟩,(3,7))∈raw := by
  decide +kernel
private theorem allow3_17 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,true],5⟩,(5,7)) u v) : (⟨2,5,1,[false,true,false,true],5⟩,(5,7))∈raw := by
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d4 d5
  omega
theorem restrictGroup3 {c : Cell} {u v : Counts} (hc : c∈group3) (h : matched c u v) : c∈raw := by
  simp only [group3,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact allow3_0 h
  · exact allow3_1 h
  · exact allow3_2 h
  · exact allow3_3 h
  · exact allow3_4 h
  · exact allow3_5 h
  · exact allow3_6 h
  · exact allow3_7 h
  · exact allow3_8 h
  · exact allow3_9 h
  · exact allow3_10 h
  · exact allow3_11 h
  · exact allow3_12 h
  · exact allow3_13 h
  · exact allow3_14 h
  · exact allow3_15 h
  · exact allow3_16 h
  · exact allow3_17 h
end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell previous matched matched_digit masked)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private theorem allow4_0 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,true],5⟩,(4,7)) u v) : (⟨2,5,1,[false,true,false,true],5⟩,(4,7))∈raw := by
  have d3 := matched_digit h 3
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d4 d5 d6
  omega
private theorem allow4_1 {u v : Counts} (_h : matched (⟨2,5,1,[false,true,false,true],5⟩,(3,7)) u v) : (⟨2,5,1,[false,true,false,true],5⟩,(3,7))∈raw := by
  decide +kernel
private theorem allow4_2 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,true],5⟩,(5,7)) u v) : (⟨2,5,1,[true,true,false,true],5⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow4_3 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,true],5⟩,(6,7)) u v) : (⟨2,5,1,[true,true,false,true],5⟩,(6,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow4_4 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,true],5⟩,(4,7)) u v) : (⟨2,5,1,[true,true,false,true],5⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow4_5 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,true],5⟩,(3,7)) u v) : (⟨2,5,1,[true,true,false,true],5⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow4_6 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,true],6⟩,(5,7)) u v) : (⟨2,5,1,[true,true,false,true],6⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow4_7 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,true],6⟩,(6,7)) u v) : (⟨2,5,1,[true,true,false,true],6⟩,(6,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow4_8 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,true],6⟩,(4,7)) u v) : (⟨2,5,1,[true,true,false,true],6⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow4_9 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,true],6⟩,(3,7)) u v) : (⟨2,5,1,[true,true,false,true],6⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d7
  omega
private theorem allow4_10 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,true],4⟩,(5,7)) u v) : (⟨2,5,1,[false,false,true,true],4⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow4_11 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,true],4⟩,(4,7)) u v) : (⟨2,5,1,[false,false,true,true],4⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow4_12 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,true],4⟩,(3,7)) u v) : (⟨2,5,1,[false,false,true,true],4⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d6 d7
  omega
private theorem allow4_13 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,true],5⟩,(5,7)) u v) : (⟨2,5,1,[false,false,true,true],5⟩,(5,7))∈raw := by
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d4 d5
  omega
private theorem allow4_14 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,true],5⟩,(4,7)) u v) : (⟨2,5,1,[false,false,true,true],5⟩,(4,7))∈raw := by
  have d3 := matched_digit h 3
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d4 d5
  omega
private theorem allow4_15 {u v : Counts} (h : matched (⟨2,5,1,[false,false,true,true],5⟩,(3,7)) u v) : (⟨2,5,1,[false,false,true,true],5⟩,(3,7))∈raw := by
  have d3 := matched_digit h 3
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d4 d5
  omega
private theorem allow4_16 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,true],5⟩,(5,7)) u v) : (⟨2,5,1,[true,false,true,true],5⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow4_17 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,true],5⟩,(6,7)) u v) : (⟨2,5,1,[true,false,true,true],5⟩,(6,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
theorem restrictGroup4 {c : Cell} {u v : Counts} (hc : c∈group4) (h : matched c u v) : c∈raw := by
  simp only [group4,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact allow4_0 h
  · exact allow4_1 h
  · exact allow4_2 h
  · exact allow4_3 h
  · exact allow4_4 h
  · exact allow4_5 h
  · exact allow4_6 h
  · exact allow4_7 h
  · exact allow4_8 h
  · exact allow4_9 h
  · exact allow4_10 h
  · exact allow4_11 h
  · exact allow4_12 h
  · exact allow4_13 h
  · exact allow4_14 h
  · exact allow4_15 h
  · exact allow4_16 h
  · exact allow4_17 h
end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell previous matched matched_digit masked)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private theorem allow5_0 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,true],5⟩,(4,7)) u v) : (⟨2,5,1,[true,false,true,true],5⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow5_1 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,true],5⟩,(3,7)) u v) : (⟨2,5,1,[true,false,true,true],5⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow5_2 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,true],6⟩,(5,7)) u v) : (⟨2,5,1,[true,false,true,true],6⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow5_3 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,true],6⟩,(6,7)) u v) : (⟨2,5,1,[true,false,true,true],6⟩,(6,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow5_4 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,true],6⟩,(4,7)) u v) : (⟨2,5,1,[true,false,true,true],6⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow5_5 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,true],6⟩,(3,7)) u v) : (⟨2,5,1,[true,false,true,true],6⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d3 d6 d7
  omega
private theorem allow5_6 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,true],5⟩,(5,7)) u v) : (⟨2,5,1,[false,true,true,true],5⟩,(5,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow5_7 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,true],5⟩,(6,7)) u v) : (⟨2,5,1,[false,true,true,true],5⟩,(6,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow5_8 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,true],5⟩,(4,7)) u v) : (⟨2,5,1,[false,true,true,true],5⟩,(4,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow5_9 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,true],5⟩,(3,7)) u v) : (⟨2,5,1,[false,true,true,true],5⟩,(3,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow5_10 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,true],6⟩,(5,7)) u v) : (⟨2,5,1,[false,true,true,true],6⟩,(5,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow5_11 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,true],6⟩,(6,7)) u v) : (⟨2,5,1,[false,true,true,true],6⟩,(6,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow5_12 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,true],6⟩,(4,7)) u v) : (⟨2,5,1,[false,true,true,true],6⟩,(4,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow5_13 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,true],6⟩,(3,7)) u v) : (⟨2,5,1,[false,true,true,true],6⟩,(3,7))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow5_14 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],6⟩,(5,7)) u v) : (⟨2,5,1,[true,true,true,true],6⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d4 := matched_digit h 4
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d4 d7
  omega
private theorem allow5_15 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],6⟩,(3,3)) u v) : (⟨2,5,1,[true,true,true,true],6⟩,(3,3))∈raw := by
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d7
  omega
private theorem allow5_16 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],6⟩,(7,7)) u v) : (⟨2,5,1,[true,true,true,true],6⟩,(7,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow5_17 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],6⟩,(6,7)) u v) : (⟨2,5,1,[true,true,true,true],6⟩,(6,7))∈raw := by
  have d2 := matched_digit h 2
  have d5 := matched_digit h 5
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d5 d7
  omega
theorem restrictGroup5 {c : Cell} {u v : Counts} (hc : c∈group5) (h : matched c u v) : c∈raw := by
  simp only [group5,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact allow5_0 h
  · exact allow5_1 h
  · exact allow5_2 h
  · exact allow5_3 h
  · exact allow5_4 h
  · exact allow5_5 h
  · exact allow5_6 h
  · exact allow5_7 h
  · exact allow5_8 h
  · exact allow5_9 h
  · exact allow5_10 h
  · exact allow5_11 h
  · exact allow5_12 h
  · exact allow5_13 h
  · exact allow5_14 h
  · exact allow5_15 h
  · exact allow5_16 h
  · exact allow5_17 h
end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell previous matched matched_digit masked)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private theorem allow6_0 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],6⟩,(4,7)) u v) : (⟨2,5,1,[true,true,true,true],6⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d5 := matched_digit h 5
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d5 d7
  omega
private theorem allow6_1 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],6⟩,(3,7)) u v) : (⟨2,5,1,[true,true,true,true],6⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow6_2 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],7⟩,(5,7)) u v) : (⟨2,5,1,[true,true,true,true],7⟩,(5,7))∈raw := by
  have d2 := matched_digit h 2
  have d4 := matched_digit h 4
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d4 d7
  omega
private theorem allow6_3 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],7⟩,(3,3)) u v) : (⟨2,5,1,[true,true,true,true],7⟩,(3,3))∈raw := by
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d7
  omega
private theorem allow6_4 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],7⟩,(7,7)) u v) : (⟨2,5,1,[true,true,true,true],7⟩,(7,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow6_5 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],7⟩,(6,7)) u v) : (⟨2,5,1,[true,true,true,true],7⟩,(6,7))∈raw := by
  have d2 := matched_digit h 2
  have d5 := matched_digit h 5
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d5 d7
  omega
private theorem allow6_6 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],7⟩,(4,7)) u v) : (⟨2,5,1,[true,true,true,true],7⟩,(4,7))∈raw := by
  have d2 := matched_digit h 2
  have d5 := matched_digit h 5
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d5 d7
  omega
private theorem allow6_7 {u v : Counts} (h : matched (⟨2,5,1,[true,true,true,true],7⟩,(3,7)) u v) : (⟨2,5,1,[true,true,true,true],7⟩,(3,7))∈raw := by
  have d2 := matched_digit h 2
  have d7 := matched_digit h 7
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d2 d7
  omega
private theorem allow6_8 {u v : Counts} (_h : matched (⟨4,5,1,[false,false,false,false],4⟩,(5,6)) u v) : (⟨4,5,1,[false,false,false,false],4⟩,(5,6))∈raw := by
  decide +kernel
private theorem allow6_9 {u v : Counts} (h : matched (⟨4,5,1,[false,false,false,false],4⟩,(5,5)) u v) : (⟨4,5,1,[false,false,false,false],4⟩,(5,5))∈raw := by
  have d4 := matched_digit h 4
  have d5 := matched_digit h 5
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d4 d5
  omega
private theorem allow6_10 {u v : Counts} (h : matched (⟨4,5,1,[false,false,false,false],4⟩,(6,6)) u v) : (⟨4,5,1,[false,false,false,false],4⟩,(6,6))∈raw := by
  have d4 := matched_digit h 4
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d4
  omega
private theorem allow6_11 {u v : Counts} (_h : matched (⟨4,5,1,[false,false,false,false],5⟩,(5,6)) u v) : (⟨4,5,1,[false,false,false,false],5⟩,(5,6))∈raw := by
  decide +kernel
private theorem allow6_12 {u v : Counts} (_h : matched (⟨4,5,1,[false,false,false,false],5⟩,(5,5)) u v) : (⟨4,5,1,[false,false,false,false],5⟩,(5,5))∈raw := by
  decide +kernel
private theorem allow6_13 {u v : Counts} (h : matched (⟨4,5,1,[false,false,false,false],5⟩,(6,6)) u v) : (⟨4,5,1,[false,false,false,false],5⟩,(6,6))∈raw := by
  have d4 := matched_digit h 4
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d4
  omega
private theorem allow6_14 {u v : Counts} (_h : matched (⟨4,5,1,[true,false,false,false],5⟩,(5,6)) u v) : (⟨4,5,1,[true,false,false,false],5⟩,(5,6))∈raw := by
  decide +kernel
private theorem allow6_15 {u v : Counts} (h : matched (⟨4,5,1,[true,false,false,false],5⟩,(6,6)) u v) : (⟨4,5,1,[true,false,false,false],5⟩,(6,6))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow6_16 {u v : Counts} (_h : matched (⟨4,5,1,[true,false,false,false],6⟩,(5,6)) u v) : (⟨4,5,1,[true,false,false,false],6⟩,(5,6))∈raw := by
  decide +kernel
private theorem allow6_17 {u v : Counts} (h : matched (⟨4,5,1,[true,false,false,false],6⟩,(6,6)) u v) : (⟨4,5,1,[true,false,false,false],6⟩,(6,6))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
theorem restrictGroup6 {c : Cell} {u v : Counts} (hc : c∈group6) (h : matched c u v) : c∈raw := by
  simp only [group6,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact allow6_0 h
  · exact allow6_1 h
  · exact allow6_2 h
  · exact allow6_3 h
  · exact allow6_4 h
  · exact allow6_5 h
  · exact allow6_6 h
  · exact allow6_7 h
  · exact allow6_8 h
  · exact allow6_9 h
  · exact allow6_10 h
  · exact allow6_11 h
  · exact allow6_12 h
  · exact allow6_13 h
  · exact allow6_14 h
  · exact allow6_15 h
  · exact allow6_16 h
  · exact allow6_17 h
end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell previous matched matched_digit masked)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private theorem allow7_0 {u v : Counts} (_h : matched (⟨4,5,1,[false,true,false,false],5⟩,(5,6)) u v) : (⟨4,5,1,[false,true,false,false],5⟩,(5,6))∈raw := by
  decide +kernel
private theorem allow7_1 {u v : Counts} (h : matched (⟨4,5,1,[false,true,false,false],5⟩,(6,6)) u v) : (⟨4,5,1,[false,true,false,false],5⟩,(6,6))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow7_2 {u v : Counts} (_h : matched (⟨4,5,1,[false,true,false,false],6⟩,(5,6)) u v) : (⟨4,5,1,[false,true,false,false],6⟩,(5,6))∈raw := by
  decide +kernel
private theorem allow7_3 {u v : Counts} (h : matched (⟨4,5,1,[false,true,false,false],6⟩,(6,6)) u v) : (⟨4,5,1,[false,true,false,false],6⟩,(6,6))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow7_4 {u v : Counts} (_h : matched (⟨4,5,1,[false,false,true,false],5⟩,(5,6)) u v) : (⟨4,5,1,[false,false,true,false],5⟩,(5,6))∈raw := by
  decide +kernel
private theorem allow7_5 {u v : Counts} (h : matched (⟨4,5,1,[false,false,true,false],5⟩,(6,6)) u v) : (⟨4,5,1,[false,false,true,false],5⟩,(6,6))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow7_6 {u v : Counts} (_h : matched (⟨4,5,1,[false,false,true,false],6⟩,(5,6)) u v) : (⟨4,5,1,[false,false,true,false],6⟩,(5,6))∈raw := by
  decide +kernel
private theorem allow7_7 {u v : Counts} (h : matched (⟨4,5,1,[false,false,true,false],6⟩,(6,6)) u v) : (⟨4,5,1,[false,false,true,false],6⟩,(6,6))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow7_8 {u v : Counts} (_h : matched (⟨4,5,1,[false,false,false,true],5⟩,(5,6)) u v) : (⟨4,5,1,[false,false,false,true],5⟩,(5,6))∈raw := by
  decide +kernel
private theorem allow7_9 {u v : Counts} (h : matched (⟨4,5,1,[false,false,false,true],5⟩,(6,6)) u v) : (⟨4,5,1,[false,false,false,true],5⟩,(6,6))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
private theorem allow7_10 {u v : Counts} (_h : matched (⟨4,5,1,[false,false,false,true],6⟩,(5,6)) u v) : (⟨4,5,1,[false,false,false,true],6⟩,(5,6))∈raw := by
  decide +kernel
private theorem allow7_11 {u v : Counts} (h : matched (⟨4,5,1,[false,false,false,true],6⟩,(6,6)) u v) : (⟨4,5,1,[false,false,false,true],6⟩,(6,6))∈raw := by
  have d3 := matched_digit h 3
  have d6 := matched_digit h 6
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at d3 d6
  omega
theorem restrictGroup7 {c : Cell} {u v : Counts} (hc : c∈group7) (h : matched c u v) : c∈raw := by
  simp only [group7,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact allow7_0 h
  · exact allow7_1 h
  · exact allow7_2 h
  · exact allow7_3 h
  · exact allow7_4 h
  · exact allow7_5 h
  · exact allow7_6 h
  · exact allow7_7 h
  · exact allow7_8 h
  · exact allow7_9 h
  · exact allow7_10 h
  · exact allow7_11 h
end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns
open Gap35 (Cell matched)

private theorem combine {as bs : List Cell}
    (left : ∀ {c : Cell} {u v : Counts}, c∈as → matched c u v → c∈raw)
    (right : ∀ {c : Cell} {u v : Counts}, c∈bs → matched c u v → c∈raw)
    {c : Cell} {u v : Counts} (mem : c∈as++bs) (h : matched c u v) : c∈raw :=
  (List.mem_append.mp mem).elim (fun m => left m h) (fun m => right m h)

theorem restrict_match {l : Layout} {g : GapID} {u v : Counts} (hl : l∈catalogue)
    (lo : l.innerWidth=1) (hi : l.outerWidth=5) (hg : g∈gapOrder) (h : matched (l,g) u v) :
    (l,g)∈raw := by
  have mem := support_exact hl lo hi hg h
  rw [group_eq] at mem
  exact combine (combine (combine (combine (combine (combine (combine (@restrictGroup0) (@restrictGroup1)) (@restrictGroup2)) (@restrictGroup3)) (@restrictGroup4)) (@restrictGroup5)) (@restrictGroup6)) (@restrictGroup7) mem h
end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns OMA.S_oeis_a164736
open Gap35 (Cell matched)
open Gap57 (before)
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
/-- A positive numeral, supplied in normal reading order and checked before it is used. -/
private structure Numeral where
  first : ℕ
  rest : List ℕ

private def Numeral.word (w : Numeral) := w.rest.reverse++[w.first]
private def Numeral.value (w : Numeral) := Nat.ofDigits 10 w.word
private def Numeral.valid (w : Numeral) := decide (w.first≠0) && w.word.all (fun d => decide (d<10))

private theorem Numeral.digits {w : Numeral} (h : w.valid=true) : Nat.digits 10 w.value=w.word := by
  obtain ⟨nz,small⟩ := Bool.and_eq_true_iff.mp h
  have positive : w.first≠0 := of_decide_eq_true nz
  apply Nat.digits_ofDigits _ (by decide) _ (fun d hd => of_decide_eq_true (List.all_eq_true.mp small d hd))
  simp [word,positive]

private def Numeral.subtract (w : Numeral) :=
  Nat.ofDigits 10 (w.word.insertionSort (· ≤ ·)) - Nat.ofDigits 10 (w.word.insertionSort (· ≥ ·))

private theorem Numeral.actual {w : Numeral} (h : w.valid=true) : K w.value=w.subtract := by
  rw [five_map_eq,OMA.S_oeis_a164734.kap,Numeral.digits h,Numeral.subtract]

private structure Example where
  start : Numeral
  middle : Numeral
  finish : Numeral
  u : Counts
  v : Counts

private def acceptsExample (q : Cell × Example) : Bool :=
  let c := q.1
  let w := q.2
  let p := before c.2
  (w.start.valid && w.middle.valid && w.finish.valid) &&
    decide (w.start.subtract=w.middle.value ∧ w.middle.subtract=w.finish.value) &&
    decide (p∈catalogue ∧ c.1∈catalogue) && (List.finRange 10).all fun d =>
      decide ((w.v d=0 ∨ initial p d=true) ∧ (w.u d=0 ∨ initial c.1 d=true) ∧
        w.start.word.count d.val=p.input.value w.v d ∧ w.middle.word.count d.val=p.output.value w.v d ∧
        w.middle.word.count d.val=c.1.input.value w.u d ∧ w.finish.word.count d.val=c.1.output.value w.u d)

private def examples : List (Cell × Example) := [
  ((⟨2,5,1,[true,true,false,false],4⟩,(5,7)),⟨⟨7,[7,5,5,0,0,0,0]⟩,⟨7,[7,5,4,4,4,2,3]⟩,⟨5,[4,0,9,9,8,5,5]⟩,(fun i => ([2,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,0,1,0,1,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[true,false,true,false],4⟩,(5,7)),⟨⟨7,[7,5,5,0,0,0,0]⟩,⟨7,[7,5,4,4,4,2,3]⟩,⟨5,[4,0,9,9,8,5,5]⟩,(fun i => ([2,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,0,1,0,1,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[true,false,true,false],4⟩,(3,7)),⟨⟨7,[4,3,0,0,0]⟩,⟨7,[4,2,6,5,3]⟩,⟨5,[3,0,8,6,5]⟩,(fun i => ([0,0,0,1,0,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[true,false,true,false],5⟩,(3,7)),⟨⟨7,[4,3,0,0,0]⟩,⟨7,[4,2,6,5,3]⟩,⟨5,[3,0,8,6,5]⟩,(fun i => ([0,0,0,1,0,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[false,true,true,false],4⟩,(3,7)),⟨⟨7,[4,3,0,0,0]⟩,⟨7,[4,2,6,5,3]⟩,⟨5,[3,0,8,6,5]⟩,(fun i => ([0,0,0,1,0,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[false,true,true,false],5⟩,(3,7)),⟨⟨7,[4,3,0,0,0]⟩,⟨7,[4,2,6,5,3]⟩,⟨5,[3,0,8,6,5]⟩,(fun i => ([0,0,0,1,0,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[true,false,false,true],4⟩,(5,7)),⟨⟨7,[7,5,5,0,0,0,0]⟩,⟨7,[7,5,4,4,4,2,3]⟩,⟨5,[4,0,9,9,8,5,5]⟩,(fun i => ([2,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,0,1,0,1,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[true,false,false,true],4⟩,(4,7)),⟨⟨7,[7,4,4,0,0,0,0]⟩,⟨7,[7,4,3,5,5,2,3]⟩,⟨5,[4,2,0,8,7,5,5]⟩,(fun i => ([0,0,1,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,1,0,0,1,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[true,false,false,true],4⟩,(3,7)),⟨⟨7,[4,3,0,0,0]⟩,⟨7,[4,2,6,5,3]⟩,⟨5,[3,0,8,6,5]⟩,(fun i => ([0,0,0,1,0,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[true,false,false,true],5⟩,(4,7)),⟨⟨7,[7,4,4,0,0,0,0]⟩,⟨7,[7,4,3,5,5,2,3]⟩,⟨5,[4,2,0,8,7,5,5]⟩,(fun i => ([0,0,1,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,1,0,0,1,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[true,false,false,true],5⟩,(3,7)),⟨⟨7,[4,3,0,0,0]⟩,⟨7,[4,2,6,5,3]⟩,⟨5,[3,0,8,6,5]⟩,(fun i => ([0,0,0,1,0,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[false,true,false,true],4⟩,(3,7)),⟨⟨7,[4,3,0,0,0]⟩,⟨7,[4,2,6,5,3]⟩,⟨5,[3,0,8,6,5]⟩,(fun i => ([0,0,0,1,0,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨2,5,1,[false,true,false,true],5⟩,(3,7)),⟨⟨7,[4,3,0,0,0]⟩,⟨7,[4,2,6,5,3]⟩,⟨5,[3,0,8,6,5]⟩,(fun i => ([0,0,0,1,0,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([0,0,0,0,1,0,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[false,false,false,false],4⟩,(5,6)),⟨⟨6,[5,5,0,0,0,0]⟩,⟨6,[5,4,9,4,4,4]⟩,⟨5,[2,0,9,8,7,5]⟩,(fun i => ([1,0,1,0,0,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([1,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[false,false,false,false],5⟩,(5,6)),⟨⟨6,[5,5,0,0,0,0,0]⟩,⟨6,[5,4,9,9,4,4,4]⟩,⟨5,[5,2,0,8,7,4,5]⟩,(fun i => ([0,0,1,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([2,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[false,false,false,false],5⟩,(5,5)),⟨⟨5,[5,0,0,0]⟩,⟨5,[4,9,4,5]⟩,⟨5,[0,9,8,5]⟩,(fun i => ([1,0,0,0,0,0,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([1,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[true,false,false,false],5⟩,(5,6)),⟨⟨6,[5,5,0,0,0,0,0,0,0]⟩,⟨6,[5,4,9,9,9,9,4,4,4]⟩,⟨5,[5,5,5,0,8,4,4,4,5]⟩,(fun i => ([0,0,0,0,0,3,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([4,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[true,false,false,false],6⟩,(5,6)),⟨⟨6,[5,5,0,0,0,0,0,0,0]⟩,⟨6,[5,4,9,9,9,9,4,4,4]⟩,⟨5,[5,5,5,0,8,4,4,4,5]⟩,(fun i => ([0,0,0,0,0,3,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([4,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[false,true,false,false],5⟩,(5,6)),⟨⟨6,[5,5,0,0,0,0,0,0,0]⟩,⟨6,[5,4,9,9,9,9,4,4,4]⟩,⟨5,[5,5,5,0,8,4,4,4,5]⟩,(fun i => ([0,0,0,0,0,3,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([4,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[false,true,false,false],6⟩,(5,6)),⟨⟨6,[5,5,0,0,0,0,0,0,0]⟩,⟨6,[5,4,9,9,9,9,4,4,4]⟩,⟨5,[5,5,5,0,8,4,4,4,5]⟩,(fun i => ([0,0,0,0,0,3,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([4,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[false,false,true,false],5⟩,(5,6)),⟨⟨6,[5,5,0,0,0,0,0,0,0]⟩,⟨6,[5,4,9,9,9,9,4,4,4]⟩,⟨5,[5,5,5,0,8,4,4,4,5]⟩,(fun i => ([0,0,0,0,0,3,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([4,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[false,false,true,false],6⟩,(5,6)),⟨⟨6,[5,5,0,0,0,0,0,0,0]⟩,⟨6,[5,4,9,9,9,9,4,4,4]⟩,⟨5,[5,5,5,0,8,4,4,4,5]⟩,(fun i => ([0,0,0,0,0,3,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([4,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[false,false,false,true],5⟩,(5,6)),⟨⟨6,[5,5,0,0,0,0,0,0,0]⟩,⟨6,[5,4,9,9,9,9,4,4,4]⟩,⟨5,[5,5,5,0,8,4,4,4,5]⟩,(fun i => ([0,0,0,0,0,3,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([4,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩),
  ((⟨4,5,1,[false,false,false,true],6⟩,(5,6)),⟨⟨6,[5,5,0,0,0,0,0,0,0]⟩,⟨6,[5,4,9,9,9,9,4,4,4]⟩,⟨5,[5,5,5,0,8,4,4,4,5]⟩,(fun i => ([0,0,0,0,0,3,0,0,0,0] : List ℕ)[i.val]?.getD 0),(fun i => ([4,0,0,0,0,1,0,0,0,0] : List ℕ)[i.val]?.getD 0)⟩)
]
private theorem examples_exact : examples.map Prod.fst=raw := by decide +kernel
private theorem checked_examples : examples.all acceptsExample=true := by decide +kernel
private theorem enabled_of_initial {l : Layout} {d : Fin 10} (h : initial l d=true) : l.enabled d := by
  change d=0 ∨ (l.innerWidth≤d.val ∧ d.val≤l.outerWidth)
  exact of_decide_eq_true h

/-- Each listed pair is realized by two consecutive genuine decimal subtractions. -/
theorem two_actual_steps {c : Cell} (record : c∈raw) :
    ∃ z u v, before c.2∈catalogue ∧ c.1∈catalogue ∧
      (before c.2).models z (K z) v ∧ c.1.models (K z) (K (K z)) u := by
  rw [←examples_exact] at record
  obtain ⟨⟨_,w⟩,mem,rfl⟩ := List.mem_map.mp record
  rename_i c
  let p := before c.2
  have pass := List.all_eq_true.mp checked_examples (c,w) mem
  obtain ⟨dataTests,tally⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨numberTests,lists⟩ := Bool.and_eq_true_iff.mp dataTests
  obtain ⟨valid,results⟩ := Bool.and_eq_true_iff.mp numberTests
  obtain ⟨zm,vf⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨vz,vm⟩ := Bool.and_eq_true_iff.mp zm
  have kz : w.start.subtract=w.middle.value ∧ w.middle.subtract=w.finish.value := of_decide_eq_true results
  have hs : K w.start.value=w.middle.value := (Numeral.actual vz).trans kz.1
  have hm : K w.middle.value=w.finish.value := (Numeral.actual vm).trans kz.2
  have dz : Nat.digits 10 w.start.value=w.start.word := Numeral.digits vz
  have dm : Nat.digits 10 w.middle.value=w.middle.word := Numeral.digits vm
  have df : Nat.digits 10 w.finish.value=w.finish.word := Numeral.digits vf
  have membership : p∈catalogue ∧ c.1∈catalogue := of_decide_eq_true lists
  have checks (d : Fin 10) : (w.v d=0 ∨ initial p d=true) ∧ (w.u d=0 ∨ initial c.1 d=true) ∧
      w.start.word.count d.val=p.input.value w.v d ∧ w.middle.word.count d.val=p.output.value w.v d ∧
      w.middle.word.count d.val=c.1.input.value w.u d ∧ w.finish.word.count d.val=c.1.output.value w.u d :=
    of_decide_eq_true (List.all_eq_true.mp tally d (List.mem_finRange d))
  refine ⟨w.start.value,w.u,w.v,membership.1,membership.2,?_⟩
  rw [hs,hm]
  refine ⟨⟨fun d hd => enabled_of_initial ((checks d).1.resolve_left hd.ne'),?_,?_⟩,
    ⟨fun d hd => enabled_of_initial ((checks d).2.1.resolve_left hd.ne'),?_,?_⟩⟩
  · simpa only [observed,dz] using fun d => (checks d).2.2.1
  · simpa only [observed,dm] using fun d => (checks d).2.2.2.1
  · simpa only [observed,dm] using fun d => (checks d).2.2.2.2.1
  · simpa only [observed,df] using fun d => (checks d).2.2.2.2.2

theorem exact_raw {l : Layout} {g : GapID} (hl : l∈catalogue) (lo : l.innerWidth=1)
    (hi : l.outerWidth=5) (hg : g∈gapOrder) :
    (∃ u v, matched (l,g) u v) ↔ (l,g)∈raw := by
  constructor
  · rintro ⟨u,v,h⟩
    exact restrict_match hl lo hi hg h
  · intro record
    obtain ⟨z,u,v,_,_,priorStep,toNext⟩ := two_actual_steps record
    exact ⟨u,v,fun j pos => decide_eq_true (toNext.1 j pos),
      fun j pos => decide_eq_true (priorStep.1 j pos),(funext toNext.2.1).symm.trans (funext priorStep.2.2)⟩

end FiveCert.Gap15

namespace FiveCert.Gap15.Attach
open KaprekarColumns Chamber
open FiveCert.Gap35 (matched matched_digit masked previous)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
def w0 (u : Counts) : Chamber.W := ⟨u 1,u 2,u 5,0,0⟩
def s0 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,-1,0,0,0⟩,⟨1,0,1,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨2,0,0,0,0,0⟩⟩
def b0 : Chamber.Context := [⟨0,0,-1,0,0,0⟩]
theorem fit0 {u v : Counts} (h : matched (⟨2,5,1,[true,true,false,false],4⟩,(5,7)) u v) : agrees15 u (w0 u) s0 ∧ Chamber.bounds (w0 u) b0 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s0,w0] <;> omega
  · intro f hf
    simp only [b0,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w0,Chamber.ev] <;> omega
def w1 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s1 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨1,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨2,0,0,0,0,0⟩⟩
def b1 : Chamber.Context := []
theorem fit1 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,false],4⟩,(5,7)) u v) : agrees15 u (w1 u) s1 ∧ Chamber.bounds (w1 u) b1 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s1,w1] <;> omega
  · intro f hf
    simp only [b1,List.mem_cons,List.not_mem_nil,or_false] at hf
def w2 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s2 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def b2 : Chamber.Context := [⟨-1,0,1,0,0,0⟩]
theorem fit2 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,false],4⟩,(3,7)) u v) : agrees15 u (w2 u) s2 ∧ Chamber.bounds (w2 u) b2 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s2,w2] <;> omega
  · intro f hf
    simp only [b2,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w2,Chamber.ev] <;> omega
def w3 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s3 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def b3 : Chamber.Context := [⟨-1,0,1,0,0,0⟩]
theorem fit3 {u v : Counts} (h : matched (⟨2,5,1,[true,false,true,false],5⟩,(3,7)) u v) : agrees15 u (w3 u) s3 ∧ Chamber.bounds (w3 u) b3 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s3,w3] <;> omega
  · intro f hf
    simp only [b3,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w3,Chamber.ev] <;> omega
def w4 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s4 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def b4 : Chamber.Context := [⟨-1,0,1,0,0,0⟩]
theorem fit4 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,false],4⟩,(3,7)) u v) : agrees15 u (w4 u) s4 ∧ Chamber.bounds (w4 u) b4 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s4,w4] <;> omega
  · intro f hf
    simp only [b4,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w4,Chamber.ev] <;> omega
def w5 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s5 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def b5 : Chamber.Context := [⟨-1,0,1,0,0,0⟩]
theorem fit5 {u v : Counts} (h : matched (⟨2,5,1,[false,true,true,false],5⟩,(3,7)) u v) : agrees15 u (w5 u) s5 ∧ Chamber.bounds (w5 u) b5 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s5,w5] <;> omega
  · intro f hf
    simp only [b5,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w5,Chamber.ev] <;> omega
end FiveCert.Gap15.Attach

namespace FiveCert.Gap15.Attach
open KaprekarColumns Chamber
open FiveCert.Gap35 (matched matched_digit masked previous)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
def w6 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s6 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨1,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨2,0,0,0,0,0⟩⟩
def b6 : Chamber.Context := []
theorem fit6 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,true],4⟩,(5,7)) u v) : agrees15 u (w6 u) s6 ∧ Chamber.bounds (w6 u) b6 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s6,w6] <;> omega
  · intro f hf
    simp only [b6,List.mem_cons,List.not_mem_nil,or_false] at hf
def w7 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s7 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨1,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨1,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def b7 : Chamber.Context := []
theorem fit7 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,true],4⟩,(4,7)) u v) : agrees15 u (w7 u) s7 ∧ Chamber.bounds (w7 u) b7 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s7,w7] <;> omega
  · intro f hf
    simp only [b7,List.mem_cons,List.not_mem_nil,or_false] at hf
def w8 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s8 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def b8 : Chamber.Context := [⟨-1,0,1,0,0,0⟩]
theorem fit8 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,true],4⟩,(3,7)) u v) : agrees15 u (w8 u) s8 ∧ Chamber.bounds (w8 u) b8 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s8,w8] <;> omega
  · intro f hf
    simp only [b8,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w8,Chamber.ev] <;> omega
def w9 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s9 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨1,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨1,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def b9 : Chamber.Context := []
theorem fit9 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,true],5⟩,(4,7)) u v) : agrees15 u (w9 u) s9 ∧ Chamber.bounds (w9 u) b9 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s9,w9] <;> omega
  · intro f hf
    simp only [b9,List.mem_cons,List.not_mem_nil,or_false] at hf
def w10 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s10 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def b10 : Chamber.Context := [⟨-1,0,1,0,0,0⟩]
theorem fit10 {u v : Counts} (h : matched (⟨2,5,1,[true,false,false,true],5⟩,(3,7)) u v) : agrees15 u (w10 u) s10 ∧ Chamber.bounds (w10 u) b10 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s10,w10] <;> omega
  · intro f hf
    simp only [b10,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w10,Chamber.ev] <;> omega
def w11 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s11 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def b11 : Chamber.Context := [⟨-1,0,1,0,0,0⟩]
theorem fit11 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,true],4⟩,(3,7)) u v) : agrees15 u (w11 u) s11 ∧ Chamber.bounds (w11 u) b11 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s11,w11] <;> omega
  · intro f hf
    simp only [b11,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w11,Chamber.ev] <;> omega
end FiveCert.Gap15.Attach

namespace FiveCert.Gap15.Attach
open KaprekarColumns Chamber
open FiveCert.Gap35 (matched matched_digit masked previous)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
def w12 (u : Counts) : Chamber.W := ⟨u 1,u 3,u 5,0,0⟩
def s12 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩⟩
def b12 : Chamber.Context := [⟨-1,0,1,0,0,0⟩]
theorem fit12 {u v : Counts} (h : matched (⟨2,5,1,[false,true,false,true],5⟩,(3,7)) u v) : agrees15 u (w12 u) s12 ∧ Chamber.bounds (w12 u) b12 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s12,w12] <;> omega
  · intro f hf
    simp only [b12,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w12,Chamber.ev] <;> omega
def w13 (u : Counts) : Chamber.W := ⟨u 1,u 5,0,0,0⟩
def s13 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨1,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨1,0,-1,0,0,0⟩⟩
def b13 : Chamber.Context := [⟨1,0,-1,0,0,0⟩]
theorem fit13 {u v : Counts} (h : matched (⟨4,5,1,[false,false,false,false],4⟩,(5,6)) u v) : agrees15 u (w13 u) s13 ∧ Chamber.bounds (w13 u) b13 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s13,w13] <;> omega
  · intro f hf
    simp only [b13,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w13,Chamber.ev] <;> omega
def w14 (u : Counts) : Chamber.W := ⟨u 1,u 0,0,0,0⟩
def s14 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨1,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨1,0,1,0,0,0⟩,⟨0,0,1,0,0,0⟩⟩
def b14 : Chamber.Context := []
theorem fit14 {u v : Counts} (h : matched (⟨4,5,1,[false,false,false,false],5⟩,(5,6)) u v) : agrees15 u (w14 u) s14 ∧ Chamber.bounds (w14 u) b14 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s14,w14] <;> omega
  · intro f hf
    simp only [b14,List.mem_cons,List.not_mem_nil,or_false] at hf
def w15 (u : Counts) : Chamber.W := ⟨u 1,u 5,0,0,0⟩
def s15 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨1,0,1,0,0,0⟩⟩
def b15 : Chamber.Context := []
theorem fit15 {u v : Counts} (h : matched (⟨4,5,1,[false,false,false,false],5⟩,(5,5)) u v) : agrees15 u (w15 u) s15 ∧ Chamber.bounds (w15 u) b15 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s15,w15] <;> omega
  · intro f hf
    simp only [b15,List.mem_cons,List.not_mem_nil,or_false] at hf
def w16 (u : Counts) : Chamber.W := ⟨u 4,u 0,0,0,0⟩
def s16 : Six := ⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,1,0,0,0,0⟩,⟨3,1,1,0,0,0⟩,⟨0,0,1,0,0,0⟩⟩
def b16 : Chamber.Context := []
theorem fit16 {u v : Counts} (h : matched (⟨4,5,1,[true,false,false,false],5⟩,(5,6)) u v) : agrees15 u (w16 u) s16 ∧ Chamber.bounds (w16 u) b16 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s16,w16] <;> omega
  · intro f hf
    simp only [b16,List.mem_cons,List.not_mem_nil,or_false] at hf
def w17 (u : Counts) : Chamber.W := ⟨u 1,u 4,0,0,0⟩
def s17 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨3,1,1,0,0,0⟩,⟨0,-1,0,0,0,0⟩⟩
def b17 : Chamber.Context := [⟨0,-1,0,0,0,0⟩]
theorem fit17 {u v : Counts} (h : matched (⟨4,5,1,[true,false,false,false],6⟩,(5,6)) u v) : agrees15 u (w17 u) s17 ∧ Chamber.bounds (w17 u) b17 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s17,w17] <;> omega
  · intro f hf
    simp only [b17,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w17,Chamber.ev] <;> omega
end FiveCert.Gap15.Attach

namespace FiveCert.Gap15.Attach
open KaprekarColumns Chamber
open FiveCert.Gap35 (matched matched_digit masked previous)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
def w18 (u : Counts) : Chamber.W := ⟨u 3,u 0,0,0,0⟩
def s18 : Six := ⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,1,0,0,0,0⟩,⟨0,-1,0,0,0,0⟩,⟨3,2,1,0,0,0⟩,⟨0,0,1,0,0,0⟩⟩
def b18 : Chamber.Context := [⟨0,-1,0,0,0,0⟩]
theorem fit18 {u v : Counts} (h : matched (⟨4,5,1,[false,true,false,false],5⟩,(5,6)) u v) : agrees15 u (w18 u) s18 ∧ Chamber.bounds (w18 u) b18 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s18,w18] <;> omega
  · intro f hf
    simp only [b18,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w18,Chamber.ev] <;> omega
def w19 (u : Counts) : Chamber.W := ⟨u 1,u 3,0,0,0⟩
def s19 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,-1,0,0,0⟩,⟨3,1,2,0,0,0⟩,⟨0,-1,0,0,0,0⟩⟩
def b19 : Chamber.Context := [⟨0,-1,0,0,0,0⟩,⟨0,0,-1,0,0,0⟩]
theorem fit19 {u v : Counts} (h : matched (⟨4,5,1,[false,true,false,false],6⟩,(5,6)) u v) : agrees15 u (w19 u) s19 ∧ Chamber.bounds (w19 u) b19 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s19,w19] <;> omega
  · intro f hf
    simp only [b19,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    all_goals simp [w19,Chamber.ev] <;> omega
def w20 (u : Counts) : Chamber.W := ⟨u 2,u 0,0,0,0⟩
def s20 : Six := ⟨⟨0,0,0,0,0,0⟩,⟨0,1,0,0,0,0⟩,⟨0,-1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨3,2,1,0,0,0⟩,⟨0,0,1,0,0,0⟩⟩
def b20 : Chamber.Context := [⟨0,-1,0,0,0,0⟩]
theorem fit20 {u v : Counts} (h : matched (⟨4,5,1,[false,false,true,false],5⟩,(5,6)) u v) : agrees15 u (w20 u) s20 ∧ Chamber.bounds (w20 u) b20 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s20,w20] <;> omega
  · intro f hf
    simp only [b20,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w20,Chamber.ev] <;> omega
def w21 (u : Counts) : Chamber.W := ⟨u 1,u 2,0,0,0⟩
def s21 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,-1,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨3,1,2,0,0,0⟩,⟨0,-1,0,0,0,0⟩⟩
def b21 : Chamber.Context := [⟨0,-1,0,0,0,0⟩,⟨0,0,-1,0,0,0⟩]
theorem fit21 {u v : Counts} (h : matched (⟨4,5,1,[false,false,true,false],6⟩,(5,6)) u v) : agrees15 u (w21 u) s21 ∧ Chamber.bounds (w21 u) b21 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s21,w21] <;> omega
  · intro f hf
    simp only [b21,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    all_goals simp [w21,Chamber.ev] <;> omega
def w22 (u : Counts) : Chamber.W := ⟨u 1,u 0,0,0,0⟩
def s22 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,-1,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨3,2,1,0,0,0⟩,⟨0,0,1,0,0,0⟩⟩
def b22 : Chamber.Context := [⟨0,-1,0,0,0,0⟩]
theorem fit22 {u v : Counts} (h : matched (⟨4,5,1,[false,false,false,true],5⟩,(5,6)) u v) : agrees15 u (w22 u) s22 ∧ Chamber.bounds (w22 u) b22 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s22,w22] <;> omega
  · intro f hf
    simp only [b22,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w22,Chamber.ev] <;> omega
def w23 (u : Counts) : Chamber.W := ⟨u 1,u 0,0,0,0⟩
def s23 : Six := ⟨⟨0,1,0,0,0,0⟩,⟨0,-1,-1,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0,0⟩,⟨3,2,1,0,0,0⟩,⟨0,0,1,0,0,0⟩⟩
def b23 : Chamber.Context := [⟨0,-1,-1,0,0,0⟩]
theorem fit23 {u v : Counts} (h : matched (⟨4,5,1,[false,false,false,true],6⟩,(5,6)) u v) : agrees15 u (w23 u) s23 ∧ Chamber.bounds (w23 u) b23 := by
  have h0 := matched_digit h 0
  have h1 := matched_digit h 1
  have h2 := matched_digit h 2
  have h3 := matched_digit h 3
  have h4 := matched_digit h 4
  have h5 := matched_digit h 5
  have h6 := matched_digit h 6
  have h7 := matched_digit h 7
  have h8 := matched_digit h 8
  have h9 := matched_digit h 9
  simp [masked,Fin.sum_univ_succ,previous,Layout.input,Layout.inputColumn,Layout.leftAt,Layout.output,outputColumn,hit,initial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor
  · simp [agrees15,Chamber.ev,s23,w23] <;> omega
  · intro f hf
    simp only [b23,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl
    all_goals simp [w23,Chamber.ev] <;> omega
end FiveCert.Gap15.Attach

namespace FiveCert.Chamber.Replay.Gap15Run00
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,1,0,0,0,0⟩
private def f1 : F := ⟨1,-1,0,0,0,0⟩
private def f2 : F := ⟨0,1,-1,-1,0,0⟩
private def f3 : F := ⟨-1,1,-1,-1,0,0⟩
private def f4 : F := ⟨1,0,0,0,0,0⟩
private def f5 : F := ⟨0,1,0,0,0,0⟩
private def f6 : F := ⟨1,0,1,1,0,0⟩
private def f7 : F := ⟨3,-1,2,2,0,0⟩
private def p8 : Plan := ⟨[((0,9),f4),((1,9),f5),((4,8),f6),((5,8),f2)],5,f7⟩
private def d9 : Dual := (1,[(3,1)])
private def d10 : Dual := (1,[(0,1)])
private def d11 : Dual := (1,[(2,1)])
private def d12 : Dual := (1,[(4,1)])
private def v13 : List Dual := [d9,d10,d11,d12,d12,d12,d12,d11,d9]
private def f14 : F := ⟨1,1,0,0,0,0⟩
private def f15 : F := ⟨-1,1,-2,-2,0,0⟩
private def p16 : Plan := ⟨[((1,9),f14),((2,9),f4),((4,8),f6),((5,6),f6)],6,f15⟩
private def d17 : Dual := (1,[(0,2),(2,1)])
private def d18 : Dual := (1,[(2,2)])
private def d19 : Dual := (1,[(0,2)])
private def v20 : List Dual := [d17,d10,d11,d10,d11,d18,d19]
private def f21 : F := ⟨0,1,1,1,0,0⟩
private def f22 : F := ⟨0,0,0,0,0,0⟩
private def p23 : Plan := ⟨[((0,8),f4),((1,8),f21),((2,8),f4),((2,7),f4),((4,5),f6)],5,f22⟩
private def v24 : List Dual := [d9,d17,d11]
private def p25 : Plan := ⟨[((0,8),f4),((2,8),f6),((2,7),f5),((3,6),f4),((4,5),f4)],5,f22⟩
private def d26 : Dual := (1,[(0,1),(2,1)])
private def v27 : List Dual := [d9,d26,d26]
private def d28 : Dual := (1,[(9,1)])
private def f29 : F := ⟨3,0,1,1,0,0⟩
private def p30 : Plan := ⟨[((0,9),f4),((1,9),f5),((4,8),f6)],5,f29⟩
private def d31 : Dual := (1,[(1,1)])
private def v32 : List Dual := [d9,d12,d12,d12,d12,d31,d10,d11,d9]
private def f33 : F := ⟨0,0,1,1,0,0⟩
private def f34 : F := ⟨2,-1,0,0,0,0⟩
private def f35 : F := ⟨-1,1,1,1,0,0⟩
private def f36 : F := ⟨1,0,-1,-1,0,0⟩
private def p37 : Plan := ⟨[((1,9),f14),((3,9),f4),((4,9),f33),((5,9),f34),((5,8),f35)],8,f36⟩
private def d38 : Dual := (1,[(0,1),(3,1)])
private def d39 : Dual := (1,[(0,1),(3,2)])
private def d40 : Dual := (1,[(1,1),(2,1)])
private def v41 : List Dual := [d38,d11,d39,d40]
private def f42 : F := ⟨2,-1,1,1,0,0⟩
private def p43 : Plan := ⟨[((1,8),f5),((2,8),f4),((2,6),f4),((3,6),f35),((4,5),f42)],5,f22⟩
private def v44 : List Dual := [d9,d39,d11,d40,d38]
private def f45 : F := ⟨1,-1,1,1,0,0⟩
private def p46 : Plan := ⟨[((0,8),f4),((1,8),f45),((3,7),f5),((3,6),f6),((4,5),f4)],5,f22⟩
private def v47 : List Dual := [d10,d9,d9,d11,d9,d11]
private def t0 : Tree := (.cut f3 (.step p8 v13 (.step p16 v20 (.step p23 v24 (.step p25 v27 (.endAt d28))))) (.step p30 v32 (.step p37 v41 (.step p43 v44 (.step p46 v47 (.endAt d28))))))
private def f48 : F := ⟨0,0,-1,0,0,0⟩
private def r49 : List F := [f2,f1,f0,f48]
private def f50 : F := ⟨0,0,1,0,0,0⟩
private def f51 : F := ⟨2,0,0,0,0,0⟩
private def r52 : List F := [f4,f5,f50,f48,f6,f29,f48,f50,f14,f51]
private def f53 : F := ⟨1,0,0,1,0,0⟩
private def f54 : F := ⟨1,0,1,0,0,0⟩
private def f55 : F := ⟨3,1,0,0,0,0⟩
private def f56 : F := ⟨2,0,0,1,0,0⟩
private def r57 : List F := [f22,f22,f53,f54,f55,f14,f50,f56,f22,f22]
private theorem s0 : Safe r49 r52 r57 4 := checks_sound t0 (by decide +kernel)
private def f58 : F := ⟨3,1,-1,-1,0,0⟩
private def f59 : F := ⟨2,1,-1,-1,0,0⟩
private def f60 : F := ⟨2,0,-1,-1,0,0⟩
private def f61 : F := ⟨-1,-1,1,1,0,0⟩
private def p62 : Plan := ⟨[((0,9),f4),((1,9),f33),((4,9),f14),((5,8),f14)],8,f61⟩
private def d63 : Dual := (2,[(3,1),(5,1)])
private def d64 : Dual := (1,[(3,1),(5,1)])
private def v65 : List Dual := [d63,d9,d10,d64]
private def f66 : F := ⟨0,-1,1,1,0,0⟩
private def p67 : Plan := ⟨[((1,9),f66),((1,8),f14),((2,6),f4),((3,6),f5),((4,5),f14)],5,f22⟩
private def d68 : Dual := (1,[(5,1)])
private def d69 : Dual := (1,[(0,1),(5,1)])
private def v70 : List Dual := [d9,d68,d9,d69]
private def f71 : F := ⟨-1,0,1,1,0,0⟩
private def p72 : Plan := ⟨[((0,8),f4),((1,8),f71),((2,8),f4),((2,7),f14),((3,6),f5),((4,5),f4)],5,f22⟩
private def v73 : List Dual := [d64,d68]
private def d74 : Dual := (1,[(18,1)])
private def f75 : F := ⟨-2,0,1,1,0,0⟩
private def p76 : Plan := ⟨[((0,9),f4),((1,9),f33),((4,9),f58),((4,8),f75),((5,8),f14)],8,f1⟩
private def v77 : List Dual := [d63,d31,d10,d12]
private def p78 : Plan := ⟨[((1,9),f34),((1,8),f35),((2,6),f4),((3,6),f5),((4,5),f14)],5,f22⟩
private def d79 : Dual := (2,[(3,1),(5,3)])
private def v80 : List Dual := [d12,d79,d68,d12,d68]
private def p81 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,8),f4),((2,7),f35),((3,6),f5),((4,5),f4)],5,f22⟩
private def v82 : List Dual := [d79,d68]
private def f83 : F := ⟨-2,-2,1,1,0,0⟩
private def p84 : Plan := ⟨[((0,9),f4),((1,9),f33),((4,8),f14),((5,8),f14)],8,f83⟩
private def d85 : Dual := (2,[(2,1),(4,1)])
private def v86 : List Dual := [d85,d38,d31,d10]
private def f87 : F := ⟨-1,-2,1,1,0,0⟩
private def f88 : F := ⟨2,2,0,0,0,0⟩
private def p89 : Plan := ⟨[((1,9),f87),((1,8),f88),((2,6),f4),((3,6),f5),((4,5),f14)],5,f22⟩
private def d90 : Dual := (1,[(1,1),(4,1)])
private def v91 : List Dual := [d38,d12,d38,d90]
private def f92 : F := ⟨-2,-1,1,1,0,0⟩
private def p93 : Plan := ⟨[((0,8),f4),((1,8),f92),((2,8),f4),((2,7),f88),((3,6),f5),((4,5),f4)],5,f22⟩
private def v94 : List Dual := [d10,d12]
private def t1 : Tree := (.cut f59 (.cut f60 (.step p62 v65 (.step p67 v70 (.step p72 v73 (.endAt d74)))) (.step p76 v77 (.step p78 v80 (.step p81 v82 (.endAt d74))))) (.step p84 v86 (.step p89 v91 (.step p93 v94 (.endAt d74)))))
private def r95 : List F := [f58,f61,f1,f0,f48]
private def f96 : F := ⟨4,1,0,0,0,0⟩
private def r97 : List F := [f4,f33,f22,f22,f14,f14,f22,f22,f33,f96]
private theorem s1 : Safe r95 r97 r57 3 := checks_sound t1 (by decide +kernel)
private def f98 : F := ⟨-3,-1,1,1,0,0⟩
private def p99 : Plan := ⟨[((0,9),f4),((1,9),f55),((1,8),f98),((4,8),f14),((5,8),f14)],8,f1⟩
private def v100 : List Dual := [d10,d11]
private def p101 : Plan := ⟨[((1,9),f34),((1,8),f88),((2,7),f98),((2,6),f4),((3,6),f5),((4,5),f14)],5,f22⟩
private def v102 : List Dual := [d11,d10,d9,d11,d9]
private def p103 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,8),f4),((2,7),f88),((3,6),f5),((4,5),f92)],5,f22⟩
private def d104 : Dual := (3,[(0,2),(1,1)])
private def v105 : List Dual := [d9,d104]
private def t2 : Tree := (.step p99 v100 (.step p101 v102 (.step p103 v105 (.endAt d74))))
private def f106 : F := ⟨-4,-1,1,1,0,0⟩
private def r107 : List F := [f106,f61,f1,f0,f48]
private theorem s2 : Safe r107 r97 r57 3 := checks_sound t2 (by decide +kernel)
private def r108 : List F := [f61,f1,f0,f48]
private theorem s3 : Safe r108 r97 r57 3 := safeCut f58 s1 s2
private def p109 : Plan := ⟨[((0,9),f4),((1,9),f5),((4,8),f14),((4,5),f66)],5,f55⟩
private def v110 : List Dual := [d11,d10,d9,d9,d9,d9,d31,d11]
private theorem s4 : Safe r108 r52 r57 4 := safeMove p109 v110 (by decide +kernel) s3
private def r111 : List F := [f1,f0,f48]
private theorem s5 : Safe r111 r52 r57 4 := safeCut f2 s0 s4
private def f112 : F := ⟨0,0,-1,-1,0,0⟩
private def f113 : F := ⟨2,0,2,2,0,0⟩
private def p114 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f0),((4,8),f6),((5,8),f36)],5,f113⟩
private def v115 : List Dual := [d11,d10,d12,d12,d12,d12]
private def f116 : F := ⟨2,-1,2,2,0,0⟩
private def f117 : F := ⟨1,0,2,2,0,0⟩
private def f118 : F := ⟨0,0,-2,-2,0,0⟩
private def p119 : Plan := ⟨[((1,9),f51),((2,9),f117),((2,8),f15),((4,7),f6),((5,6),f6)],6,f118⟩
private def d120 : Dual := (1,[(1,2),(3,1)])
private def d121 : Dual := (1,[(1,2)])
private def d122 : Dual := (1,[(1,1),(3,1)])
private def d123 : Dual := (1,[(0,1),(1,1)])
private def v124 : List Dual := [d120,d121,d31,d122,d123,d10,d120]
private def p125 : Plan := ⟨[((0,8),f4),((1,8),f6),((2,8),f4),((2,7),f117),((3,6),f2)],6,f22⟩
private def d126 : Dual := (1,[(2,1),(3,1)])
private def v127 : List Dual := [d126,d121]
private def p128 : Plan := ⟨[((2,8),f4),((2,7),f6),((2,6),f4),((3,6),f2),((4,5),f117)],5,f22⟩
private def v129 : List Dual := [d126]
private def f130 : F := ⟨-2,1,-2,-2,0,0⟩
private def p131 : Plan := ⟨[((1,9),f51),((2,9),f117),((2,8),f4),((2,7),f130),((4,7),f6),((5,6),f6)],6,f118⟩
private def v132 : List Dual := [d10,d121,d31,d31]
private def f133 : F := ⟨2,0,1,1,0,0⟩
private def p134 : Plan := ⟨[((0,8),f4),((1,8),f6),((2,8),f4),((2,7),f117),((3,6),f133),((4,5),f130)],5,f22⟩
private def v135 : List Dual := [d10,d121]
private def f136 : F := ⟨-4,1,-2,-2,0,0⟩
private def f137 : F := ⟨-3,1,-2,-2,0,0⟩
private def p138 : Plan := ⟨[((0,8),f4),((1,8),f137),((2,8),f4),((2,7),f6),((3,6),f29),((4,5),f117)],5,f22⟩
private def v139 : List Dual := [d10]
private def f140 : F := ⟨4,-1,3,3,0,0⟩
private def p141 : Plan := ⟨[((0,8),f4),((2,8),f130),((2,7),f140),((3,6),f29),((4,5),f117)],5,f22⟩
private def v142 : List Dual := [d31,d10,d31,d10,d31,d10]
private def t6 : Tree := (.step p114 v115 (.cut f116 (.step p119 v124 (.step p125 v127 (.step p128 v129 (.endAt d74)))) (.step p131 v132 (.step p134 v135 (.cut f136 (.step p138 v139 (.endAt d74)) (.step p141 v142 (.endAt d74)))))))
private def f143 : F := ⟨-2,1,0,0,0,0⟩
private def r144 : List F := [f112,f36,f143,f0,f48]
private theorem s6 : Safe r144 r52 r57 4 := checks_sound t6 (by decide +kernel)
private def f145 : F := ⟨3,-1,1,1,0,0⟩
private def p146 : Plan := ⟨[((1,9),f51),((2,9),f0),((3,9),f4),((4,9),f33),((5,8),f4),((5,7),f33)],7,f3⟩
private def d147 : Dual := (1,[(4,1),(5,1)])
private def d148 : Dual := (1,[(0,1),(4,1)])
private def v149 : List Dual := [d68,d9,d9,d147,d148,d68]
private def p150 : Plan := ⟨[((1,8),f51),((2,7),f35),((3,6),f51),((4,5),f33)],5,f22⟩
private def v151 : List Dual := [d68,d9,d147,d10]
private def p152 : Plan := ⟨[((0,8),f4),((2,7),f4),((3,7),f4),((3,6),f51),((4,5),f35)],5,f22⟩
private def v153 : List Dual := [d68,d9,d12,d9,d12]
private def f154 : F := ⟨-2,1,-1,-1,0,0⟩
private def p155 : Plan := ⟨[((1,9),f51),((2,9),f0),((3,9),f4),((4,8),f33),((5,7),f6)],7,f154⟩
private def v156 : List Dual := [d68,d9,d10,d12,d9,d31,d10]
private def p157 : Plan := ⟨[((1,8),f51),((2,7),f21),((3,6),f4),((4,5),f33)],5,f22⟩
private def d158 : Dual := (1,[(6,1)])
private def v159 : List Dual := [d158,d9,d10,d31]
private def p160 : Plan := ⟨[((0,8),f4),((2,7),f4),((3,7),f4),((3,6),f4),((4,5),f21)],5,f22⟩
private def v161 : List Dual := [d158,d9,d12,d9,d12]
private def p162 : Plan := ⟨[((1,9),f51),((2,9),f0),((3,8),f4),((4,7),f33),((5,7),f6)],7,f130⟩
private def v163 : List Dual := [d12,d11,d38,d31,d10]
private def p164 : Plan := ⟨[((1,8),f51),((2,7),f21),((3,6),f33),((4,5),f4)],5,f22⟩
private def v165 : List Dual := [d68,d11,d38,d40]
private def p166 : Plan := ⟨[((0,8),f4),((2,7),f4),((3,7),f4),((3,6),f33),((4,5),f21)],5,f22⟩
private def v167 : List Dual := [d11,d68]
private def t7 : Tree := (.cut f42 (.cut f45 (.step p146 v149 (.step p150 v151 (.step p152 v153 (.endAt d74)))) (.step p155 v156 (.step p157 v159 (.step p160 v161 (.endAt d74))))) (.step p162 v163 (.step p164 v165 (.step p166 v167 (.endAt d74)))))
private def r168 : List F := [f145,f71,f36,f143,f0,f48]
private def f169 : F := ⟨4,0,1,1,0,0⟩
private def r170 : List F := [f22,f51,f0,f4,f33,f6,f22,f0,f4,f169]
private theorem s7 : Safe r168 r170 r57 3 := checks_sound t7 (by decide +kernel)
private def f171 : F := ⟨4,-1,1,1,0,0⟩
private def f172 : F := ⟨-3,1,-1,-1,0,0⟩
private def p173 : Plan := ⟨[((1,9),f51),((2,9),f133),((2,8),f172),((3,7),f4),((4,7),f33),((5,7),f6)],7,f137⟩
private def v174 : List Dual := [d31,d11,d122,d10,d31]
private def f175 : F := ⟨3,0,2,2,0,0⟩
private def f176 : F := ⟨-3,1,0,0,0,0⟩
private def p177 : Plan := ⟨[((1,8),f51),((2,7),f175),((3,6),f176),((4,5),f4)],5,f22⟩
private def d178 : Dual := (3,[(1,2),(2,2),(4,1)])
private def v179 : List Dual := [d178,d122,d26]
private def p180 : Plan := ⟨[((0,8),f4),((2,7),f4),((3,7),f4),((3,6),f176),((4,5),f175)],5,f22⟩
private def v181 : List Dual := [d178]
private def f182 : F := ⟨-4,1,-1,-1,0,0⟩
private def p183 : Plan := ⟨[((1,9),f51),((2,9),f133),((2,8),f4),((2,7),f182),((3,7),f4),((4,7),f33),((5,7),f6)],7,f36⟩
private def v184 : List Dual := [d10,d11,d9]
private def p185 : Plan := ⟨[((1,8),f51),((2,7),f175),((3,6),f6),((4,5),f172)],5,f22⟩
private def v186 : List Dual := [d31,d9,d11]
private def p187 : Plan := ⟨[((0,8),f4),((1,8),f182),((2,7),f4),((3,7),f4),((3,6),f6),((4,5),f175)],5,f22⟩
private def t8 : Tree := (.cut f171 (.step p173 v174 (.step p177 v179 (.step p180 v181 (.endAt d74)))) (.step p183 v184 (.step p185 v186 (.step p187 v139 (.endAt d74)))))
private def r188 : List F := [f182,f71,f36,f143,f0,f48]
private theorem s8 : Safe r188 r170 r57 3 := checks_sound t8 (by decide +kernel)
private def r189 : List F := [f71,f36,f143,f0,f48]
private theorem s9 : Safe r189 r170 r57 3 := safeCut f145 s7 s8
private def p190 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f0),((4,8),f6)],5,f29⟩
private def v191 : List Dual := [d11,d12,d12,d12,d12,d31,d10]
private theorem s10 : Safe r189 r52 r57 4 := safeMove p190 v191 (by decide +kernel) s9
private def r192 : List F := [f36,f143,f0,f48]
private theorem s11 : Safe r192 r52 r57 4 := safeCut f112 s6 s10
private def f193 : F := ⟨4,0,-1,-1,0,0⟩
private def f194 : F := ⟨3,0,-1,-1,0,0⟩
private def f195 : F := ⟨5,-1,-1,-1,0,0⟩
private def f196 : F := ⟨4,-1,-1,-1,0,0⟩
private def f197 : F := ⟨-3,1,1,1,0,0⟩
private def f198 : F := ⟨3,-1,0,0,0,0⟩
private def p199 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,9),f0),((4,9),f195),((4,8),f197),((5,8),f198),((5,7),f0)],7,f22⟩
private def d200 : Dual := (2,[(4,1)])
private def v201 : List Dual := [d200,d68,d10,d147,d148,d68]
private def f202 : F := ⟨-3,2,0,0,0,0⟩
private def p203 : Plan := ⟨[((1,9),f4),((1,8),f33),((1,7),f4),((2,7),f202),((3,6),f198),((4,5),f51)],5,f22⟩
private def d204 : Dual := (1,[(5,2)])
private def v205 : List Dual := [d200,d204,d148]
private def f206 : F := ⟨4,-1,0,0,0,0⟩
private def p207 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,8),f4),((2,7),f33),((3,6),f206),((4,5),f202)],5,f22⟩
private def v208 : List Dual := [d200,d90,d204]
private def f209 : F := ⟨-3,0,1,1,0,0⟩
private def f210 : F := ⟨-5,1,1,1,0,0⟩
private def p211 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,9),f0),((4,8),f51),((5,8),f75),((5,7),f193)],7,f210⟩
private def d212 : Dual := (2,[(5,1)])
private def v213 : List Dual := [d212,d158,d10,d9,d31,d11,d31]
private def f214 : F := ⟨-4,1,1,1,0,0⟩
private def f215 : F := ⟨6,-1,-1,-1,0,0⟩
private def p216 : Plan := ⟨[((1,9),f214),((1,8),f33),((1,7),f215),((2,7),f59),((3,6),f75),((4,5),f51)],5,f22⟩
private def d217 : Dual := (1,[(3,1),(6,1)])
private def v218 : List Dual := [d31,d212,d11,d217,d10,d31,d11]
private def p219 : Plan := ⟨[((0,8),f4),((1,8),f214),((2,8),f4),((2,7),f33),((3,6),f206),((4,5),f59)],5,f22⟩
private def d220 : Dual := (1,[(2,1),(5,1)])
private def v221 : List Dual := [d31,d212,d220,d217]
private def p222 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,9),f0),((4,8),f51),((5,7),f51)],7,f176⟩
private def v223 : List Dual := [d212,d158,d123,d68,d10,d11,d31]
private def p224 : Plan := ⟨[((1,9),f143),((1,8),f33),((1,7),f206),((2,7),f5),((4,5),f51)],5,f22⟩
private def d225 : Dual := (1,[(7,1)])
private def v226 : List Dual := [d123,d212,d220,d225,d123,d220]
private def p227 : Plan := ⟨[((0,8),f4),((1,8),f143),((2,8),f4),((2,7),f33),((3,6),f206),((4,5),f5)],5,f22⟩
private def v228 : List Dual := [d123,d212,d220,d225]
private def t12 : Tree := (.cut f196 (.step p199 v201 (.step p203 v205 (.step p207 v208 (.endAt d74)))) (.cut f209 (.step p211 v213 (.step p216 v218 (.step p219 v221 (.endAt d74)))) (.step p222 v223 (.step p224 v226 (.step p227 v228 (.endAt d74))))))
private def r229 : List F := [f195,f194,f193,f75,f143,f0,f48]
private def f230 : F := ⟨5,0,0,0,0,0⟩
private def r231 : List F := [f4,f33,f0,f22,f51,f51,f22,f0,f33,f230]
private theorem s12 : Safe r229 r231 r57 3 := checks_sound t12 (by decide +kernel)
private def f232 : F := ⟨5,-1,0,0,0,0⟩
private def p233 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,9),f193),((2,8),f210),((4,8),f51),((5,7),f51)],7,f176⟩
private def d234 : Dual := (2,[(6,1)])
private def d235 : Dual := (1,[(3,1),(4,1)])
private def v236 : List Dual := [d234,d12,d9,d235,d10,d235]
private def f237 : F := ⟨5,0,-1,-1,0,0⟩
private def p238 : Plan := ⟨[((1,9),f143),((1,8),f33),((1,7),f206),((2,7),f237),((3,6),f210),((4,5),f51)],5,f22⟩
private def v239 : List Dual := [d235,d234,d10,d68,d9,d235,d10]
private def p240 : Plan := ⟨[((0,8),f4),((1,8),f143),((2,8),f4),((2,7),f33),((3,6),f71),((4,5),f237)],5,f22⟩
private def v241 : List Dual := [d235,d234,d158,d68]
private def p242 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,9),f193),((2,8),f210),((4,8),f232),((4,7),f176),((5,7),f51)],7,f22⟩
private def v243 : List Dual := [d234,d12,d9,d31,d10]
private def f244 : F := ⟨-8,2,1,1,0,0⟩
private def p245 : Plan := ⟨[((1,9),f4),((1,8),f33),((1,7),f4),((2,7),f237),((3,6),f244),((4,5),f232)],5,f22⟩
private def d246 : Dual := (1,[(3,2),(4,1)])
private def v247 : List Dual := [d234,d68,d246,d31]
private def f248 : F := ⟨-7,2,1,1,0,0⟩
private def p249 : Plan := ⟨[((0,8),f4),((2,8),f232),((2,7),f214),((3,6),f248),((4,5),f237)],5,f22⟩
private def d250 : Dual := (2,[(3,1),(6,1),(7,1)])
private def d251 : Dual := (1,[(3,1),(7,1)])
private def v252 : List Dual := [d31,d250,d251,d68,d31,d10,d31,d10]
private def f253 : F := ⟨-5,1,0,0,0,0⟩
private def p254 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,9),f193),((2,8),f210),((4,7),f51),((5,7),f51)],7,f253⟩
private def v255 : List Dual := [d212,d9,d11,d10,d31,d10]
private def f256 : F := ⟨-4,1,0,0,0,0⟩
private def f257 : F := ⟨6,-1,0,0,0,0⟩
private def p258 : Plan := ⟨[((1,9),f256),((1,8),f33),((1,7),f257),((2,7),f237),((3,6),f197)],6,f22⟩
private def d259 : Dual := (1,[(5,1),(6,1)])
private def v260 : List Dual := [d10,d212,d31,d12,d259,d10,d31]
private def p261 : Plan := ⟨[((2,8),f256),((2,7),f33),((2,6),f257),((3,6),f133),((4,5),f237)],5,f22⟩
private def v262 : List Dual := [d10,d212,d31,d12,d10,d31,d10,d31]
private def t13 : Tree := (.cut f206 (.cut f198 (.step p233 v236 (.step p238 v239 (.step p240 v241 (.endAt d74)))) (.step p242 v243 (.step p245 v247 (.step p249 v252 (.endAt d74))))) (.step p254 v255 (.step p258 v260 (.step p261 v262 (.endAt d74)))))
private def f263 : F := ⟨-6,1,1,1,0,0⟩
private def r264 : List F := [f232,f263,f194,f193,f75,f143,f0,f48]
private theorem s13 : Safe r264 r231 r57 3 := checks_sound t13 (by decide +kernel)
private def p265 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,9),f193),((2,8),f33),((2,7),f253),((4,7),f51),((5,7),f51)],7,f22⟩
private def v266 : List Dual := [d200,d11,d200,d10]
private def p267 : Plan := ⟨[((1,9),f4),((1,8),f33),((1,7),f4),((2,7),f237),((3,6),f133),((4,5),f253)],5,f22⟩
private def v268 : List Dual := [d200,d9,d10]
private def f269 : F := ⟨-7,1,0,0,0,0⟩
private def f270 : F := ⟨-6,1,0,0,0,0⟩
private def p271 : Plan := ⟨[((0,8),f4),((1,8),f270),((2,8),f4),((2,7),f33),((3,6),f29),((4,5),f237)],5,f22⟩
private def v272 : List Dual := [d10,d212,d12]
private def f273 : F := ⟨6,-1,1,1,0,0⟩
private def p274 : Plan := ⟨[((0,8),f4),((2,8),f253),((2,7),f273),((3,6),f29),((4,5),f237)],5,f22⟩
private def d275 : Dual := (2,[(0,2),(5,1)])
private def v276 : List Dual := [d31,d275,d12,d31,d10,d31,d10]
private def t14 : Tree := (.step p265 v266 (.step p267 v268 (.cut f269 (.step p271 v272 (.endAt d74)) (.step p274 v276 (.endAt d74)))))
private def r277 : List F := [f270,f263,f194,f193,f75,f143,f0,f48]
private theorem s14 : Safe r277 r231 r57 3 := checks_sound t14 (by decide +kernel)
private def r278 : List F := [f263,f194,f193,f75,f143,f0,f48]
private theorem s15 : Safe r278 r231 r57 3 := safeCut f232 s13 s14
private def r279 : List F := [f194,f193,f75,f143,f0,f48]
private theorem s16 : Safe r279 r231 r57 3 := safeCut f195 s12 s15
private def f280 : F := ⟨-4,0,1,1,0,0⟩
private def p281 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,8),f0),((4,8),f51),((5,8),f61),((5,7),f58)],7,f280⟩
private def d282 : Dual := (1,[(5,1),(7,1)])
private def v283 : List Dual := [d234,d225,d10,d282,d12,d68,d12]
private def p284 : Plan := ⟨[((1,9),f209),((1,8),f33),((1,7),f237),((3,6),f75),((4,5),f51)],5,f22⟩
private def d285 : Dual := (2,[(4,1),(6,1)])
private def v286 : List Dual := [d12,d234,d68,d285,d282,d10,d225,d69]
private def f287 : F := ⟨3,0,0,0,0,0⟩
private def p288 : Plan := ⟨[((0,8),f4),((1,8),f209),((2,8),f4),((2,7),f33),((3,6),f287)],6,f22⟩
private def v289 : List Dual := [d12,d234]
private def d290 : Dual := (2,[(12,1),(29,1)])
private def p291 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,8),f0),((4,8),f51),((5,7),f51)],7,f176⟩
private def v292 : List Dual := [d234,d225,d148,d31,d10,d68,d12]
private def p293 : Plan := ⟨[((1,9),f143),((1,8),f33),((1,7),f206),((2,7),f4),((3,6),f0),((4,5),f51)],5,f22⟩
private def d294 : Dual := (1,[(1,1),(5,1)])
private def v295 : List Dual := [d148,d234,d294,d225,d148,d294]
private def p296 : Plan := ⟨[((0,8),f4),((1,8),f143),((2,8),f4),((2,7),f33),((3,6),f287),((4,5),f4)],5,f22⟩
private def v297 : List Dual := [d148,d234]
private def f298 : F := ⟨1,1,-1,-1,0,0⟩
private def p299 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,8),f0),((4,8),f45),((4,7),f298),((5,7),f51)],7,f280⟩
private def v300 : List Dual := [d212,d158,d31,d10,d9,d12,d9]
private def f301 : F := ⟨0,2,-1,-1,0,0⟩
private def p302 : Plan := ⟨[((1,9),f209),((1,8),f33),((1,7),f237),((2,7),f4),((3,6),f301),((4,5),f45)],5,f22⟩
private def d303 : Dual := (2,[(0,1),(4,1),(6,3)])
private def v304 : List Dual := [d9,d212,d12,d303,d31,d9,d12]
private def f305 : F := ⟨-3,-1,2,2,0,0⟩
private def f306 : F := ⟨4,1,-1,-1,0,0⟩
private def f307 : F := ⟨5,2,-2,-2,0,0⟩
private def p308 : Plan := ⟨[((0,8),f4),((2,8),f305),((2,7),f306),((3,6),f307),((4,5),f4)],5,f22⟩
private def d309 : Dual := (1,[(4,1),(7,1)])
private def d310 : Dual := (1,[(4,2),(6,2)])
private def v311 : List Dual := [d122,d309,d310,d122,d148,d122,d148]
private def t17 : Tree := (.cut f61 (.cut f92 (.step p281 v283 (.step p284 v286 (.step p288 v289 (.endAt d290)))) (.step p291 v292 (.step p293 v295 (.step p296 v297 (.endAt d74))))) (.step p299 v300 (.step p302 v304 (.step p308 v311 (.endAt d74)))))
private def r312 : List F := [f66,f45,f280,f193,f75,f143,f0,f48]
private theorem s17 : Safe r312 r231 r57 3 := checks_sound t17 (by decide +kernel)
private def p313 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,8),f0),((4,7),f51),((5,7),f51)],7,f253⟩
private def v314 : List Dual := [d200,d68,d26,d31,d10,d9,d11]
private def p315 : Plan := ⟨[((1,9),f256),((1,8),f33),((1,7),f257),((2,7),f4),((3,6),f14)],6,f22⟩
private def v316 : List Dual := [d26,d200,d122,d26,d122]
private def f317 : F := ⟨6,0,0,0,0,0⟩
private def p318 : Plan := ⟨[((2,8),f256),((2,7),f33),((2,6),f257),((3,6),f317),((4,5),f4)],5,f22⟩
private def v319 : List Dual := [d26,d200,d122,d26,d122,d26,d122]
private def t18 : Tree := (.step p313 v314 (.step p315 v316 (.step p318 v319 (.endAt d11))))
private def r320 : List F := [f3,f45,f280,f193,f75,f143,f0,f48]
private theorem s18 : Safe r320 r231 r57 3 := checks_sound t18 (by decide +kernel)
private def r321 : List F := [f45,f280,f193,f75,f143,f0,f48]
private theorem s19 : Safe r321 r231 r57 3 := safeCut f66 s17 s18
private def p322 : Plan := ⟨[((0,9),f4),((1,9),f33),((2,8),f33),((2,7),f3),((4,7),f51),((5,7),f51)],7,f280⟩
private def d323 : Dual := (2,[(3,1)])
private def v324 : List Dual := [d323,d323,d10,d31,d11,d31]
private def p325 : Plan := ⟨[((1,9),f209),((1,8),f33),((1,7),f237),((2,7),f4),((3,6),f133),((4,5),f3)],5,f22⟩
private def v326 : List Dual := [d31,d323,d11,d10,d31,d11]
private def f327 : F := ⟨7,0,0,0,0,0⟩
private def p328 : Plan := ⟨[((0,8),f4),((1,8),f270),((2,8),f4),((2,7),f33),((3,6),f327),((4,5),f4)],5,f22⟩
private def v329 : List Dual := [d10,d200]
private def p330 : Plan := ⟨[((0,8),f4),((2,8),f253),((2,7),f273),((3,6),f327),((4,5),f4)],5,f22⟩
private def d331 : Dual := (2,[(0,2),(4,1)])
private def v332 : List Dual := [d40,d331,d40,d10,d40,d10]
private def t20 : Tree := (.step p322 v324 (.step p325 v326 (.cut f269 (.step p328 v329 (.endAt d74)) (.step p330 v332 (.endAt d74)))))
private def r333 : List F := [f154,f280,f193,f75,f143,f0,f48]
private theorem s20 : Safe r333 r231 r57 3 := checks_sound t20 (by decide +kernel)
private def r334 : List F := [f280,f193,f75,f143,f0,f48]
private theorem s21 : Safe r334 r231 r57 3 := safeCut f45 s19 s20
private def r335 : List F := [f193,f75,f143,f0,f48]
private theorem s22 : Safe r335 r231 r57 3 := safeCut f194 s16 s21
private def f336 : F := ⟨4,0,0,0,0,0⟩
private def p337 : Plan := ⟨[((0,9),f4),((1,9),f336),((1,8),f280),((2,8),f0),((4,8),f51),((5,8),f198),((5,7),f0)],7,f22⟩
private def v338 : List Dual := [d12,d158,d10,d158]
private def p339 : Plan := ⟨[((1,9),f4),((1,8),f336),((1,7),f4),((2,7),f263),((3,6),f51),((4,5),f51)],5,f22⟩
private def d340 : Dual := (1,[(4,1),(6,1)])
private def v341 : List Dual := [d340]
private def p342 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,8),f4),((2,7),f336),((3,6),f287),((4,5),f263)],5,f22⟩
private def p343 : Plan := ⟨[((0,9),f4),((1,9),f336),((1,8),f280),((2,8),f0),((4,8),f51),((5,7),f51)],7,f176⟩
private def v344 : List Dual := [d12,d158,d10,d31,d10]
private def p345 : Plan := ⟨[((1,9),f143),((1,8),f336),((1,7),f206),((2,7),f209),((3,6),f0),((4,5),f51)],5,f22⟩
private def d346 : Dual := (3,[(4,2),(5,1)])
private def v347 : List Dual := [d10,d31,d346,d158,d10,d31]
private def p348 : Plan := ⟨[((0,8),f4),((1,8),f143),((2,8),f4),((2,7),f336),((3,6),f287),((4,5),f209)],5,f22⟩
private def v349 : List Dual := [d10,d346]
private def p350 : Plan := ⟨[((0,9),f4),((1,9),f336),((1,8),f280),((2,8),f0),((4,8),f232),((4,7),f176),((5,7),f51)],7,f22⟩
private def v351 : List Dual := [d9,d68,d31,d10]
private def f352 : F := ⟨-4,2,0,0,0,0⟩
private def p353 : Plan := ⟨[((1,9),f4),((1,8),f336),((1,7),f4),((2,7),f209),((3,6),f352),((4,5),f232)],5,f22⟩
private def d354 : Dual := (3,[(3,2),(4,1)])
private def d355 : Dual := (2,[(0,1),(5,3)])
private def v356 : List Dual := [d354,d355,d31]
private def p357 : Plan := ⟨[((0,8),f4),((2,8),f232),((2,7),f5),((3,6),f202),((4,5),f209)],5,f22⟩
private def v358 : List Dual := [d31,d158,d204,d354,d31,d10,d31,d10]
private def t23 : Tree := (.cut f198 (.cut f34 (.step p337 v338 (.step p339 v341 (.step p342 v341 (.endAt d74)))) (.step p343 v344 (.step p345 v347 (.step p348 v349 (.endAt d74))))) (.step p350 v351 (.step p353 v356 (.step p357 v358 (.endAt d28)))))
private def f359 : F := ⟨-5,0,1,1,0,0⟩
private def r360 : List F := [f206,f232,f359,f75,f143,f0,f48]
private theorem s23 : Safe r360 r231 r57 3 := checks_sound t23 (by decide +kernel)
private def p361 : Plan := ⟨[((0,9),f4),((1,9),f336),((1,8),f280),((2,8),f0),((4,7),f51),((5,7),f51)],7,f253⟩
private def v362 : List Dual := [d11,d12,d10,d31,d10]
private def p363 : Plan := ⟨[((1,9),f256),((1,8),f336),((1,7),f257),((2,7),f209),((3,6),f14)],6,f22⟩
private def d364 : Dual := (3,[(2,2),(3,1)])
private def v365 : List Dual := [d10,d31,d364,d10,d31]
private def p366 : Plan := ⟨[((2,8),f256),((2,7),f336),((2,6),f257),((3,6),f317),((4,5),f209)],5,f22⟩
private def v367 : List Dual := [d10,d31,d364,d10,d31,d10,d31]
private def t24 : Tree := (.step p361 v362 (.step p363 v365 (.step p366 v367 (.endAt d74))))
private def r368 : List F := [f253,f232,f359,f75,f143,f0,f48]
private theorem s24 : Safe r368 r231 r57 3 := checks_sound t24 (by decide +kernel)
private def r369 : List F := [f232,f359,f75,f143,f0,f48]
private theorem s25 : Safe r369 r231 r57 3 := safeCut f206 s23 s24
private def p370 : Plan := ⟨[((0,9),f4),((1,9),f336),((1,8),f280),((2,8),f336),((2,7),f253),((4,7),f51),((5,7),f51)],7,f22⟩
private def v371 : List Dual := [d31,d10]
private def p372 : Plan := ⟨[((1,9),f4),((1,8),f336),((1,7),f4),((2,7),f209),((3,6),f317),((4,5),f253)],5,f22⟩
private def d373 : Dual := (3,[(1,2),(2,1)])
private def v374 : List Dual := [d373,d10]
private def p375 : Plan := ⟨[((0,8),f4),((1,8),f270),((2,8),f4),((2,7),f336),((3,6),f327),((4,5),f209)],5,f22⟩
private def v376 : List Dual := [d10,d364]
private def f377 : F := ⟨10,-1,0,0,0,0⟩
private def p378 : Plan := ⟨[((0,8),f4),((2,8),f253),((2,7),f377),((3,6),f327),((4,5),f209)],5,f22⟩
private def v379 : List Dual := [d31,d10,d364,d31,d10,d31,d10]
private def t26 : Tree := (.step p370 v371 (.step p372 v374 (.cut f269 (.step p375 v376 (.endAt d74)) (.step p378 v379 (.endAt d74)))))
private def r380 : List F := [f270,f359,f75,f143,f0,f48]
private theorem s26 : Safe r380 r231 r57 3 := checks_sound t26 (by decide +kernel)
private def r381 : List F := [f359,f75,f143,f0,f48]
private theorem s27 : Safe r381 r231 r57 3 := safeCut f232 s25 s26
private def r382 : List F := [f75,f143,f0,f48]
private theorem s28 : Safe r382 r231 r57 3 := safeCut f193 s22 s27
private def p383 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f0),((4,8),f51),((4,5),f71)],5,f336⟩
private def v384 : List Dual := [d31,d10,d9,d9,d9,d9]
private theorem s29 : Safe r382 r52 r57 4 := safeMove p383 v384 (by decide +kernel) s28
private def r385 : List F := [f143,f0,f48]
private theorem s30 : Safe r385 r52 r57 4 := safeCut f36 s11 s29
private def r386 : List F := [f0,f48]
private theorem s31 : Safe r386 r52 r57 4 := safeCut f1 s5 s30
private def p387 : Plan := ⟨[((0,9),f4),((4,9),f6),((5,8),f14)],5,f42⟩
private def v388 : List Dual := [d31,d31,d11,d11,d11,d11,d10]
private def p389 : Plan := ⟨[((1,9),f4),((2,9),f4),((4,9),f6),((5,6),f6)],6,f2⟩
private def v390 : List Dual := [d10,d31,d31]
private def p391 : Plan := ⟨[((0,8),f4),((2,8),f6),((2,7),f36),((4,5),f6)],5,f22⟩
private def v392 : List Dual := [d10,d10,d10,d10,d31]
private def p393 : Plan := ⟨[((0,8),f4),((2,8),f4),((3,6),f6),((4,5),f36)],5,f22⟩
private def v394 : List Dual := [d10,d10,d10]
private def t32 : Tree := (.step p387 v388 (.step p389 v390 (.step p391 v392 (.step p393 v394 (.endAt d74)))))
private def f395 : F := ⟨0,-1,0,0,0,0⟩
private def r396 : List F := [f112,f395,f48]
private theorem s32 : Safe r396 r52 r57 4 := checks_sound t32 (by decide +kernel)
private def p397 : Plan := ⟨[((0,9),f4),((4,9),f4),((4,8),f33)],5,f29⟩
private def v398 : List Dual := [d31,d11,d9,d9,d9,d9,d10,d40]
private def p399 : Plan := ⟨[((1,9),f4),((3,9),f4),((4,9),f33),((5,9),f6)],9,f36⟩
private def v400 : List Dual := [d31,d26]
private def f401 : F := ⟨0,0,2,2,0,0⟩
private def p402 : Plan := ⟨[((2,8),f4),((3,6),f4),((3,5),f4),((4,5),f401)],5,f22⟩
private def v403 : List Dual := [d31,d26,d31]
private def f404 : F := ⟨-1,0,2,2,0,0⟩
private def p405 : Plan := ⟨[((0,8),f4),((1,8),f404),((2,7),f4),((3,6),f4),((4,6),f4)],6,f22⟩
private def v406 : List Dual := [d121]
private def t33 : Tree := (.step p397 v398 (.step p399 v400 (.step p402 v403 (.step p405 v406 (.endAt d11)))))
private def r407 : List F := [f298,f71,f395,f48]
private theorem s33 : Safe r407 r52 r57 4 := checks_sound t33 (by decide +kernel)
private def f408 : F := ⟨5,2,-1,-1,0,0⟩
private def f409 : F := ⟨4,2,-1,-1,0,0⟩
private def f410 : F := ⟨2,1,0,0,0,0⟩
private def p411 : Plan := ⟨[((0,9),f4),((1,9),f61),((4,9),f410),((5,9),f58),((5,8),f71)],8,f395⟩
private def v412 : List Dual := [d12,d10,d12,d158]
private def p413 : Plan := ⟨[((1,9),f1),((1,8),f71),((2,6),f4),((4,5),f408)],5,f22⟩
private def d414 : Dual := (1,[(0,1),(6,1)])
private def v415 : List Dual := [d158,d12,d11,d12,d414,d12,d414,d158]
private def p416 : Plan := ⟨[((0,8),f4),((1,8),f306),((2,8),f4),((2,7),f71),((4,5),f4)],5,f22⟩
private def v417 : List Dual := [d31,d12]
private def f418 : F := ⟨-3,-2,1,1,0,0⟩
private def p419 : Plan := ⟨[((0,9),f4),((1,9),f61),((4,9),f410),((5,8),f410)],8,f418⟩
private def v420 : List Dual := [d12,d414,d31,d10]
private def p421 : Plan := ⟨[((1,9),f83),((1,8),f410),((2,6),f4),((3,6),f14),((4,5),f410)],5,f22⟩
private def v422 : List Dual := [d414,d414,d31]
private def p423 : Plan := ⟨[((0,8),f4),((1,8),f92),((2,8),f4),((2,7),f410),((3,6),f14),((4,5),f4)],5,f22⟩
private def d424 : Dual := (1,[(8,1)])
private def p425 : Plan := ⟨[((0,9),f4),((1,9),f61),((4,9),f408),((4,8),f98),((5,8),f410)],8,f395⟩
private def v426 : List Dual := [d9,d31,d10,d68]
private def p427 : Plan := ⟨[((1,9),f1),((1,8),f71),((2,6),f4),((3,6),f14),((4,5),f410)],5,f22⟩
private def v428 : List Dual := [d68,d9,d68]
private def p429 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,8),f4),((2,7),f71),((3,6),f14),((4,5),f4)],5,f22⟩
private def v430 : List Dual := [d9]
private def t34 : Tree := (.cut f58 (.cut f59 (.step p411 v412 (.step p413 v415 (.step p416 v417 (.endAt d74)))) (.step p419 v420 (.step p421 v422 (.step p423 v139 (.endAt d424))))) (.step p425 v426 (.step p427 v428 (.step p429 v430 (.endAt d74)))))
private def r431 : List F := [f409,f408,f92,f71,f395,f48]
private def f432 : F := ⟨5,1,0,0,0,0⟩
private def r433 : List F := [f4,f61,f22,f22,f410,f410,f22,f22,f61,f432]
private theorem s34 : Safe r431 r433 r57 3 := checks_sound t34 (by decide +kernel)
private def f434 : F := ⟨-5,-3,1,1,0,0⟩
private def p435 : Plan := ⟨[((0,9),f4),((1,9),f61),((4,8),f410),((5,8),f410)],8,f434⟩
private def v436 : List Dual := [d11,d148,d31,d10]
private def f437 : F := ⟨-4,-3,1,1,0,0⟩
private def f438 : F := ⟨4,2,0,0,0,0⟩
private def p439 : Plan := ⟨[((1,9),f437),((1,8),f438),((2,6),f4),((3,6),f14),((4,5),f410)],5,f22⟩
private def v440 : List Dual := [d148,d148,d31]
private def f441 : F := ⟨-4,-2,1,1,0,0⟩
private def p442 : Plan := ⟨[((0,8),f4),((1,8),f441),((2,8),f4),((2,7),f438),((3,6),f14),((4,5),f4)],5,f22⟩
private def t35 : Tree := (.step p435 v436 (.step p439 v440 (.step p442 v139 (.endAt d74))))
private def f443 : F := ⟨-5,-2,1,1,0,0⟩
private def r444 : List F := [f443,f408,f92,f71,f395,f48]
private theorem s35 : Safe r444 r433 r57 3 := checks_sound t35 (by decide +kernel)
private def r445 : List F := [f408,f92,f71,f395,f48]
private theorem s36 : Safe r445 r433 r57 3 := safeCut f409 s34 s35
private def p446 : Plan := ⟨[((0,9),f4),((1,9),f96),((1,8),f443),((4,8),f410),((5,8),f410)],8,f395⟩
private def v447 : List Dual := [d10,d9]
private def p448 : Plan := ⟨[((1,9),f1),((1,8),f438),((2,7),f443),((2,6),f4),((3,6),f14),((4,5),f410)],5,f22⟩
private def v449 : List Dual := [d9,d10,d9]
private def p450 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,8),f4),((2,7),f438),((3,6),f14),((4,5),f441)],5,f22⟩
private def d451 : Dual := (4,[(0,3),(1,1),(3,1)])
private def v452 : List Dual := [d451]
private def t37 : Tree := (.step p446 v447 (.step p448 v449 (.step p450 v452 (.endAt d74))))
private def f453 : F := ⟨-6,-2,1,1,0,0⟩
private def r454 : List F := [f453,f92,f71,f395,f48]
private theorem s37 : Safe r454 r433 r57 3 := checks_sound t37 (by decide +kernel)
private def r455 : List F := [f92,f71,f395,f48]
private theorem s38 : Safe r455 r433 r57 3 := safeCut f408 s36 s37
private def p456 : Plan := ⟨[((0,9),f4),((4,9),f4),((4,8),f14),((4,5),f61)],5,f96⟩
private def v457 : List Dual := [d10,d11,d9,d9,d9,d9]
private theorem s39 : Safe r455 r52 r57 4 := safeMove p456 v457 (by decide +kernel) s38
private def r458 : List F := [f71,f395,f48]
private theorem s40 : Safe r458 r52 r57 4 := safeCut f298 s33 s39
private def r459 : List F := [f395,f48]
private theorem s41 : Safe r459 r52 r57 4 := safeCut f112 s32 s40
private def r460 : List F := [f48]
theorem closed : Safe r460 r52 r57 4 := safeCut f0 s31 s41
end FiveCert.Chamber.Replay.Gap15Run00

namespace FiveCert.Chamber.Replay.Gap15Run01Part0
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,0,1,0,0,0⟩
private def f1 : F := ⟨1,1,-1,0,0,0⟩
private def f2 : F := ⟨0,1,-1,0,0,0⟩
private def f3 : F := ⟨0,1,-1,-1,0,0⟩
private def f4 : F := ⟨1,0,0,0,0,0⟩
private def f5 : F := ⟨0,1,0,0,0,0⟩
private def f6 : F := ⟨0,0,1,0,0,0⟩
private def f7 : F := ⟨1,0,0,1,0,0⟩
private def f8 : F := ⟨3,0,-1,1,0,0⟩
private def p9 : Plan := ⟨[((0,9),f4),((1,9),f5),((3,8),f6),((4,8),f7),((5,6),f6)],5,f8⟩
private def d10 : Dual := (1,[(5,1)])
private def d11 : Dual := (1,[(3,1)])
private def d12 : Dual := (1,[(2,1),(4,1)])
private def d13 : Dual := (1,[(0,1)])
private def d14 : Dual := (1,[(3,1),(4,1)])
private def d15 : Dual := (1,[(4,1)])
private def v16 : List Dual := [d10,d11,d11,d12,d13,d14,d15,d10]
private def f17 : F := ⟨0,1,1,0,0,0⟩
private def f18 : F := ⟨1,0,1,1,0,0⟩
private def p19 : Plan := ⟨[((0,9),f4),((1,9),f17),((4,8),f18)],5,f18⟩
private def d20 : Dual := (1,[(0,1),(3,1)])
private def d21 : Dual := (1,[(1,2),(4,3)])
private def d22 : Dual := (1,[(0,1),(3,3)])
private def v23 : List Dual := [d10,d20,d15,d21,d22]
private def f24 : F := ⟨1,1,1,0,0,0⟩
private def f25 : F := ⟨0,0,1,1,0,0⟩
private def p26 : Plan := ⟨[((1,9),f24),((3,8),f4),((4,8),f25)],5,f18⟩
private def v27 : List Dual := [d11,d20,d15,d15,d20]
private def p28 : Plan := ⟨[((1,9),f17),((2,8),f4),((3,8),f4),((4,8),f25)],5,f18⟩
private def v29 : List Dual := [d10,d11,d20,d15,d15,d20]
private def d30 : Dual := (1,[(6,1),(16,1),(25,1)])
private def t0 : Tree := (.step p9 v16 (.step p19 v23 (.step p26 v27 (.step p28 v29 (.endAt d30)))))
private def f31 : F := ⟨1,-1,0,0,0,0⟩
private def f32 : F := ⟨-1,1,0,0,0,0⟩
private def r33 : List F := [f3,f2,f1,f0,f31,f32]
private def f34 : F := ⟨0,0,0,0,0,0⟩
private def f35 : F := ⟨3,0,0,1,0,0⟩
private def f36 : F := ⟨1,1,0,0,0,0⟩
private def f37 : F := ⟨2,0,0,0,0,0⟩
private def r38 : List F := [f4,f5,f34,f6,f7,f35,f6,f34,f36,f37]
private def f39 : F := ⟨1,0,1,0,0,0⟩
private def f40 : F := ⟨3,1,0,0,0,0⟩
private def f41 : F := ⟨2,0,0,1,0,0⟩
private def r42 : List F := [f34,f34,f7,f39,f40,f36,f6,f41,f34,f34]
private theorem s0 : Safe r33 r38 r42 4 := checks_sound t0 (by decide +kernel)
private def f43 : F := ⟨0,1,0,-1,0,0⟩
private def f44 : F := ⟨0,-1,1,1,0,0⟩
private def p45 : Plan := ⟨[((0,9),f4),((1,9),f5),((3,8),f6),((4,8),f1),((4,6),f44)],5,f35⟩
private def d46 : Dual := (1,[(6,1)])
private def d47 : Dual := (1,[(2,1)])
private def d48 : Dual := (1,[(1,1)])
private def d49 : Dual := (1,[(1,1),(2,1),(5,1)])
private def v50 : List Dual := [d46,d15,d47,d48,d13,d49,d10,d46]
private def f51 : F := ⟨2,1,0,0,0,0⟩
private def f52 : F := ⟨-1,-1,1,1,0,0⟩
private def p53 : Plan := ⟨[((1,9),f51),((4,9),f36),((5,8),f5),((5,7),f4)],7,f52⟩
private def d54 : Dual := (1,[(0,1),(2,1),(5,1)])
private def d55 : Dual := (1,[(1,1),(2,1),(5,2)])
private def d56 : Dual := (1,[(0,1),(6,1)])
private def v57 : List Dual := [d46,d48,d48,d54,d55,d56]
private def p58 : Plan := ⟨[((1,8),f51),((2,7),f4),((3,6),f5),((4,5),f36)],5,f34⟩
private def v59 : List Dual := [d46,d48,d54]
private def p60 : Plan := ⟨[((0,8),f4),((1,8),f5),((2,7),f36),((3,7),f4),((3,6),f5),((4,5),f4)],5,f34⟩
private def v61 : List Dual := [d46,d46]
private def d62 : Dual := (1,[(8,1)])
private def t1 : Tree := (.step p45 v50 (.step p53 v57 (.step p58 v59 (.step p60 v61 (.endAt d62)))))
private def r63 : List F := [f43,f52,f2,f1,f0,f31,f32]
private theorem s1 : Safe r63 r38 r42 4 := checks_sound t1 (by decide +kernel)
private def f64 : F := ⟨3,1,0,-1,0,0⟩
private def f65 : F := ⟨2,1,0,-1,0,0⟩
private def f66 : F := ⟨2,1,-1,-1,0,0⟩
private def f67 : F := ⟨0,0,0,1,0,0⟩
private def f68 : F := ⟨3,1,-1,-1,0,0⟩
private def f69 : F := ⟨-2,0,1,1,0,0⟩
private def f70 : F := ⟨2,0,-1,0,0,0⟩
private def f71 : F := ⟨-1,1,1,0,0,0⟩
private def p72 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f6),((4,9),f68),((4,8),f69),((5,8),f70),((5,7),f71)],7,f31⟩
private def d73 : Dual := (1,[(4,1),(5,1)])
private def d74 : Dual := (1,[(7,1)])
private def d75 : Dual := (1,[(3,1),(7,1),(9,1)])
private def d76 : Dual := (1,[(5,1),(8,1)])
private def d77 : Dual := (1,[(7,1),(9,1)])
private def v78 : List Dual := [d73,d74,d13,d75,d76,d77,d62]
private def f79 : F := ⟨2,-1,0,0,0,0⟩
private def f80 : F := ⟨-2,1,2,0,0,0⟩
private def p81 : Plan := ⟨[((1,9),f79),((1,8),f67),((1,7),f5),((2,7),f80),((3,6),f70),((4,5),f36)],5,f34⟩
private def d82 : Dual := (1,[(9,1)])
private def d83 : Dual := (1,[(7,2),(9,1)])
private def v84 : List Dual := [d62,d73,d82,d83,d76,d62,d82]
private def f85 : F := ⟨2,1,-1,0,0,0⟩
private def p86 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,8),f4),((2,7),f67),((3,6),f85),((4,5),f80)],5,f34⟩
private def v87 : List Dual := [d73,d46,d83]
private def d88 : Dual := (1,[(18,1)])
private def f89 : F := ⟨-1,-1,0,1,0,0⟩
private def f90 : F := ⟨2,2,0,-1,0,0⟩
private def f91 : F := ⟨-2,-2,1,1,0,0⟩
private def p92 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f6),((4,8),f36),((5,8),f89),((5,7),f90)],7,f91⟩
private def d93 : Dual := (1,[(0,1),(5,1),(8,1)])
private def d94 : Dual := (1,[(1,1),(9,1)])
private def d95 : Dual := (1,[(0,1),(8,1)])
private def d96 : Dual := (1,[(1,1),(5,1),(8,1)])
private def v97 : List Dual := [d73,d74,d93,d94,d95,d96,d13]
private def f98 : F := ⟨-1,-2,1,1,0,0⟩
private def f99 : F := ⟨3,2,-1,-1,0,0⟩
private def f100 : F := ⟨1,2,1,-1,0,0⟩
private def p101 : Plan := ⟨[((1,9),f98),((1,8),f67),((1,7),f99),((2,7),f100),((3,6),f89),((4,5),f36)],5,f34⟩
private def d102 : Dual := (1,[(1,1),(5,1)])
private def d103 : Dual := (1,[(1,1),(7,1),(9,1)])
private def v104 : List Dual := [d95,d73,d102,d103,d93,d95,d102]
private def f105 : F := ⟨-2,-1,1,1,0,0⟩
private def p106 : Plan := ⟨[((0,8),f4),((1,8),f105),((2,8),f4),((2,7),f67),((3,6),f85),((4,5),f100)],5,f34⟩
private def v107 : List Dual := [d13,d73,d46,d103]
private def f108 : F := ⟨-1,-1,-1,1,0,0⟩
private def f109 : F := ⟨2,2,1,-1,0,0⟩
private def f110 : F := ⟨-2,-2,0,1,0,0⟩
private def p111 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,8),f6),((4,8),f36),((5,8),f108),((5,7),f109)],7,f110⟩
private def d112 : Dual := (1,[(0,1),(4,1),(7,1)])
private def d113 : Dual := (1,[(1,1),(6,1),(8,1)])
private def d114 : Dual := (1,[(0,1),(7,1)])
private def v115 : List Dual := [d14,d46,d112,d113,d114,d48,d13]
private def f116 : F := ⟨-1,-2,0,1,0,0⟩
private def f117 : F := ⟨3,2,0,-1,0,0⟩
private def p118 : Plan := ⟨[((1,9),f116),((1,8),f67),((1,7),f117),((3,6),f89),((4,5),f36)],5,f34⟩
private def d119 : Dual := (1,[(1,1),(8,1)])
private def d120 : Dual := (2,[(0,1),(2,1)])
private def d121 : Dual := (1,[(0,1),(4,1),(7,2)])
private def d122 : Dual := (1,[(4,1),(7,1)])
private def v123 : List Dual := [d114,d14,d119,d120,d113,d121,d46,d122]
private def f124 : F := ⟨-2,-1,0,1,0,0⟩
private def p125 : Plan := ⟨[((0,8),f4),((1,8),f124),((2,8),f4),((2,7),f67),((3,6),f51)],6,f34⟩
private def v126 : List Dual := [d13,d14]
private def d127 : Dual := (2,[(15,1),(28,1)])
private def t2 : Tree := (.cut f65 (.cut f66 (.step p72 v78 (.step p81 v84 (.step p86 v87 (.endAt d88)))) (.step p92 v97 (.step p101 v104 (.step p106 v107 (.endAt d88))))) (.step p111 v115 (.step p118 v123 (.step p125 v126 (.endAt d127)))))
private def r128 : List F := [f64,f89,f52,f2,f1,f0,f31,f32]
private def f129 : F := ⟨4,1,0,0,0,0⟩
private def r130 : List F := [f4,f67,f6,f34,f36,f36,f34,f6,f67,f129]
private theorem s2 : Safe r128 r130 r42 3 := checks_sound t2 (by decide +kernel)
private def f131 : F := ⟨-3,-1,0,1,0,0⟩
private def p132 : Plan := ⟨[((0,9),f4),((1,9),f40),((1,8),f131),((2,8),f6),((4,8),f36),((5,8),f70),((5,7),f71)],7,f31⟩
private def d133 : Dual := (1,[(3,1),(6,1)])
private def d134 : Dual := (1,[(5,1),(7,1)])
private def v135 : List Dual := [d13,d10,d133,d134,d46]
private def f136 : F := ⟨-5,0,1,1,0,0⟩
private def p137 : Plan := ⟨[((1,9),f79),((1,8),f40),((1,7),f5),((2,7),f136),((3,6),f37),((4,5),f36)],5,f34⟩
private def d138 : Dual := (1,[(0,1),(5,1),(7,1)])
private def v139 : List Dual := [d46,d74,d138,d46,d74]
private def p140 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,8),f4),((2,7),f40),((3,6),f51),((4,5),f136)],5,f34⟩
private def v141 : List Dual := [d138]
private def t3 : Tree := (.step p132 v135 (.step p137 v139 (.step p140 v141 (.endAt d88))))
private def f142 : F := ⟨-4,-1,0,1,0,0⟩
private def r143 : List F := [f142,f89,f52,f2,f1,f0,f31,f32]
private theorem s3 : Safe r143 r130 r42 3 := checks_sound t3 (by decide +kernel)
private def r144 : List F := [f89,f52,f2,f1,f0,f31,f32]
private theorem s4 : Safe r144 r130 r42 3 := safeCut f64 s2 s3
private def f145 : F := ⟨0,-1,0,1,0,0⟩
private def p146 : Plan := ⟨[((0,9),f4),((1,9),f5),((3,8),f6),((4,8),f1),((4,6),f6),((4,5),f145)],5,f40⟩
private def v147 : List Dual := [d46,d15,d47,d15,d13,d10,d46]
private theorem s5 : Safe r144 r38 r42 4 := safeMove p146 v147 (by decide +kernel) s4
private def r148 : List F := [f52,f2,f1,f0,f31,f32]
private theorem s6 : Safe r148 r38 r42 4 := safeCut f43 s1 s5
private def r149 : List F := [f2,f1,f0,f31,f32]
private theorem s7 : Safe r149 r38 r42 4 := safeCut f3 s0 s6
private def f150 : F := ⟨-1,0,1,-1,0,0⟩
private def f151 : F := ⟨-2,0,1,-1,0,0⟩
private def f152 : F := ⟨4,0,-1,2,0,0⟩
private def p153 : Plan := ⟨[((0,9),f4),((1,9),f5),((3,8),f6),((4,6),f7),((5,6),f150)],5,f152⟩
private def d154 : Dual := (1,[(3,1),(5,1)])
private def v155 : List Dual := [d46,d15,d13,d154,d11,d47,d10,d46]
private def f156 : F := ⟨-1,1,1,-1,0,0⟩
private def f157 : F := ⟨-2,1,1,-2,0,0⟩
private def f158 : F := ⟨2,-1,0,2,0,0⟩
private def p159 : Plan := ⟨[((0,9),f4),((1,9),f156),((2,8),f7),((4,8),f157),((4,7),f158)],5,f6⟩
private def d160 : Dual := (1,[(1,1),(6,1)])
private def d161 : Dual := (1,[(0,2),(3,1)])
private def d162 : Dual := (1,[(3,2),(5,3)])
private def d163 : Dual := (1,[(0,3),(3,1)])
private def v164 : List Dual := [d160,d161,d10,d20,d10,d162,d163]
private def f165 : F := ⟨0,1,1,-1,0,0⟩
private def f166 : F := ⟨2,-1,0,3,0,0⟩
private def f167 : F := ⟨7,-3,-2,7,0,0⟩
private def p168 : Plan := ⟨[((1,9),f165),((2,8),f4),((3,8),f166),((4,6),f157),((5,6),f157)],6,f167⟩
private def d169 : Dual := (1,[(3,2),(5,5)])
private def d170 : Dual := (1,[(0,4),(3,3),(5,1)])
private def d171 : Dual := (1,[(3,1),(5,3)])
private def v172 : List Dual := [d48,d10,d161,d161,d169,d170,d171,d10,d20]
private def f173 : F := ⟨-4,2,2,-3,0,0⟩
private def p174 : Plan := ⟨[((0,8),f4),((1,8),f173),((2,8),f4),((2,7),f157),((3,6),f4),((4,5),f166)],5,f34⟩
private def d175 : Dual := (1,[(0,2),(1,1),(3,1),(6,1)])
private def d176 : Dual := (1,[(0,7),(3,5),(5,2)])
private def v177 : List Dual := [d175,d161,d10,d169,d176]
private def p178 : Plan := ⟨[((0,9),f4),((1,9),f5),((3,8),f6),((4,6),f7)],5,f35⟩
private def v179 : List Dual := [d46,d15,d48,d13,d11,d47,d10,d46]
private def f180 : F := ⟨-2,1,1,0,0,0⟩
private def f181 : F := ⟨1,0,-1,1,0,0⟩
private def p182 : Plan := ⟨[((1,9),f51),((2,9),f67),((4,9),f79),((4,8),f180),((5,7),f6)],7,f181⟩
private def d183 : Dual := (1,[(0,1),(2,1),(6,1)])
private def d184 : Dual := (1,[(2,1),(6,2)])
private def d185 : Dual := (1,[(2,1),(6,1)])
private def v186 : List Dual := [d183,d10,d184,d15,d13,d154,d185]
private def p187 : Plan := ⟨[((1,8),f51),((2,7),f25),((4,5),f6)],5,f34⟩
private def v188 : List Dual := [d15,d15,d13,d48]
private def p189 : Plan := ⟨[((0,8),f4),((1,8),f0),((2,7),f36),((3,7),f4),((4,5),f25)],5,f34⟩
private def v190 : List Dual := [d185,d15]
private def t8 : Tree := (.cut f151 (.step p153 v155 (.step p159 v164 (.step p168 v172 (.step p174 v177 (.endAt d88))))) (.step p178 v179 (.step p182 v186 (.step p187 v188 (.step p189 v190 (.endAt d62))))))
private def f191 : F := ⟨-1,-1,1,0,0,0⟩
private def r192 : List F := [f150,f191,f1,f0,f31,f32]
private theorem s8 : Safe r192 r38 r42 4 := checks_sound t8 (by decide +kernel)
private def f193 : F := ⟨1,-1,2,-1,0,0⟩
private def f194 : F := ⟨0,-1,2,-1,0,0⟩
private def f195 : F := ⟨1,-1,1,-1,0,0⟩
private def f196 : F := ⟨1,1,-1,1,0,0⟩
private def p197 : Plan := ⟨[((0,9),f4),((1,9),f196),((2,9),f6),((4,8),f6),((5,7),f6)],7,f34⟩
private def d198 : Dual := (2,[(3,1),(5,1),(8,1)])
private def d199 : Dual := (1,[(0,1),(4,1),(8,1)])
private def d200 : Dual := (1,[(3,1),(8,1)])
private def v201 : List Dual := [d198,d46,d46,d46,d154,d199,d13,d200]
private def f202 : F := ⟨-1,0,2,0,0,0⟩
private def p203 : Plan := ⟨[((1,9),f4),((1,8),f196),((1,7),f4),((2,7),f202),((4,5),f6)],5,f34⟩
private def d204 : Dual := (1,[(6,2)])
private def v205 : List Dual := [d198,d204,d46]
private def p206 : Plan := ⟨[((0,8),f4),((1,8),f0),((2,8),f4),((2,7),f196),((3,6),f4),((4,5),f202)],5,f34⟩
private def d207 : Dual := (1,[(4,1),(8,1)])
private def v208 : List Dual := [d207,d198,d204]
private def f209 : F := ⟨-1,1,-1,1,0,0⟩
private def p210 : Plan := ⟨[((0,9),f4),((1,9),f196),((2,9),f193),((2,8),f209),((4,8),f6),((5,7),f6)],7,f34⟩
private def v211 : List Dual := [d198,d48,d13,d46,d46,d134,d207]
private def f212 : F := ⟨0,-1,3,-1,0,0⟩
private def p213 : Plan := ⟨[((1,9),f4),((1,8),f196),((1,7),f4),((2,7),f212),((3,6),f209),((4,5),f6)],5,f34⟩
private def d214 : Dual := (1,[(2,1),(4,1),(8,1)])
private def v215 : List Dual := [d198,d214,d13,d46]
private def f216 : F := ⟨0,1,-1,1,0,0⟩
private def p217 : Plan := ⟨[((0,8),f4),((1,8),f0),((2,8),f4),((2,7),f196),((3,6),f216),((4,5),f212)],5,f34⟩
private def v218 : List Dual := [d207,d198,d200,d214]
private def p219 : Plan := ⟨[((0,9),f4),((1,9),f196),((2,8),f6),((4,8),f6),((5,7),f6)],7,f34⟩
private def d220 : Dual := (2,[(2,1),(4,1),(7,1)])
private def d221 : Dual := (1,[(0,1),(4,1),(6,1)])
private def d222 : Dual := (1,[(1,1),(3,1),(7,1)])
private def v223 : List Dual := [d220,d10,d10,d10,d221,d222,d48,d13]
private def p224 : Plan := ⟨[((1,9),f4),((1,8),f196),((1,7),f4),((2,7),f0),((3,6),f6),((4,5),f6)],5,f34⟩
private def d225 : Dual := (1,[(3,1),(7,1)])
private def v226 : List Dual := [d220,d225,d10,d10]
private def p227 : Plan := ⟨[((0,8),f4),((1,8),f0),((2,8),f4),((2,7),f196),((3,6),f39),((4,5),f0)],5,f34⟩
private def v228 : List Dual := [d225,d220,d225]
private def d229 : Dual := (1,[(12,1)])
private def t9 : Tree := (.cut f194 (.cut f195 (.step p197 v201 (.step p203 v205 (.step p206 v208 (.endAt d88)))) (.step p210 v211 (.step p213 v215 (.step p217 v218 (.endAt d88))))) (.step p219 v223 (.step p224 v226 (.step p227 v228 (.endAt d229)))))
private def f230 : F := ⟨0,0,-1,1,0,0⟩
private def r231 : List F := [f193,f230,f191,f1,f0,f31,f32]
private def f232 : F := ⟨3,0,1,0,0,0⟩
private def r233 : List F := [f4,f196,f6,f34,f6,f6,f34,f6,f196,f232]
private theorem s9 : Safe r231 r233 r42 3 := checks_sound t9 (by decide +kernel)
private def f234 : F := ⟨2,0,1,0,0,0⟩
private def f235 : F := ⟨-1,1,-2,1,0,0⟩
private def p236 : Plan := ⟨[((0,9),f4),((1,9),f234),((1,8),f235),((2,8),f6),((4,8),f6),((5,7),f6)],7,f34⟩
private def v237 : List Dual := [d13,d15,d15,d15,d154,d185]
private def f238 : F := ⟨-2,1,-1,1,0,0⟩
private def p239 : Plan := ⟨[((1,9),f4),((1,8),f234),((1,7),f4),((2,7),f238),((3,6),f6),((4,5),f6)],5,f34⟩
private def d240 : Dual := (3,[(0,2),(1,1),(2,2),(6,3)])
private def v241 : List Dual := [d240,d15,d15]
private def p242 : Plan := ⟨[((0,8),f4),((1,8),f0),((2,8),f4),((2,7),f234),((3,6),f39),((4,5),f238)],5,f34⟩
private def v243 : List Dual := [d185,d240]
private def t10 : Tree := (.step p236 v237 (.step p239 v241 (.step p242 v243 (.endAt d229))))
private def f244 : F := ⟨-2,1,-2,1,0,0⟩
private def r245 : List F := [f244,f230,f191,f1,f0,f31,f32]
private theorem s10 : Safe r245 r233 r42 3 := checks_sound t10 (by decide +kernel)
private def r246 : List F := [f230,f191,f1,f0,f31,f32]
private theorem s11 : Safe r246 r233 r42 3 := safeCut f193 s9 s10
private def p247 : Plan := ⟨[((0,9),f4),((1,9),f5),((3,8),f6),((4,6),f6),((4,5),f181)],5,f234⟩
private def v248 : List Dual := [d10,d11,d11,d13,d47,d48,d15,d10]
private theorem s12 : Safe r246 r38 r42 4 := safeMove p247 v248 (by decide +kernel) s11
private def r249 : List F := [f191,f1,f0,f31,f32]
private theorem s13 : Safe r249 r38 r42 4 := safeCut f150 s8 s12
private def r250 : List F := [f1,f0,f31,f32]
private theorem s14 : Safe r250 r38 r42 4 := safeCut f2 s7 s13
private def f251 : F := ⟨-1,1,0,-1,0,0⟩
private def f252 : F := ⟨0,3,-1,-2,0,0⟩
private def f253 : F := ⟨0,2,0,-1,0,0⟩
private def p254 : Plan := ⟨[((0,9),f4),((1,9),f253),((2,8),f7),((3,8),f191),((4,7),f7),((4,6),f43)],5,f36⟩
private def d255 : Dual := (1,[(0,1),(5,1)])
private def d256 : Dual := (1,[(3,1),(5,2)])
private def d257 : Dual := (1,[(5,3)])
private def d258 : Dual := (1,[(1,3)])
private def v259 : List Dual := [d185,d11,d48,d154,d255,d13,d256,d257,d258]
private def f260 : F := ⟨4,2,-2,2,0,0⟩
private def p261 : Plan := ⟨[((1,9),f51),((1,8),f43),((3,8),f5),((3,7),f158),((4,6),f191),((5,6),f191)],6,f260⟩
private def d262 : Dual := (1,[(0,2),(5,4)])
private def d263 : Dual := (1,[(1,3),(5,1)])
private def d264 : Dual := (1,[(5,2)])
private def v265 : List Dual := [d48,d46,d10,d11,d11,d262,d48,d10,d263,d264]
private def f266 : F := ⟨2,0,0,2,0,0⟩
private def p267 : Plan := ⟨[((0,8),f4),((1,8),f0),((2,8),f4),((2,7),f150),((4,5),f266)],5,f34⟩
private def d268 : Dual := (2,[(3,1),(4,1),(6,1)])
private def d269 : Dual := (1,[(2,1),(3,1)])
private def d270 : Dual := (1,[(1,2),(3,2),(5,2)])
private def v271 : List Dual := [d268,d269,d262,d270]
private def t15 : Tree := (.step p254 v259 (.step p261 v265 (.step p267 v271 (.endAt d88))))
private def f272 : F := ⟨-2,-1,1,0,0,0⟩
private def r273 : List F := [f252,f251,f43,f272,f0,f31,f32]
private def f274 : F := ⟨4,-1,0,2,0,0⟩
private def r275 : List F := [f4,f253,f7,f191,f36,f36,f191,f7,f253,f274]
private theorem s15 : Safe r273 r275 r42 3 := checks_sound t15 (by decide +kernel)
private def f276 : F := ⟨1,3,-1,-1,0,0⟩
private def f277 : F := ⟨-1,2,0,-2,0,0⟩
private def f278 : F := ⟨0,-3,1,2,0,0⟩
private def p279 : Plan := ⟨[((0,9),f4),((1,9),f253),((2,8),f7),((3,8),f277),((3,7),f278),((4,6),f36)],5,f36⟩
private def d280 : Dual := (1,[(2,2)])
private def d281 : Dual := (1,[(1,1),(2,2),(6,1)])
private def d282 : Dual := (1,[(1,1),(2,1),(6,1)])
private def d283 : Dual := (1,[(6,3)])
private def d284 : Dual := (1,[(2,3)])
private def v285 : List Dual := [d225,d280,d48,d281,d56,d13,d282,d283,d284]
private def p286 : Plan := ⟨[((1,9),f51),((1,8),f43),((2,8),f5),((3,7),f7),((4,7),f43),((4,6),f98)],5,f191⟩
private def d287 : Dual := (1,[(1,1),(2,1)])
private def d288 : Dual := (2,[(4,1),(5,1),(6,1)])
private def v289 : List Dual := [d47,d74,d47,d287,d288,d56,d281]
private def f290 : F := ⟨3,2,-1,0,0,0⟩
private def f291 : F := ⟨-2,2,0,-3,0,0⟩
private def p292 : Plan := ⟨[((1,9),f191),((1,8),f290),((2,8),f191),((3,7),f253),((4,6),f7),((5,6),f7)],6,f291⟩
private def d293 : Dual := (1,[(2,3),(6,1)])
private def v294 : List Dual := [d15,d56,d15,d225,d293,d282,d13]
private def f295 : F := ⟨-1,-3,1,1,0,0⟩
private def p296 : Plan := ⟨[((0,9),f4),((1,9),f253),((2,8),f7),((3,8),f277),((3,7),f7),((3,6),f295),((4,6),f36)],5,f36⟩
private def v297 : List Dual := [d225,d280,d13,d47,d46,d283,d284]
private def f298 : F := ⟨1,4,-1,-2,0,0⟩
private def p299 : Plan := ⟨[((1,9),f51),((1,8),f43),((2,8),f5),((3,7),f278),((4,6),f253)],5,f253⟩
private def d300 : Dual := (1,[(1,1),(7,2)])
private def d301 : Dual := (1,[(1,1),(7,1)])
private def v302 : List Dual := [d11,d62,d47,d207,d15,d300,d20,d13,d301]
private def f303 : F := ⟨2,-1,0,1,0,0⟩
private def f304 : F := ⟨0,-4,1,3,0,0⟩
private def p305 : Plan := ⟨[((1,9),f253),((1,8),f303),((2,8),f253),((2,7),f43),((3,7),f5),((4,7),f43),((4,6),f304)],5,f278⟩
private def d306 : Dual := (1,[(5,1),(7,2)])
private def v307 : List Dual := [d207,d74,d207,d11,d62,d11,d301,d306,d20,d300]
private def d308 : Dual := (2,[(2,1),(9,1),(28,1)])
private def f309 : F := ⟨-1,-4,1,2,0,0⟩
private def p310 : Plan := ⟨[((1,9),f51),((1,8),f43),((2,8),f5),((3,7),f36),((3,6),f309),((4,6),f253)],5,f253⟩
private def v311 : List Dual := [d11,d62,d13,d207,d15,d74,d11]
private def f312 : F := ⟨1,5,-1,-3,0,0⟩
private def f313 : F := ⟨-1,-3,1,2,0,0⟩
private def p314 : Plan := ⟨[((1,9),f253),((1,8),f303),((2,8),f253),((2,7),f43),((3,7),f313),((4,6),f36)],5,f36⟩
private def d315 : Dual := (1,[(5,1),(9,1)])
private def v316 : List Dual := [d315,d62,d315,d15,d47,d48,d95,d13,d119]
private def d317 : Dual := (2,[(2,1),(24,1),(29,1)])
private def f318 : F := ⟨-1,-5,1,3,0,0⟩
private def p319 : Plan := ⟨[((1,9),f253),((1,8),f303),((2,8),f253),((2,7),f43),((3,7),f253),((3,6),f318),((4,6),f36)],5,f36⟩
private def v320 : List Dual := [d315,d62,d315,d15,d315,d13,d15,d62]
private def t16 : Tree := (.cut f276 (.step p279 v285 (.step p286 v289 (.step p292 v294 (.endAt d88)))) (.step p296 v297 (.cut f298 (.step p299 v302 (.step p305 v307 (.endAt d308))) (.step p310 v311 (.cut f312 (.step p314 v316 (.endAt d317)) (.step p319 v320 (.endAt d317)))))))
private def r321 : List F := [f313,f251,f43,f272,f0,f31,f32]
private theorem s16 : Safe r321 r275 r42 3 := checks_sound t16 (by decide +kernel)
private def r322 : List F := [f251,f43,f272,f0,f31,f32]
private theorem s17 : Safe r322 r275 r42 3 := safeCut f252 s15 s16
private def f323 : F := ⟨3,-1,0,2,0,0⟩
private def p324 : Plan := ⟨[((0,9),f4),((1,9),f5),((3,8),f36),((3,6),f191),((4,6),f7),((5,6),f43)],5,f323⟩
private def v325 : List Dual := [d10,d47,d13,d15,d15,d10]
private theorem s18 : Safe r322 r38 r42 4 := safeMove p324 v325 (by decide +kernel) s17
private def f326 : F := ⟨3,0,-1,0,0,0⟩
private def f327 : F := ⟨1,1,0,-1,0,0⟩
private def p328 : Plan := ⟨[((1,9),f51),((2,9),f67),((3,9),f191),((4,8),f5),((4,7),f4),((5,7),f67),((5,6),f327)],6,f91⟩
private def d329 : Dual := (1,[(1,1),(3,1)])
private def v330 : List Dual := [d160,d11,d46,d160,d47,d329,d13,d133]
private def f331 : F := ⟨1,2,0,-1,0,0⟩
private def f332 : F := ⟨0,0,0,2,0,0⟩
private def f333 : F := ⟨0,-1,1,0,0,0⟩
private def p334 : Plan := ⟨[((0,8),f4),((1,8),f331),((2,8),f4),((2,7),f332),((3,6),f333),((4,5),f5)],5,f34⟩
private def d335 : Dual := (2,[(3,1),(4,1),(5,1)])
private def v336 : List Dual := [d47,d160,d335,d46,d329,d183]
private def f337 : F := ⟨1,-1,1,0,0,0⟩
private def p338 : Plan := ⟨[((0,8),f4),((2,8),f5),((2,7),f65),((3,6),f337),((4,5),f332)],5,f34⟩
private def v339 : List Dual := [d46,d47,d73,d160,d46,d10,d46,d10]
private def t19 : Tree := (.step p328 v330 (.step p334 v336 (.step p338 v339 (.endAt d46))))
private def r340 : List F := [f326,f145,f43,f272,f0,f31,f32]
private def f341 : F := ⟨4,0,0,1,0,0⟩
private def r342 : List F := [f34,f51,f67,f191,f36,f36,f191,f7,f5,f341]
private theorem s19 : Safe r340 r342 r42 3 := checks_sound t19 (by decide +kernel)
private def f343 : F := ⟨3,1,-1,0,0,0⟩
private def f344 : F := ⟨-3,0,1,0,0,0⟩
private def f345 : F := ⟨-2,-2,1,0,0,0⟩
private def p346 : Plan := ⟨[((1,9),f51),((2,9),f67),((3,9),f79),((3,8),f344),((4,7),f36),((5,6),f36)],6,f345⟩
private def d347 : Dual := (1,[(2,1),(7,1)])
private def d348 : Dual := (1,[(1,1),(6,2)])
private def v349 : List Dual := [d347,d46,d48,d348,d47,d11,d13,d160]
private def f350 : F := ⟨1,2,0,0,0,0⟩
private def f351 : F := ⟨3,0,0,0,0,0⟩
private def p352 : Plan := ⟨[((0,8),f4),((1,8),f350),((2,8),f4),((2,7),f67),((3,6),f351),((4,5),f344)],5,f34⟩
private def v353 : List Dual := [d347,d48,d348,d114]
private def f354 : F := ⟨5,2,-1,0,0,0⟩
private def f355 : F := ⟨4,0,0,0,0,0⟩
private def p356 : Plan := ⟨[((0,8),f4),((2,8),f344),((2,7),f354),((3,6),f355),((4,5),f67)],5,f34⟩
private def v357 : List Dual := [d48,d13,d347,d48,d56,d48,d56]
private def t20 : Tree := (.step p346 v349 (.step p352 v353 (.step p356 v357 (.endAt d46))))
private def f358 : F := ⟨-4,0,1,0,0,0⟩
private def r359 : List F := [f343,f358,f145,f43,f272,f0,f31,f32]
private theorem s20 : Safe r359 r342 r42 3 := checks_sound t20 (by decide +kernel)
private def f360 : F := ⟨4,1,-1,1,0,0⟩
private def f361 : F := ⟨3,1,-1,1,0,0⟩
private def f362 : F := ⟨-3,-1,1,0,0,0⟩
private def f363 : F := ⟨-3,0,1,-1,0,0⟩
private def f364 : F := ⟨1,-2,0,1,0,0⟩
private def p365 : Plan := ⟨[((1,9),f51),((2,9),f67),((3,9),f79),((3,8),f5),((3,7),f362),((4,7),f360),((4,6),f363),((5,6),f36)],6,f364⟩
private def d366 : Dual := (1,[(4,1),(9,1)])
private def d367 : Dual := (1,[(2,1),(5,1)])
private def v368 : List Dual := [d366,d62,d82,d47,d13,d367,d207]
private def f369 : F := ⟨6,0,-1,1,0,0⟩
private def p370 : Plan := ⟨[((0,8),f4),((1,8),f350),((2,8),f4),((2,7),f344),((3,6),f369),((4,5),f344)],5,f34⟩
private def v371 : List Dual := [d11,d119,d11,d207,d315]
private def f372 : F := ⟨7,0,-1,1,0,0⟩
private def p373 : Plan := ⟨[((0,8),f4),((1,8),f358),((2,8),f4),((2,7),f350),((3,6),f372),((4,5),f344)],5,f34⟩
private def d374 : Dual := (1,[(2,1),(9,1)])
private def v375 : List Dual := [d374,d119,d11]
private def f376 : F := ⟨-3,-3,1,0,0,0⟩
private def p377 : Plan := ⟨[((1,9),f51),((2,9),f67),((3,9),f79),((3,8),f5),((3,7),f362),((4,6),f36),((5,6),f36)],6,f376⟩
private def v378 : List Dual := [d366,d62,d82,d47,d199,d48,d13]
private def f379 : F := ⟨1,1,0,1,0,0⟩
private def p380 : Plan := ⟨[((0,8),f4),((1,8),f350),((2,8),f4),((2,7),f379),((3,6),f79),((4,5),f344)],5,f34⟩
private def d381 : Dual := (1,[(1,1),(5,1),(9,1)])
private def v382 : List Dual := [d62,d11,d199,d381]
private def f383 : F := ⟨3,-1,0,0,0,0⟩
private def p384 : Plan := ⟨[((0,8),f4),((1,8),f358),((2,8),f4),((2,7),f350),((3,6),f383),((4,5),f379)],5,f34⟩
private def v385 : List Dual := [d374,d62]
private def f386 : F := ⟨-4,-1,1,-1,0,0⟩
private def p387 : Plan := ⟨[((1,9),f51),((2,9),f67),((3,9),f79),((3,8),f5),((3,7),f7),((3,6),f386),((4,6),f36),((5,6),f36)],6,f364⟩
private def v388 : List Dual := [d200,d74,d62,d13,d225]
private def f389 : F := ⟨-2,-2,1,-1,0,0⟩
private def p390 : Plan := ⟨[((0,8),f4),((1,8),f350),((2,8),f4),((2,7),f379),((3,6),f389),((4,5),f379)],5,f34⟩
private def d391 : Dual := (2,[(0,1),(1,1),(4,1),(7,3)])
private def v392 : List Dual := [d391,d225,d207]
private def f393 : F := ⟨0,1,0,1,0,0⟩
private def f394 : F := ⟨-1,-2,1,-1,0,0⟩
private def p395 : Plan := ⟨[((0,8),f4),((1,8),f393),((2,8),f4),((2,7),f350),((3,6),f394),((4,5),f379)],5,f34⟩
private def d396 : Dual := (1,[(1,1),(4,1),(7,2)])
private def v397 : List Dual := [d62,d396]
private def t21 : Tree := (.cut f360 (.cut f361 (.step p365 v368 (.step p370 v371 (.step p373 v375 (.endAt d88)))) (.step p377 v378 (.step p380 v382 (.step p384 v385 (.endAt d88))))) (.step p387 v388 (.step p390 v392 (.step p395 v397 (.endAt d88)))))
private def f398 : F := ⟨-4,-1,1,0,0,0⟩
private def r399 : List F := [f398,f358,f145,f43,f272,f0,f31,f32]
private theorem s21 : Safe r399 r342 r42 3 := checks_sound t21 (by decide +kernel)
private def r400 : List F := [f358,f145,f43,f272,f0,f31,f32]
private theorem s22 : Safe r400 r342 r42 3 := safeCut f343 s20 s21
private def r401 : List F := [f145,f43,f272,f0,f31,f32]
private theorem s23 : Safe r401 r342 r42 3 := safeCut f326 s19 s22
private def p402 : Plan := ⟨[((0,9),f4),((1,9),f5),((3,8),f36),((3,6),f191),((4,6),f7)],5,f35⟩
private def v403 : List Dual := [d10,d47,d48,d13,d15,d10]
private theorem s24 : Safe r401 r38 r42 4 := safeMove p402 v403 (by decide +kernel) s23
private def r404 : List F := [f43,f272,f0,f31,f32]
private theorem s25 : Safe r404 r38 r42 4 := safeCut f251 s18 s24
private def f405 : F := ⟨2,0,0,-1,0,0⟩
private def f406 : F := ⟨0,0,1,-1,0,0⟩
private def p407 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f36),((3,8),f191),((4,8),f196),((4,7),f406),((5,7),f196),((5,6),f406)],6,f89⟩
private def d408 : Dual := (2,[(5,1),(9,1)])
private def d409 : Dual := (1,[(2,1),(6,1),(9,1)])
private def v410 : List Dual := [d408,d46,d13,d409,d13,d409,d10,d47,d315]
private def f411 : F := ⟨2,2,-1,1,0,0⟩
private def p412 : Plan := ⟨[((0,9),f4),((1,8),f6),((2,7),f411),((3,6),f406),((4,5),f67)],5,f34⟩
private def v413 : List Dual := [d74,d48,d409,d408,d10,d374]
private def p414 : Plan := ⟨[((0,9),f4),((1,8),f67),((2,7),f6),((3,6),f406),((4,5),f411)],5,f34⟩
private def v415 : List Dual := [d408,d74,d409,d48]
private def p416 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f36),((3,8),f191),((4,7),f36),((5,6),f36)],6,f345⟩
private def v417 : List Dual := [d408,d46,d255,d48,d13,d47,d315]
private def p418 : Plan := ⟨[((0,9),f4),((1,8),f379),((2,7),f36),((3,6),f36),((4,5),f191)],5,f34⟩
private def d419 : Dual := (1,[(1,1),(2,1),(9,1)])
private def v420 : List Dual := [d46,d255,d419]
private def p421 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f379),((3,6),f36),((4,5),f36)],5,f34⟩
private def v422 : List Dual := [d46]
private def t26 : Tree := (.cut f216 (.step p407 v410 (.step p412 v413 (.step p414 v415 (.endAt d13)))) (.step p416 v417 (.step p418 v420 (.step p421 v422 (.endAt d13)))))
private def r423 : List F := [f196,f405,f65,f64,f89,f272,f0,f31,f32]
private def r424 : List F := [f4,f67,f36,f191,f36,f36,f191,f36,f67,f129]
private theorem s26 : Safe r423 r424 r42 3 := checks_sound t26 (by decide +kernel)
private def f425 : F := ⟨1,2,-1,1,0,0⟩
private def f426 : F := ⟨-1,-1,1,-1,0,0⟩
private def p427 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f36),((3,8),f67),((3,7),f426),((4,7),f411),((4,6),f426),((5,6),f36)],6,f89⟩
private def d428 : Dual := (2,[(6,1),(10,1)])
private def d429 : Dual := (1,[(6,1),(10,1)])
private def v430 : List Dual := [d428,d428,d47,d13,d47,d46,d11,d429]
private def p431 : Plan := ⟨[((0,9),f4),((1,8),f379),((2,7),f406),((3,6),f411),((4,5),f191)],5,f34⟩
private def d432 : Dual := (1,[(3,1),(7,1),(10,1)])
private def d433 : Dual := (1,[(3,1),(10,1)])
private def v434 : List Dual := [d432,d13,d74,d46,d433]
private def p435 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f379),((3,6),f411),((4,5),f406)],5,f34⟩
private def v436 : List Dual := [d74,d13,d432]
private def p437 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f36),((3,8),f67),((3,7),f426),((4,6),f36),((5,6),f36)],6,f376⟩
private def v438 : List Dual := [d428,d428,d47,d56,d48,d13,d11,d429]
private def f439 : F := ⟨2,2,0,0,0,0⟩
private def p440 : Plan := ⟨[((0,9),f4),((1,8),f379),((2,7),f439),((4,5),f191)],5,f34⟩
private def d441 : Dual := (1,[(1,1),(3,1),(10,1)])
private def v442 : List Dual := [d74,d56,d441]
private def p443 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f379),((4,5),f439)],5,f34⟩
private def v444 : List Dual := [d74]
private def p445 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f36),((3,8),f67),((3,7),f36),((3,6),f389),((4,6),f36),((5,6),f36)],6,f89⟩
private def v446 : List Dual := [d408,d408,d13,d10,d47,d315]
private def p447 : Plan := ⟨[((0,9),f4),((1,8),f379),((2,7),f439),((3,6),f389),((4,5),f379)],5,f34⟩
private def v448 : List Dual := [d13,d10,d374]
private def p449 : Plan := ⟨[((0,9),f4),((1,8),f379),((2,7),f379),((3,6),f389),((4,5),f439)],5,f34⟩
private def v450 : List Dual := [d13]
private def t27 : Tree := (.cut f411 (.cut f425 (.step p427 v430 (.step p431 v434 (.step p435 v436 (.endAt d13)))) (.step p437 v438 (.step p440 v442 (.step p443 v444 (.endAt d13))))) (.step p445 v446 (.step p447 v448 (.step p449 v450 (.endAt d13)))))
private def f451 : F := ⟨-2,-1,1,-1,0,0⟩
private def r452 : List F := [f451,f405,f65,f64,f89,f272,f0,f31,f32]
private theorem s27 : Safe r452 r424 r42 3 := checks_sound t27 (by decide +kernel)
private def r453 : List F := [f405,f65,f64,f89,f272,f0,f31,f32]
private theorem s28 : Safe r453 r424 r42 3 := safeCut f196 s26 s27
private def f454 : F := ⟨-2,0,0,1,0,0⟩
private def f455 : F := ⟨-2,0,1,0,0,0⟩
private def p456 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f64),((2,8),f454),((3,8),f191),((4,8),f343),((4,7),f455),((5,7),f343),((5,6),f455)],6,f31⟩
private def d457 : Dual := (1,[(6,1),(9,1)])
private def v458 : List Dual := [d408,d11,d47,d46,d13,d457,d13,d457,d62]
private def f459 : F := ⟨6,2,-1,-1,0,0⟩
private def f460 : F := ⟨-4,0,1,1,0,0⟩
private def p461 : Plan := ⟨[((0,9),f4),((1,8),f69),((2,7),f459),((3,6),f460),((4,5),f37)],5,f34⟩
private def d462 : Dual := (1,[(5,1),(6,1),(9,2)])
private def v463 : List Dual := [d457,d329,d462,d62,d82]
private def p464 : Plan := ⟨[((0,9),f4),((1,8),f37),((2,7),f69),((3,6),f460),((4,5),f459)],5,f34⟩
private def v465 : List Dual := [d457,d462,d329]
private def p466 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f64),((2,8),f454),((3,8),f191),((4,7),f36),((5,6),f36)],6,f345⟩
private def v467 : List Dual := [d408,d11,d47,d46,d95,d48,d13]
private def f468 : F := ⟨-1,1,0,1,0,0⟩
private def p469 : Plan := ⟨[((0,9),f4),((1,8),f379),((2,7),f64),((3,6),f468),((4,5),f191)],5,f34⟩
private def d470 : Dual := (2,[(5,1),(9,3)])
private def v471 : List Dual := [d11,d470,d46,d95,d94]
private def p472 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f379),((3,6),f468),((4,5),f64)],5,f34⟩
private def v473 : List Dual := [d46,d470,d11]
private def t29 : Tree := (.cut f85 (.step p456 v458 (.step p461 v463 (.step p464 v465 (.endAt d13)))) (.step p466 v467 (.step p469 v471 (.step p472 v473 (.endAt d13)))))
private def f474 : F := ⟨-3,0,0,1,0,0⟩
private def r475 : List F := [f343,f474,f65,f64,f89,f272,f0,f31,f32]
private theorem s29 : Safe r475 r424 r42 3 := checks_sound t29 (by decide +kernel)
private def f476 : F := ⟨4,2,-1,0,0,0⟩
private def p477 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f64),((2,8),f454),((3,8),f37),((3,7),f362),((4,7),f476),((4,6),f362),((5,6),f36)],6,f31⟩
private def v478 : List Dual := [d428,d15,d11,d47,d13,d47,d82]
private def d479 : Dual := (2,[(2,1),(4,2),(7,1)])
private def d480 : Dual := (1,[(10,1)])
private def v481 : List Dual := [d479,d329,d74,d82,d480]
private def v482 : List Dual := [d74,d329,d479]
private def p483 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f64),((2,8),f454),((3,8),f37),((3,7),f362),((4,6),f36),((5,6),f36)],6,f376⟩
private def d484 : Dual := (1,[(0,1),(9,1)])
private def v485 : List Dual := [d428,d15,d11,d47,d484,d48,d13]
private def f486 : F := ⟨4,2,0,-1,0,0⟩
private def p487 : Plan := ⟨[((0,9),f4),((1,8),f379),((2,7),f486),((3,6),f454),((4,5),f191)],5,f34⟩
private def d488 : Dual := (1,[(1,1),(10,1)])
private def v489 : List Dual := [d10,d11,d74,d484,d488]
private def p490 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f379),((3,6),f454),((4,5),f486)],5,f34⟩
private def v491 : List Dual := [d74,d11,d10]
private def f492 : F := ⟨-4,-2,1,0,0,0⟩
private def p493 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,9),f64),((2,8),f454),((3,8),f37),((3,7),f36),((3,6),f492),((4,6),f36),((5,6),f36)],6,f31⟩
private def v494 : List Dual := [d408,d11,d47,d13,d62]
private def f495 : F := ⟨-6,-2,1,1,0,0⟩
private def p496 : Plan := ⟨[((0,9),f4),((1,8),f379),((2,7),f486),((3,6),f495),((4,5),f40)],5,f34⟩
private def d497 : Dual := (2,[(0,1),(1,1),(2,2),(8,1)])
private def v498 : List Dual := [d15,d497,d62,d82]
private def p499 : Plan := ⟨[((0,9),f4),((1,8),f40),((2,7),f379),((3,6),f495),((4,5),f486)],5,f34⟩
private def v500 : List Dual := [d497,d15]
private def t30 : Tree := (.cut f476 (.cut f290 (.step p477 v478 (.step p431 v481 (.step p435 v482 (.endAt d13)))) (.step p483 v485 (.step p487 v489 (.step p490 v491 (.endAt d13))))) (.step p493 v494 (.step p496 v498 (.step p499 v500 (.endAt d13)))))
private def r501 : List F := [f398,f474,f65,f64,f89,f272,f0,f31,f32]
private theorem s30 : Safe r501 r424 r42 3 := checks_sound t30 (by decide +kernel)
private def r502 : List F := [f474,f65,f64,f89,f272,f0,f31,f32]
private theorem s31 : Safe r502 r424 r42 3 := safeCut f343 s29 s30
private def r503 : List F := [f65,f64,f89,f272,f0,f31,f32]
private theorem s32 : Safe r503 r424 r42 3 := safeCut f405 s28 s31
private def f504 : F := ⟨-1,0,-1,1,0,0⟩
private def f505 : F := ⟨1,1,1,-1,0,0⟩
private def p506 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,8),f36),((3,8),f191),((4,8),f230),((4,7),f505),((5,7),f230),((5,6),f505)],6,f110⟩
private def d507 : Dual := (2,[(4,1),(8,1)])
private def d508 : Dual := (1,[(3,1),(5,1),(8,1)])
private def v509 : List Dual := [d507,d10,d13,d508,d13,d508,d347,d11,d47]
private def p510 : Plan := ⟨[((0,9),f4),((1,8),f24),((2,7),f230),((3,6),f109),((4,5),f89)],5,f34⟩
private def d511 : Dual := (1,[(3,1),(6,1),(8,1)])
private def d512 : Dual := (2,[(2,1),(4,1)])
private def v513 : List Dual := [d13,d511,d512,d347,d200]
private def p514 : Plan := ⟨[((0,9),f4),((1,8),f89),((2,7),f24),((3,6),f109),((4,5),f230)],5,f34⟩
private def v515 : List Dual := [d512,d511,d13]
private def p516 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,8),f36),((3,8),f191),((4,7),f36),((5,6),f36)],6,f345⟩
private def d517 : Dual := (1,[(0,1),(2,1),(7,1)])
private def v518 : List Dual := [d507,d10,d517,d48,d13,d11,d47]
private def p519 : Plan := ⟨[((0,9),f4),((1,8),f379),((3,6),f439),((4,5),f191)],5,f34⟩
private def d520 : Dual := (1,[(1,1),(3,1),(8,1)])
private def v521 : List Dual := [d10,d517,d520]
private def p522 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f379),((3,6),f439)],6,f34⟩
private def v523 : List Dual := [d10]
private def t33 : Tree := (.cut f504 (.step p506 v509 (.step p510 v513 (.step p514 v515 (.endAt d13)))) (.step p516 v518 (.step p519 v521 (.step p522 v523 (.endAt d13)))))
private def r524 : List F := [f230,f131,f64,f89,f272,f0,f31,f32]
private theorem s33 : Safe r524 r424 r42 3 := checks_sound t33 (by decide +kernel)
private def p525 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,8),f36),((3,8),f89),((3,7),f406),((4,7),f196),((4,6),f406),((5,6),f36)],6,f110⟩
private def d526 : Dual := (2,[(3,1),(5,1)])
private def v527 : List Dual := [d408,d526,d47,d13,d47,d200,d15,d11]
private def v528 : List Dual := [d47,d48,d46,d200,d366]
private def v529 : List Dual := [d46,d48,d47]
private def p530 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,8),f36),((3,8),f89),((3,7),f406),((4,6),f36),((5,6),f36)],6,f376⟩
private def d531 : Dual := (1,[(0,1),(3,1),(8,1)])
private def v532 : List Dual := [d408,d526,d47,d531,d48,d13,d15,d11]
private def d533 : Dual := (1,[(1,1),(4,1),(9,1)])
private def v534 : List Dual := [d46,d531,d533]
private def p535 : Plan := ⟨[((0,9),f4),((1,9),f67),((2,8),f36),((3,8),f89),((3,7),f36),((3,6),f426),((4,6),f36),((5,6),f36)],6,f110⟩
private def v536 : List Dual := [d507,d512,d13,d347,d11,d47]
private def p537 : Plan := ⟨[((0,9),f4),((1,8),f379),((2,7),f36),((3,6),f406),((4,5),f67)],5,f34⟩
private def v538 : List Dual := [d48,d507,d347,d200]
private def p539 : Plan := ⟨[((0,9),f4),((1,8),f67),((2,7),f379),((3,6),f406),((4,5),f36)],5,f34⟩
private def v540 : List Dual := [d507,d48]
private def t34 : Tree := (.cut f196 (.cut f216 (.step p525 v527 (.step p431 v528 (.step p435 v529 (.endAt d13)))) (.step p530 v532 (.step p418 v534 (.step p421 v422 (.endAt d13))))) (.step p535 v536 (.step p537 v538 (.step p539 v540 (.endAt d13)))))
private def r541 : List F := [f150,f131,f64,f89,f272,f0,f31,f32]
private theorem s34 : Safe r541 r424 r42 3 := checks_sound t34 (by decide +kernel)
private def r542 : List F := [f131,f64,f89,f272,f0,f31,f32]
private theorem s35 : Safe r542 r424 r42 3 := safeCut f230 s33 s34
private def r543 : List F := [f64,f89,f272,f0,f31,f32]
private theorem s36 : Safe r543 r424 r42 3 := safeCut f65 s32 s35
private def p544 : Plan := ⟨[((0,9),f4),((1,9),f40),((1,8),f131),((2,8),f36),((3,8),f191),((4,8),f343),((4,7),f455),((5,7),f343),((5,6),f455)],6,f31⟩
private def v545 : List Dual := [d47,d15,d13,d122,d13,d122,d46]
private def p546 : Plan := ⟨[((0,9),f4),((1,8),f24),((2,7),f230),((3,6),f71),((4,5),f37)],5,f34⟩
private def v547 : List Dual := [d287,d134,d46,d74]
private def p548 : Plan := ⟨[((0,9),f4),((1,8),f37),((2,7),f24),((3,6),f71),((4,5),f230)],5,f34⟩
private def v549 : List Dual := [d134,d287]
private def p550 : Plan := ⟨[((0,9),f4),((1,9),f40),((1,8),f131),((2,8),f36),((3,8),f191),((4,7),f36),((5,6),f36)],6,f345⟩
private def v551 : List Dual := [d47,d15,d56,d48,d13]
private def f552 : F := ⟨4,2,0,0,0,0⟩
private def p553 : Plan := ⟨[((0,9),f4),((1,8),f552),((2,7),f131),((3,6),f439),((4,5),f191)],5,f34⟩
private def v554 : List Dual := [d47,d15,d56,d301]
private def p555 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f552),((3,6),f439),((4,5),f131)],5,f34⟩
private def v556 : List Dual := [d15,d47]
private def t37 : Tree := (.cut f85 (.step p544 v545 (.step p546 v547 (.step p548 v549 (.endAt d13)))) (.step p550 v551 (.step p553 v554 (.step p555 v556 (.endAt d13)))))
private def r557 : List F := [f343,f142,f89,f272,f0,f31,f32]
private theorem s37 : Safe r557 r424 r42 3 := checks_sound t37 (by decide +kernel)
private def p558 : Plan := ⟨[((0,9),f4),((1,9),f40),((1,8),f131),((2,8),f36),((3,8),f37),((3,7),f362),((4,7),f476),((4,6),f362),((5,6),f36)],6,f31⟩
private def v559 : List Dual := [d11,d47,d13,d47,d74]
private def f560 : F := ⟨5,3,-1,0,0,0⟩
private def p561 : Plan := ⟨[((0,9),f4),((1,8),f552),((2,7),f495),((3,6),f560),((4,5),f191)],5,f34⟩
private def d562 : Dual := (2,[(2,1),(3,2),(5,1)])
private def v563 : List Dual := [d562,d48,d10,d74,d62]
private def p564 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f552),((3,6),f560),((4,5),f495)],5,f34⟩
private def v565 : List Dual := [d10,d48,d562]
private def p566 : Plan := ⟨[((0,9),f4),((1,9),f40),((1,8),f131),((2,8),f36),((3,8),f37),((3,7),f362),((4,6),f36),((5,6),f36)],6,f376⟩
private def v567 : List Dual := [d11,d47,d114,d48,d13]
private def p568 : Plan := ⟨[((0,9),f4),((1,8),f552),((2,7),f454),((3,6),f36),((4,5),f191)],5,f34⟩
private def d569 : Dual := (3,[(3,1),(4,2),(8,3)])
private def v570 : List Dual := [d569,d10,d114,d119]
private def p571 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f552),((3,6),f36),((4,5),f454)],5,f34⟩
private def v572 : List Dual := [d10,d569]
private def p573 : Plan := ⟨[((0,9),f4),((1,9),f40),((1,8),f131),((2,8),f36),((3,8),f37),((3,7),f36),((3,6),f492),((4,6),f36),((5,6),f36)],6,f31⟩
private def v574 : List Dual := [d47,d13,d46]
private def p575 : Plan := ⟨[((0,9),f4),((1,8),f552),((2,7),f454),((3,6),f362),((4,5),f40)],5,f34⟩
private def d576 : Dual := (3,[(2,1),(3,2),(7,3)])
private def v577 : List Dual := [d576,d48,d46,d74]
private def p578 : Plan := ⟨[((0,9),f4),((1,8),f40),((2,7),f552),((3,6),f362),((4,5),f454)],5,f34⟩
private def v579 : List Dual := [d48,d576]
private def t38 : Tree := (.cut f476 (.cut f290 (.step p558 v559 (.step p561 v563 (.step p564 v565 (.endAt d13)))) (.step p566 v567 (.step p568 v570 (.step p571 v572 (.endAt d13))))) (.step p573 v574 (.step p575 v577 (.step p578 v579 (.endAt d13)))))
private def r580 : List F := [f398,f142,f89,f272,f0,f31,f32]
private theorem s38 : Safe r580 r424 r42 3 := checks_sound t38 (by decide +kernel)
private def r581 : List F := [f142,f89,f272,f0,f31,f32]
private theorem s39 : Safe r581 r424 r42 3 := safeCut f343 s37 s38
private def r582 : List F := [f89,f272,f0,f31,f32]
private theorem s40 : Safe r582 r424 r42 3 := safeCut f64 s36 s39
private def p583 : Plan := ⟨[((0,9),f4),((1,9),f5),((3,8),f36),((3,6),f191),((4,6),f36),((4,5),f145)],5,f40⟩
private def v584 : List Dual := [d15,d48,d13,d11,d15]
private theorem s41 : Safe r582 r38 r42 4 := safeMove p583 v584 (by decide +kernel) s40
private def r585 : List F := [f272,f0,f31,f32]
private theorem s42 : Safe r585 r38 r42 4 := safeCut f43 s25 s41
private def r586 : List F := [f0,f31,f32]
private theorem s43 : Safe r586 r38 r42 4 := safeCut f1 s14 s42
private def p587 : Plan := ⟨[((0,9),f4),((1,9),f5),((4,8),f7),((5,8),f43)],5,f323⟩
private def v588 : List Dual := [d15,d13,d11,d47,d47,d11,d15]
private def f589 : F := ⟨-1,1,0,-2,0,0⟩
private def p590 : Plan := ⟨[((1,9),f36),((2,9),f4),((4,8),f7),((5,6),f7)],6,f589⟩
private def d591 : Dual := (1,[(3,2)])
private def d592 : Dual := (1,[(0,2)])
private def v593 : List Dual := [d161,d13,d11,d13,d11,d591,d592]
private def p594 : Plan := ⟨[((0,8),f4),((1,8),f393),((2,8),f4),((2,7),f4),((4,5),f7)],5,f34⟩
private def v595 : List Dual := [d15,d161,d11]
private def p596 : Plan := ⟨[((0,8),f4),((2,8),f7),((2,7),f5),((3,6),f4),((4,5),f4)],5,f34⟩
private def v597 : List Dual := [d15,d20,d20]
private def p598 : Plan := ⟨[((0,9),f4),((1,9),f5),((4,8),f7)],5,f35⟩
private def v599 : List Dual := [d15,d47,d47,d48,d13,d11,d15]
private def f600 : F := ⟨1,0,0,-1,0,0⟩
private def p601 : Plan := ⟨[((1,9),f36),((3,9),f4),((4,9),f67),((5,9),f79),((5,8),f468)],8,f600⟩
private def d602 : Dual := (1,[(0,1),(4,1)])
private def d603 : Dual := (1,[(0,1),(4,2)])
private def v604 : List Dual := [d602,d11,d603,d329]
private def p605 : Plan := ⟨[((1,8),f5),((2,8),f4),((2,6),f4),((3,6),f468),((4,5),f303)],5,f34⟩
private def v606 : List Dual := [d15,d603,d11,d329,d602]
private def f607 : F := ⟨1,-1,0,1,0,0⟩
private def p608 : Plan := ⟨[((0,8),f4),((1,8),f607),((3,7),f5),((3,6),f7),((4,5),f4)],5,f34⟩
private def v609 : List Dual := [d13,d15,d15,d11,d15,d11]
private def t44 : Tree := (.cut f251 (.step p587 v588 (.step p590 v593 (.step p594 v595 (.step p596 v597 (.endAt d82))))) (.step p598 v599 (.step p601 v604 (.step p605 v606 (.step p608 v609 (.endAt d82))))))
private def f610 : F := ⟨0,0,-1,0,0,0⟩
private def r611 : List F := [f43,f610,f31,f32]
private theorem s44 : Safe r611 r38 r42 4 := checks_sound t44 (by decide +kernel)
private def p612 : Plan := ⟨[((0,9),f4),((1,9),f67),((4,9),f36),((5,8),f36)],8,f89⟩
private def d613 : Dual := (2,[(3,1),(6,1)])
private def v614 : List Dual := [d613,d11,d13,d133]
private def p615 : Plan := ⟨[((1,9),f145),((1,8),f36),((2,6),f4),((3,6),f5),((4,5),f36)],5,f34⟩
private def v616 : List Dual := [d11,d46,d11,d56]
private def f617 : F := ⟨-1,0,0,1,0,0⟩
private def p618 : Plan := ⟨[((0,8),f4),((1,8),f617),((2,8),f4),((2,7),f36),((3,6),f5),((4,5),f4)],5,f34⟩
private def v619 : List Dual := [d133,d46]
private def d620 : Dual := (1,[(15,1)])
private def p621 : Plan := ⟨[((0,9),f4),((1,9),f67),((4,9),f64),((4,8),f454),((5,8),f36)],8,f31⟩
private def v622 : List Dual := [d613,d48,d13,d10]
private def p623 : Plan := ⟨[((1,9),f79),((1,8),f468),((2,6),f4),((3,6),f5),((4,5),f36)],5,f34⟩
private def d624 : Dual := (2,[(3,1),(6,3)])
private def v625 : List Dual := [d10,d624,d46,d10,d46]
private def p626 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,8),f4),((2,7),f468),((3,6),f5),((4,5),f4)],5,f34⟩
private def v627 : List Dual := [d624,d46]
private def p628 : Plan := ⟨[((0,9),f4),((1,9),f67),((4,8),f36),((5,8),f36)],8,f110⟩
private def d629 : Dual := (2,[(2,1),(5,1)])
private def v630 : List Dual := [d629,d602,d48,d13]
private def p631 : Plan := ⟨[((1,9),f116),((1,8),f439),((2,6),f4),((3,6),f5),((4,5),f36)],5,f34⟩
private def v632 : List Dual := [d602,d10,d602,d102]
private def p633 : Plan := ⟨[((0,8),f4),((1,8),f124),((2,8),f4),((2,7),f439),((3,6),f5),((4,5),f4)],5,f34⟩
private def v634 : List Dual := [d13,d10]
private def t45 : Tree := (.cut f65 (.cut f405 (.step p612 v614 (.step p615 v616 (.step p618 v619 (.endAt d620)))) (.step p621 v622 (.step p623 v625 (.step p626 v627 (.endAt d88))))) (.step p628 v630 (.step p631 v632 (.step p633 v634 (.endAt d88)))))
private def r635 : List F := [f64,f89,f610,f31,f32]
private def r636 : List F := [f4,f67,f34,f34,f36,f36,f34,f34,f67,f129]
private theorem s45 : Safe r635 r636 r42 3 := checks_sound t45 (by decide +kernel)
private def p637 : Plan := ⟨[((0,9),f4),((1,9),f40),((1,8),f131),((4,8),f36),((5,8),f36)],8,f31⟩
private def v638 : List Dual := [d13,d11]
private def p639 : Plan := ⟨[((1,9),f79),((1,8),f439),((2,7),f131),((2,6),f4),((3,6),f5),((4,5),f36)],5,f34⟩
private def v640 : List Dual := [d11,d13,d15,d11,d15]
private def p641 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,8),f4),((2,7),f439),((3,6),f5),((4,5),f124)],5,f34⟩
private def d642 : Dual := (3,[(0,2),(1,1)])
private def v643 : List Dual := [d15,d642]
private def t46 : Tree := (.step p637 v638 (.step p639 v640 (.step p641 v643 (.endAt d88))))
private def r644 : List F := [f142,f89,f610,f31,f32]
private theorem s46 : Safe r644 r636 r42 3 := checks_sound t46 (by decide +kernel)
private def r645 : List F := [f89,f610,f31,f32]
private theorem s47 : Safe r645 r636 r42 3 := safeCut f64 s45 s46
private def p646 : Plan := ⟨[((0,9),f4),((1,9),f5),((4,8),f36),((4,5),f145)],5,f40⟩
private def v647 : List Dual := [d11,d13,d48,d48,d47,d11]
private theorem s48 : Safe r645 r38 r42 4 := safeMove p646 v647 (by decide +kernel) s47
private def r648 : List F := [f610,f31,f32]
private theorem s49 : Safe r648 r38 r42 4 := safeCut f43 s44 s48
private def r649 : List F := [f31,f32]
theorem closed : Safe r649 r38 r42 4 := safeCut f0 s43 s49
end FiveCert.Chamber.Replay.Gap15Run01Part0

namespace FiveCert.Chamber.Replay.Gap15Run01Part1
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨1,0,-1,0,0,0⟩
private def f1 : F := ⟨1,0,-1,-1,0,0⟩
private def f2 : F := ⟨2,-1,1,0,0,0⟩
private def f3 : F := ⟨1,-1,1,0,0,0⟩
private def f4 : F := ⟨1,0,0,0,0,0⟩
private def f5 : F := ⟨1,0,1,0,0,0⟩
private def f6 : F := ⟨-1,1,0,0,0,0⟩
private def f7 : F := ⟨-1,1,0,1,0,0⟩
private def f8 : F := ⟨1,0,1,1,0,0⟩
private def p9 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((4,8),f2),((4,7),f7)],5,f8⟩
private def d10 : Dual := (1,[(6,1)])
private def d11 : Dual := (1,[(0,1)])
private def d12 : Dual := (1,[(2,1),(5,1)])
private def d13 : Dual := (1,[(3,2)])
private def d14 : Dual := (1,[(2,1),(5,3)])
private def v15 : List Dual := [d10,d11,d10,d12,d13,d14]
private def f16 : F := ⟨2,0,1,0,0,0⟩
private def f17 : F := ⟨-3,2,0,1,0,0⟩
private def f18 : F := ⟨-6,4,-2,1,0,0⟩
private def p19 : Plan := ⟨[((1,9),f16),((2,8),f4),((3,8),f17),((4,6),f2),((5,6),f2)],6,f18⟩
private def d20 : Dual := (1,[(6,2)])
private def d21 : Dual := (1,[(3,2),(6,4)])
private def d22 : Dual := (1,[(0,2),(2,1)])
private def d23 : Dual := (1,[(3,1),(6,2)])
private def v24 : List Dual := [d20,d11,d11,d21,d22,d23,d12]
private def f25 : F := ⟨2,-1,2,0,0,0⟩
private def f26 : F := ⟨0,0,0,0,0,0⟩
private def p27 : Plan := ⟨[((0,8),f4),((1,8),f25),((2,8),f4),((2,7),f2),((3,6),f4),((4,5),f17)],5,f26⟩
private def d28 : Dual := (1,[(1,1),(5,1)])
private def d29 : Dual := (1,[(0,4),(2,1),(3,1)])
private def v30 : List Dual := [d28,d11,d20,d21,d29]
private def d31 : Dual := (1,[(18,1)])
private def p32 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((4,7),f8)],5,f8⟩
private def d33 : Dual := (1,[(0,1),(2,1),(5,1)])
private def d34 : Dual := (1,[(1,1)])
private def v35 : List Dual := [d10,d33,d34,d34,d11,d13,d14]
private def f36 : F := ⟨0,0,1,0,0,0⟩
private def p37 : Plan := ⟨[((1,9),f16),((2,8),f4),((3,8),f36),((3,6),f7)],6,f5⟩
private def d38 : Dual := (1,[(5,1)])
private def v39 : List Dual := [d38,d10,d12]
private def f40 : F := ⟨2,0,0,0,0,0⟩
private def f41 : F := ⟨-1,1,-1,1,0,0⟩
private def p42 : Plan := ⟨[((1,9),f5),((2,8),f40),((3,8),f36),((3,6),f41),((4,6),f36),((5,6),f36)],6,f0⟩
private def d43 : Dual := (1,[(3,1)])
private def v44 : List Dual := [d38,d11,d38,d38,d43]
private def t0 : Tree := (.cut f3 (.step p9 v15 (.step p19 v24 (.step p27 v30 (.endAt d31)))) (.step p32 v35 (.step p37 v39 (.step p42 v44 (.endAt d31)))))
private def f45 : F := ⟨2,0,-1,0,0,0⟩
private def f46 : F := ⟨-1,0,1,0,0,0⟩
private def f47 : F := ⟨-2,1,0,0,0,0⟩
private def r48 : List F := [f2,f1,f0,f45,f46,f47,f6]
private def f49 : F := ⟨4,0,-1,1,0,0⟩
private def r50 : List F := [f4,f5,f6,f26,f8,f8,f26,f6,f5,f49]
private def f51 : F := ⟨1,0,0,1,0,0⟩
private def f52 : F := ⟨3,1,0,0,0,0⟩
private def f53 : F := ⟨1,1,0,0,0,0⟩
private def f54 : F := ⟨2,0,0,1,0,0⟩
private def r55 : List F := [f26,f26,f51,f5,f52,f53,f36,f54,f26,f26]
private theorem s0 : Safe r48 r50 r55 3 := checks_sound t0 (by decide +kernel)
private def f56 : F := ⟨-2,1,-1,0,0,0⟩
private def p57 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f5),((2,7),f56),((4,7),f8)],5,f8⟩
private def d58 : Dual := (1,[(1,1),(4,1)])
private def d59 : Dual := (1,[(2,2)])
private def d60 : Dual := (1,[(1,1),(4,3)])
private def v61 : List Dual := [d11,d58,d59,d60]
private def f62 : F := ⟨3,-1,2,0,0,0⟩
private def f63 : F := ⟨5,-2,3,0,0,0⟩
private def p64 : Plan := ⟨[((1,9),f16),((2,8),f4),((3,8),f36),((3,6),f8),((4,6),f56),((5,6),f56)],6,f63⟩
private def d65 : Dual := (1,[(2,1)])
private def d66 : Dual := (1,[(0,2),(4,1)])
private def d67 : Dual := (1,[(3,1),(6,1)])
private def v68 : List Dual := [d10,d65,d65,d66,d67]
private def f69 : F := ⟨2,0,1,1,0,0⟩
private def p70 : Plan := ⟨[((0,8),f4),((1,8),f47),((2,8),f4),((2,7),f56),((3,6),f69),((4,5),f36)],5,f26⟩
private def d71 : Dual := (2,[(2,1),(6,1),(7,1)])
private def d72 : Dual := (1,[(2,2),(4,1)])
private def v73 : List Dual := [d71,d65,d10,d66,d72]
private def p74 : Plan := ⟨[((1,9),f16),((2,8),f4),((3,8),f36),((3,6),f8),((4,6),f56)],5,f56⟩
private def d75 : Dual := (2,[(2,1),(4,1),(7,1)])
private def v76 : List Dual := [d10,d65,d75,d34,d11,d67]
private def f77 : F := ⟨4,-1,2,0,0,0⟩
private def f78 : F := ⟨4,-1,2,1,0,0⟩
private def f79 : F := ⟨-2,1,-3,0,0,0⟩
private def p80 : Plan := ⟨[((1,9),f56),((1,8),f77),((2,8),f56),((3,7),f56),((3,6),f78),((4,6),f36),((5,6),f36)],6,f79⟩
private def d81 : Dual := (1,[(0,1),(4,1)])
private def v82 : List Dual := [d65,d34,d65,d65,d34,d10,d10,d81]
private def f83 : F := ⟨-3,1,-2,0,0,0⟩
private def p84 : Plan := ⟨[((1,9),f16),((2,8),f4),((3,8),f36),((3,6),f8),((4,6),f5),((4,5),f83)],5,f5⟩
private def v85 : List Dual := [d38,d11,d12]
private def p86 : Plan := ⟨[((0,9),f4),((1,9),f36),((1,8),f83),((2,8),f16),((3,7),f5),((3,6),f51),((4,6),f36),((5,6),f36)],6,f0⟩
private def t1 : Tree := (.step p57 v61 (.cut f62 (.cut f25 (.step p64 v68 (.step p70 v73 (.endAt d31))) (.step p74 v76 (.step p80 v82 (.endAt d31)))) (.step p84 v85 (.step p86 v44 (.endAt d31)))))
private def f87 : F := ⟨-3,1,-1,0,0,0⟩
private def r88 : List F := [f87,f1,f0,f45,f46,f47,f6]
private theorem s1 : Safe r88 r50 r55 3 := checks_sound t1 (by decide +kernel)
private def r89 : List F := [f1,f0,f45,f46,f47,f6]
private theorem s2 : Safe r89 r50 r55 3 := safeCut f2 s0 s1
private def f90 : F := ⟨3,0,-1,1,0,0⟩
private def p91 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f6),((3,8),f36),((4,8),f51),((5,6),f36)],5,f90⟩
private def d92 : Dual := (1,[(4,1)])
private def v93 : List Dual := [d92,d43,d43,d65,d11,d43]
private def f94 : F := ⟨0,1,0,0,0,0⟩
private def f95 : F := ⟨3,0,0,1,0,0⟩
private def r96 : List F := [f4,f94,f26,f36,f51,f95,f36,f26,f53,f40]
private theorem s3 : Safe r89 r96 r55 4 := safeMove p91 v93 (by decide +kernel) s2
private def f97 : F := ⟨1,0,0,-1,0,0⟩
private def f98 : F := ⟨4,-1,-1,0,0,0⟩
private def f99 : F := ⟨3,-1,-1,0,0,0⟩
private def f100 : F := ⟨3,0,0,0,0,0⟩
private def f101 : F := ⟨-3,1,1,1,0,0⟩
private def f102 : F := ⟨-2,1,1,0,0,0⟩
private def f103 : F := ⟨-4,1,1,1,0,0⟩
private def p104 : Plan := ⟨[((1,9),f100),((2,9),f101),((4,9),f98),((4,8),f102),((5,7),f40)],7,f103⟩
private def d105 : Dual := (1,[(3,1),(7,1)])
private def d106 : Dual := (1,[(6,1),(7,1)])
private def v107 : List Dual := [d105,d11,d106,d105,d11,d106]
private def f108 : F := ⟨-1,1,1,1,0,0⟩
private def p109 : Plan := ⟨[((1,8),f100),((2,7),f108),((4,5),f40)],5,f26⟩
private def d110 : Dual := (1,[(7,1)])
private def d111 : Dual := (1,[(0,1),(2,1)])
private def v112 : List Dual := [d110,d105,d111]
private def p113 : Plan := ⟨[((0,8),f4),((1,8),f4),((2,7),f40),((3,7),f4),((4,5),f108)],5,f26⟩
private def v114 : List Dual := [d110]
private def f115 : F := ⟨-5,1,1,1,0,0⟩
private def p116 : Plan := ⟨[((1,9),f100),((2,9),f101),((4,8),f4),((4,7),f4),((5,7),f40)],7,f115⟩
private def d117 : Dual := (1,[(0,1),(3,1),(4,1)])
private def v118 : List Dual := [d105,d117,d34,d11]
private def p119 : Plan := ⟨[((1,8),f100),((2,7),f108),((3,6),f4),((4,5),f4)],5,f26⟩
private def d120 : Dual := (1,[(1,1),(2,1)])
private def v121 : List Dual := [d110,d117,d120]
private def p122 : Plan := ⟨[((0,8),f4),((2,7),f40),((3,7),f4),((3,6),f4),((4,5),f108)],5,f26⟩
private def t4 : Tree := (.cut f99 (.step p104 v107 (.step p109 v112 (.step p113 v114 (.endAt d31)))) (.step p116 v118 (.step p119 v121 (.step p122 v114 (.endAt d31)))))
private def f123 : F := ⟨-2,0,1,1,0,0⟩
private def r124 : List F := [f98,f97,f123,f0,f45,f46,f47,f6]
private def f125 : F := ⟨-2,1,1,1,0,0⟩
private def f126 : F := ⟨4,0,0,1,0,0⟩
private def r127 : List F := [f26,f100,f101,f26,f40,f40,f26,f125,f4,f126]
private theorem s4 : Safe r124 r127 r55 3 := checks_sound t4 (by decide +kernel)
private def f128 : F := ⟨5,-1,-1,0,0,0⟩
private def f129 : F := ⟨-4,1,1,0,0,0⟩
private def f130 : F := ⟨-6,1,1,1,0,0⟩
private def p131 : Plan := ⟨[((1,9),f100),((2,9),f51),((2,8),f129),((4,7),f40),((5,7),f40)],7,f130⟩
private def d132 : Dual := (1,[(1,1),(3,1),(4,1)])
private def v133 : List Dual := [d34,d132,d11,d34]
private def p134 : Plan := ⟨[((1,8),f100),((2,7),f95),((3,6),f102)],6,f26⟩
private def v135 : List Dual := [d106,d132,d111]
private def p136 : Plan := ⟨[((2,7),f100),((3,6),f102),((4,5),f95)],5,f26⟩
private def v137 : List Dual := [d106]
private def f138 : F := ⟨-5,1,1,0,0,0⟩
private def f139 : F := ⟨-1,0,0,1,0,0⟩
private def p140 : Plan := ⟨[((1,9),f100),((2,9),f51),((2,8),f4),((2,7),f138),((4,7),f40),((5,7),f40)],7,f139⟩
private def d141 : Dual := (1,[(3,1),(4,1)])
private def v142 : List Dual := [d11,d141]
private def p143 : Plan := ⟨[((1,8),f100),((2,7),f95),((3,6),f100),((4,5),f138)],5,f26⟩
private def v144 : List Dual := [d11,d141,d65]
private def f145 : F := ⟨-7,1,1,0,0,0⟩
private def f146 : F := ⟨-6,1,1,0,0,0⟩
private def p147 : Plan := ⟨[((0,8),f4),((1,8),f146),((2,7),f40),((3,7),f4),((3,6),f100),((4,5),f95)],5,f26⟩
private def v148 : List Dual := [d11]
private def p149 : Plan := ⟨[((0,8),f4),((2,7),f40),((3,7),f4),((3,6),f100),((4,5),f95)],5,f26⟩
private def v150 : List Dual := [d34,d11,d34,d11]
private def t5 : Tree := (.cut f128 (.step p131 v133 (.step p134 v135 (.step p136 v137 (.endAt d31)))) (.step p140 v142 (.step p143 v144 (.cut f145 (.step p147 v148 (.endAt d31)) (.step p149 v150 (.endAt d31))))))
private def r151 : List F := [f138,f97,f123,f0,f45,f46,f47,f6]
private theorem s5 : Safe r151 r127 r55 3 := checks_sound t5 (by decide +kernel)
private def r152 : List F := [f97,f123,f0,f45,f46,f47,f6]
private theorem s6 : Safe r152 r127 r55 3 := safeCut f98 s4 s5
private def f153 : F := ⟨-1,0,1,1,0,0⟩
private def p154 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f6),((3,8),f36),((4,8),f45),((4,6),f153)],5,f95⟩
private def v155 : List Dual := [d38,d92,d65,d34,d11,d120]
private theorem s7 : Safe r152 r96 r55 4 := safeMove p154 v155 (by decide +kernel) s6
private def f156 : F := ⟨4,0,0,-1,0,0⟩
private def f157 : F := ⟨3,0,0,-1,0,0⟩
private def f158 : F := ⟨5,-1,-1,-1,0,0⟩
private def f159 : F := ⟨0,0,0,1,0,0⟩
private def f160 : F := ⟨-1,1,1,0,0,0⟩
private def f161 : F := ⟨-3,1,1,0,0,0⟩
private def p162 : Plan := ⟨[((0,9),f4),((1,9),f159),((2,9),f160),((4,8),f40),((5,7),f40)],7,f161⟩
private def d163 : Dual := (1,[(4,1),(5,1)])
private def d164 : Dual := (1,[(8,1)])
private def d165 : Dual := (1,[(7,1),(8,1)])
private def d166 : Dual := (1,[(0,1),(7,1),(8,1)])
private def d167 : Dual := (1,[(3,1),(7,1),(8,1)])
private def v168 : List Dual := [d163,d164,d165,d43,d166,d11,d167]
private def f169 : F := ⟨0,1,1,0,0,0⟩
private def p170 : Plan := ⟨[((1,9),f102),((1,8),f159),((1,7),f98),((2,7),f169),((4,5),f40)],5,f26⟩
private def d171 : Dual := (1,[(0,1),(3,1)])
private def d172 : Dual := (1,[(9,1)])
private def v173 : List Dual := [d165,d163,d171,d172,d165,d171]
private def p174 : Plan := ⟨[((0,8),f4),((1,8),f102),((2,8),f4),((2,7),f159),((3,6),f98),((4,5),f169)],5,f26⟩
private def v175 : List Dual := [d165,d163,d171,d172]
private def t8 : Tree := (.step p162 v168 (.step p170 v173 (.step p174 v175 (.endAt d31))))
private def f176 : F := ⟨-2,0,0,1,0,0⟩
private def r177 : List F := [f158,f157,f156,f176,f123,f0,f45,f46,f47,f6]
private def f178 : F := ⟨5,0,0,0,0,0⟩
private def r179 : List F := [f4,f159,f160,f26,f40,f40,f26,f160,f159,f178]
private theorem s8 : Safe r177 r179 r55 3 := checks_sound t8 (by decide +kernel)
private def p180 : Plan := ⟨[((0,9),f4),((1,9),f159),((2,9),f156),((2,8),f115),((4,8),f40),((5,7),f40)],7,f161⟩
private def d181 : Dual := (1,[(10,1),(11,1)])
private def v182 : List Dual := [d165,d92,d43,d181,d11,d181]
private def f183 : F := ⟨5,0,0,-1,0,0⟩
private def p184 : Plan := ⟨[((1,9),f102),((1,8),f159),((1,7),f98),((2,7),f183),((3,6),f115),((4,5),f40)],5,f26⟩
private def v185 : List Dual := [d181,d165,d11,d38,d43,d181,d11]
private def p186 : Plan := ⟨[((0,8),f4),((1,8),f102),((2,8),f4),((2,7),f159),((3,6),f139),((4,5),f183)],5,f26⟩
private def v187 : List Dual := [d181,d165,d10,d38]
private def p188 : Plan := ⟨[((0,9),f4),((1,9),f159),((2,9),f156),((2,8),f115),((4,8),f128),((4,7),f161),((5,7),f40)],7,f26⟩
private def v189 : List Dual := [d165,d92,d43,d34,d11]
private def f190 : F := ⟨-8,2,2,1,0,0⟩
private def p191 : Plan := ⟨[((1,9),f4),((1,8),f159),((1,7),f4),((2,7),f183),((3,6),f190),((4,5),f128)],5,f26⟩
private def d192 : Dual := (1,[(3,1),(10,1),(11,1)])
private def v193 : List Dual := [d165,d38,d192,d34]
private def f194 : F := ⟨-7,2,2,1,0,0⟩
private def p195 : Plan := ⟨[((0,8),f4),((2,8),f128),((2,7),f103),((3,6),f194),((4,5),f183)],5,f26⟩
private def d196 : Dual := (1,[(6,1),(10,1),(11,1)])
private def d197 : Dual := (1,[(6,1),(10,2),(11,2)])
private def v198 : List Dual := [d34,d196,d197,d38,d34,d11,d34,d11]
private def p199 : Plan := ⟨[((0,9),f4),((1,9),f159),((2,9),f156),((2,8),f115),((4,7),f40),((5,7),f40)],7,f138⟩
private def v200 : List Dual := [d106,d43,d65,d11,d34,d11]
private def f201 : F := ⟨6,-1,-1,0,0,0⟩
private def p202 : Plan := ⟨[((1,9),f129),((1,8),f159),((1,7),f201),((2,7),f183),((3,6),f101)],6,f26⟩
private def d203 : Dual := (1,[(6,1),(10,1)])
private def v204 : List Dual := [d11,d106,d34,d92,d203,d11,d34]
private def p205 : Plan := ⟨[((2,8),f129),((2,7),f159),((2,6),f201),((3,6),f54),((4,5),f183)],5,f26⟩
private def v206 : List Dual := [d11,d106,d34,d92,d11,d34,d11,d34]
private def t9 : Tree := (.cut f98 (.cut f99 (.step p180 v182 (.step p184 v185 (.step p186 v187 (.endAt d31)))) (.step p188 v189 (.step p191 v193 (.step p195 v198 (.endAt d31))))) (.step p199 v200 (.step p202 v204 (.step p205 v206 (.endAt d31)))))
private def r207 : List F := [f128,f130,f157,f156,f176,f123,f0,f45,f46,f47,f6]
private theorem s9 : Safe r207 r179 r55 3 := checks_sound t9 (by decide +kernel)
private def p208 : Plan := ⟨[((0,9),f4),((1,9),f159),((2,9),f156),((2,8),f159),((2,7),f138),((4,7),f40),((5,7),f40)],7,f26⟩
private def d209 : Dual := (1,[(5,1),(6,1)])
private def v210 : List Dual := [d209,d65,d209,d11]
private def p211 : Plan := ⟨[((1,9),f4),((1,8),f159),((1,7),f4),((2,7),f183),((3,6),f54),((4,5),f138)],5,f26⟩
private def v212 : List Dual := [d209,d43,d11]
private def p213 : Plan := ⟨[((0,8),f4),((1,8),f146),((2,8),f4),((2,7),f159),((3,6),f95),((4,5),f183)],5,f26⟩
private def v214 : List Dual := [d11,d106,d92]
private def f215 : F := ⟨6,-1,-1,1,0,0⟩
private def p216 : Plan := ⟨[((0,8),f4),((2,8),f138),((2,7),f215),((3,6),f95),((4,5),f183)],5,f26⟩
private def d217 : Dual := (1,[(0,1),(6,1),(7,1)])
private def v218 : List Dual := [d34,d217,d92,d34,d11,d34,d11]
private def t10 : Tree := (.step p208 v210 (.step p211 v212 (.cut f145 (.step p213 v214 (.endAt d31)) (.step p216 v218 (.endAt d31)))))
private def r219 : List F := [f146,f130,f157,f156,f176,f123,f0,f45,f46,f47,f6]
private theorem s10 : Safe r219 r179 r55 3 := checks_sound t10 (by decide +kernel)
private def r220 : List F := [f130,f157,f156,f176,f123,f0,f45,f46,f47,f6]
private theorem s11 : Safe r220 r179 r55 3 := safeCut f128 s9 s10
private def r221 : List F := [f157,f156,f176,f123,f0,f45,f46,f47,f6]
private theorem s12 : Safe r221 r179 r55 3 := safeCut f158 s8 s11
private def f222 : F := ⟨1,-1,-1,1,0,0⟩
private def f223 : F := ⟨0,-1,-1,1,0,0⟩
private def f224 : F := ⟨-1,-1,-1,1,0,0⟩
private def p225 : Plan := ⟨[((0,9),f4),((1,9),f159),((2,8),f160),((4,8),f40),((5,7),f40)],7,f161⟩
private def d226 : Dual := (1,[(10,1)])
private def d227 : Dual := (1,[(9,1),(10,1)])
private def d228 : Dual := (1,[(4,1),(9,1),(10,1)])
private def v229 : List Dual := [d106,d226,d227,d11,d228,d92,d43]
private def p230 : Plan := ⟨[((1,9),f102),((1,8),f159),((1,7),f98),((2,7),f4),((3,6),f160),((4,5),f40)],5,f26⟩
private def v231 : List Dual := [d227,d106,d81,d226,d227,d81]
private def p232 : Plan := ⟨[((0,8),f4),((1,8),f102),((2,8),f4),((2,7),f159),((3,6),f100),((4,5),f4)],5,f26⟩
private def v233 : List Dual := [d227,d106]
private def f234 : F := ⟨1,1,1,-1,0,0⟩
private def f235 : F := ⟨-4,0,0,1,0,0⟩
private def p236 : Plan := ⟨[((0,9),f4),((1,9),f159),((2,8),f160),((4,8),f222),((4,7),f234),((5,7),f40)],7,f235⟩
private def v237 : List Dual := [d106,d226,d34,d11,d43,d92,d43]
private def f238 : F := ⟨-3,0,0,1,0,0⟩
private def f239 : F := ⟨0,2,2,-1,0,0⟩
private def p240 : Plan := ⟨[((1,9),f238),((1,8),f159),((1,7),f183),((2,7),f4),((3,6),f239),((4,5),f222)],5,f26⟩
private def d241 : Dual := (1,[(4,1),(9,1),(10,2)])
private def v242 : List Dual := [d43,d106,d92,d241,d34,d43,d92]
private def f243 : F := ⟨-3,-1,-1,2,0,0⟩
private def f244 : F := ⟨4,1,1,-1,0,0⟩
private def f245 : F := ⟨5,2,2,-2,0,0⟩
private def p246 : Plan := ⟨[((0,8),f4),((2,8),f243),((2,7),f244),((3,6),f245),((4,5),f4)],5,f26⟩
private def d247 : Dual := (1,[(1,1),(3,1)])
private def d248 : Dual := (1,[(4,1),(11,1)])
private def d249 : Dual := (1,[(4,2),(10,2)])
private def v250 : List Dual := [d247,d248,d249,d247,d81,d247,d81]
private def p251 : Plan := ⟨[((0,9),f4),((1,9),f159),((2,8),f160),((4,7),f40),((5,7),f40)],7,f138⟩
private def v252 : List Dual := [d209,d172,d111,d34,d11,d43,d65]
private def f253 : F := ⟨1,1,1,0,0,0⟩
private def p254 : Plan := ⟨[((1,9),f129),((1,8),f159),((1,7),f201),((2,7),f4),((3,6),f253)],6,f26⟩
private def v255 : List Dual := [d111,d209,d247,d111,d247]
private def f256 : F := ⟨6,0,0,0,0,0⟩
private def p257 : Plan := ⟨[((2,8),f129),((2,7),f159),((2,6),f201),((3,6),f256),((4,5),f4)],5,f26⟩
private def v258 : List Dual := [d111,d209,d247,d111,d247,d111,d247]
private def t13 : Tree := (.cut f223 (.cut f224 (.step p225 v229 (.step p230 v231 (.step p232 v233 (.endAt d31)))) (.step p236 v237 (.step p240 v242 (.step p246 v250 (.endAt d31))))) (.step p251 v252 (.step p254 v255 (.step p257 v258 (.endAt d65)))))
private def r259 : List F := [f222,f235,f156,f176,f123,f0,f45,f46,f47,f6]
private theorem s13 : Safe r259 r179 r55 3 := checks_sound t13 (by decide +kernel)
private def f260 : F := ⟨-1,1,1,-1,0,0⟩
private def p261 : Plan := ⟨[((0,9),f4),((1,9),f159),((2,8),f159),((2,7),f260),((4,7),f40),((5,7),f40)],7,f235⟩
private def v262 : List Dual := [d163,d163,d11,d34,d65,d34]
private def p263 : Plan := ⟨[((1,9),f238),((1,8),f159),((1,7),f183),((2,7),f4),((3,6),f54),((4,5),f260)],5,f26⟩
private def v264 : List Dual := [d34,d163,d65,d11,d34,d65]
private def f265 : F := ⟨7,0,0,0,0,0⟩
private def p266 : Plan := ⟨[((0,8),f4),((1,8),f146),((2,8),f4),((2,7),f159),((3,6),f265),((4,5),f4)],5,f26⟩
private def v267 : List Dual := [d11,d209]
private def p268 : Plan := ⟨[((0,8),f4),((2,8),f138),((2,7),f215),((3,6),f265),((4,5),f4)],5,f26⟩
private def d269 : Dual := (1,[(0,1),(5,1),(6,1)])
private def v270 : List Dual := [d120,d269,d120,d11,d120,d11]
private def t14 : Tree := (.step p261 v262 (.step p263 v264 (.cut f145 (.step p266 v267 (.endAt d31)) (.step p268 v270 (.endAt d31)))))
private def f271 : F := ⟨-2,1,1,-1,0,0⟩
private def r272 : List F := [f271,f235,f156,f176,f123,f0,f45,f46,f47,f6]
private theorem s14 : Safe r272 r179 r55 3 := checks_sound t14 (by decide +kernel)
private def r273 : List F := [f235,f156,f176,f123,f0,f45,f46,f47,f6]
private theorem s15 : Safe r273 r179 r55 3 := safeCut f222 s13 s14
private def r274 : List F := [f156,f176,f123,f0,f45,f46,f47,f6]
private theorem s16 : Safe r274 r179 r55 3 := safeCut f157 s12 s15
private def f275 : F := ⟨4,0,0,0,0,0⟩
private def p276 : Plan := ⟨[((0,9),f4),((1,9),f275),((1,8),f235),((2,8),f160),((4,8),f40),((5,7),f40)],7,f161⟩
private def d277 : Dual := (1,[(8,1),(9,1)])
private def v278 : List Dual := [d43,d172,d277,d11,d277]
private def p279 : Plan := ⟨[((1,9),f102),((1,8),f275),((1,7),f98),((2,7),f238),((3,6),f160),((4,5),f40)],5,f26⟩
private def d280 : Dual := (3,[(3,2),(4,1)])
private def v281 : List Dual := [d277,d11,d280,d172,d277,d11]
private def p282 : Plan := ⟨[((0,8),f4),((1,8),f102),((2,8),f4),((2,7),f275),((3,6),f100),((4,5),f238)],5,f26⟩
private def v283 : List Dual := [d277,d280]
private def p284 : Plan := ⟨[((0,9),f4),((1,9),f275),((1,8),f235),((2,8),f160),((4,8),f128),((4,7),f161),((5,7),f40)],7,f26⟩
private def v285 : List Dual := [d43,d172,d34,d11]
private def f286 : F := ⟨-4,2,2,0,0,0⟩
private def p287 : Plan := ⟨[((1,9),f4),((1,8),f275),((1,7),f4),((2,7),f238),((3,6),f286),((4,5),f128)],5,f26⟩
private def d288 : Dual := (1,[(8,1),(9,2)])
private def v289 : List Dual := [d280,d288,d34]
private def f290 : F := ⟨-3,2,2,0,0,0⟩
private def p291 : Plan := ⟨[((0,8),f4),((2,8),f128),((2,7),f169),((3,6),f290),((4,5),f238)],5,f26⟩
private def d292 : Dual := (1,[(9,2)])
private def v293 : List Dual := [d34,d226,d292,d280,d34,d11,d34,d11]
private def p294 : Plan := ⟨[((0,9),f4),((1,9),f275),((1,8),f235),((2,8),f160),((4,7),f40),((5,7),f40)],7,f138⟩
private def v295 : List Dual := [d65,d164,d11,d34,d11]
private def p296 : Plan := ⟨[((1,9),f129),((1,8),f275),((1,7),f201),((2,7),f238),((3,6),f253)],6,f26⟩
private def d297 : Dual := (3,[(2,2),(3,1)])
private def v298 : List Dual := [d11,d34,d297,d11,d34]
private def p299 : Plan := ⟨[((2,8),f129),((2,7),f275),((2,6),f201),((3,6),f256),((4,5),f238)],5,f26⟩
private def v300 : List Dual := [d11,d34,d297,d11,d34,d11,d34]
private def t17 : Tree := (.cut f98 (.cut f99 (.step p276 v278 (.step p279 v281 (.step p282 v283 (.endAt d31)))) (.step p284 v285 (.step p287 v289 (.step p291 v293 (.endAt d31))))) (.step p294 v295 (.step p296 v298 (.step p299 v300 (.endAt d31)))))
private def f301 : F := ⟨-5,0,0,1,0,0⟩
private def r302 : List F := [f128,f301,f176,f123,f0,f45,f46,f47,f6]
private theorem s17 : Safe r302 r179 r55 3 := checks_sound t17 (by decide +kernel)
private def p303 : Plan := ⟨[((0,9),f4),((1,9),f275),((1,8),f235),((2,8),f275),((2,7),f138),((4,7),f40),((5,7),f40)],7,f26⟩
private def v304 : List Dual := [d34,d11]
private def p305 : Plan := ⟨[((1,9),f4),((1,8),f275),((1,7),f4),((2,7),f238),((3,6),f256),((4,5),f138)],5,f26⟩
private def d306 : Dual := (3,[(1,2),(2,1)])
private def v307 : List Dual := [d306,d11]
private def p308 : Plan := ⟨[((0,8),f4),((1,8),f146),((2,8),f4),((2,7),f275),((3,6),f265),((4,5),f238)],5,f26⟩
private def v309 : List Dual := [d11,d297]
private def f310 : F := ⟨10,-1,-1,0,0,0⟩
private def p311 : Plan := ⟨[((0,8),f4),((2,8),f138),((2,7),f310),((3,6),f265),((4,5),f238)],5,f26⟩
private def v312 : List Dual := [d34,d11,d297,d34,d11,d34,d11]
private def t18 : Tree := (.step p303 v304 (.step p305 v307 (.cut f145 (.step p308 v309 (.endAt d31)) (.step p311 v312 (.endAt d31)))))
private def r313 : List F := [f146,f301,f176,f123,f0,f45,f46,f47,f6]
private theorem s18 : Safe r313 r179 r55 3 := checks_sound t18 (by decide +kernel)
private def r314 : List F := [f301,f176,f123,f0,f45,f46,f47,f6]
private theorem s19 : Safe r314 r179 r55 3 := safeCut f128 s17 s18
private def r315 : List F := [f176,f123,f0,f45,f46,f47,f6]
private theorem s20 : Safe r315 r179 r55 3 := safeCut f156 s16 s19
private def p316 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f6),((3,8),f36),((4,8),f45),((4,6),f36),((4,5),f139)],5,f275⟩
private def v317 : List Dual := [d38,d92,d65,d92,d11]
private theorem s21 : Safe r315 r96 r55 4 := safeMove p316 v317 (by decide +kernel) s20
private def r318 : List F := [f123,f0,f45,f46,f47,f6]
private theorem s22 : Safe r318 r96 r55 4 := safeCut f97 s7 s21
private def r319 : List F := [f0,f45,f46,f47,f6]
private theorem s23 : Safe r319 r96 r55 4 := safeCut f1 s3 s22
private def f320 : F := ⟨-1,0,1,-1,0,0⟩
private def f321 : F := ⟨-2,0,1,-1,0,0⟩
private def f322 : F := ⟨0,-1,1,-2,0,0⟩
private def f323 : F := ⟨0,0,1,-1,0,0⟩
private def f324 : F := ⟨0,1,0,1,0,0⟩
private def p325 : Plan := ⟨[((0,9),f4),((1,9),f323),((2,8),f324),((4,7),f36)],5,f36⟩
private def d326 : Dual := (1,[(4,1),(6,1)])
private def d327 : Dual := (1,[(4,2)])
private def d328 : Dual := (1,[(1,3),(4,1)])
private def v329 : List Dual := [d65,d110,d38,d326,d11,d11,d326,d327,d328]
private def f330 : F := ⟨1,0,1,-1,0,0⟩
private def f331 : F := ⟨0,1,0,2,0,0⟩
private def p332 : Plan := ⟨[((1,9),f330),((2,8),f4),((3,8),f320),((3,6),f331)],6,f323⟩
private def v333 : List Dual := [d65,d34,d110,d65,d58]
private def f334 : F := ⟨1,1,-1,3,0,0⟩
private def f335 : F := ⟨2,0,-1,1,0,0⟩
private def p336 : Plan := ⟨[((1,9),f323),((2,8),f40),((3,8),f320),((3,6),f334),((4,6),f320),((5,6),f320)],6,f335⟩
private def v337 : List Dual := [d65,d34,d326,d34,d34,d92]
private def t24 : Tree := (.step p325 v329 (.step p332 v333 (.step p336 v337 (.endAt d31))))
private def f338 : F := ⟨-2,0,1,0,0,0⟩
private def r339 : List F := [f322,f321,f320,f338,f45,f46,f47,f6]
private def f340 : F := ⟨5,0,-1,2,0,0⟩
private def r341 : List F := [f4,f323,f324,f26,f36,f36,f26,f324,f323,f340]
private theorem s24 : Safe r339 r341 r55 3 := checks_sound t24 (by decide +kernel)
private def f342 : F := ⟨0,1,-1,2,0,0⟩
private def p343 : Plan := ⟨[((0,9),f4),((1,9),f323),((2,8),f323),((2,7),f342),((4,7),f36)],5,f36⟩
private def v344 : List Dual := [d65,d65,d11,d38,d58,d327,d328]
private def f345 : F := ⟨0,-1,2,-3,0,0⟩
private def f346 : F := ⟨-1,-1,2,-3,0,0⟩
private def f347 : F := ⟨0,-2,3,-5,0,0⟩
private def p348 : Plan := ⟨[((1,9),f330),((2,8),f4),((3,8),f320),((3,6),f36),((4,6),f342),((5,6),f342)],6,f347⟩
private def d349 : Dual := (1,[(0,2),(6,1)])
private def v350 : List Dual := [d92,d43,d110,d65,d65,d349,d67]
private def p351 : Plan := ⟨[((0,8),f4),((1,8),f7),((2,8),f4),((2,7),f342),((3,6),f5),((4,5),f320)],5,f26⟩
private def d352 : Dual := (1,[(2,2),(6,1)])
private def v353 : List Dual := [d164,d65,d43,d349,d352]
private def d354 : Dual := (1,[(12,1)])
private def p355 : Plan := ⟨[((1,9),f330),((2,8),f4),((3,8),f320),((3,6),f36),((4,6),f342)],5,f342⟩
private def d356 : Dual := (1,[(6,1),(8,1)])
private def v357 : List Dual := [d92,d43,d110,d65,d356,d34,d11,d67]
private def f358 : F := ⟨1,-1,2,-3,0,0⟩
private def f359 : F := ⟨1,-1,2,-2,0,0⟩
private def f360 : F := ⟨2,1,-3,4,0,0⟩
private def p361 : Plan := ⟨[((1,9),f342),((1,8),f358),((2,8),f342),((3,7),f342),((3,6),f359),((4,6),f320),((5,6),f320)],6,f360⟩
private def d362 : Dual := (1,[(0,1),(6,1)])
private def v363 : List Dual := [d65,d34,d65,d65,d34,d43,d43,d362]
private def f364 : F := ⟨0,1,-2,3,0,0⟩
private def p365 : Plan := ⟨[((1,9),f330),((2,8),f4),((3,8),f320),((3,6),f36),((4,6),f323),((4,5),f364)],5,f323⟩
private def v366 : List Dual := [d43,d65,d10,d43,d11,d43,d12]
private def p367 : Plan := ⟨[((0,9),f4),((1,9),f320),((1,8),f364),((2,8),f330),((3,7),f323),((3,6),f51),((4,6),f320),((5,6),f320)],6,f335⟩
private def v368 : List Dual := [d65,d11,d43,d43,d65,d65,d38]
private def t25 : Tree := (.step p343 v344 (.cut f345 (.cut f346 (.step p348 v350 (.step p351 v353 (.endAt d354))) (.step p355 v357 (.step p361 v363 (.endAt d10)))) (.step p365 v366 (.step p367 v368 (.endAt d354)))))
private def f369 : F := ⟨-1,1,-1,2,0,0⟩
private def r370 : List F := [f369,f321,f320,f338,f45,f46,f47,f6]
private theorem s25 : Safe r370 r341 r55 3 := checks_sound t25 (by decide +kernel)
private def r371 : List F := [f321,f320,f338,f45,f46,f47,f6]
private theorem s26 : Safe r371 r341 r55 3 := safeCut f322 s24 s25
private def f372 : F := ⟨4,0,-1,2,0,0⟩
private def p373 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f6),((3,8),f36),((4,6),f51),((5,6),f320)],5,f372⟩
private def v374 : List Dual := [d38,d92,d11,d43,d43,d65]
private theorem s27 : Safe r371 r96 r55 4 := safeMove p373 v374 (by decide +kernel) s26
private def f375 : F := ⟨2,-1,0,0,0,0⟩
private def f376 : F := ⟨1,1,-2,1,0,0⟩
private def p377 : Plan := ⟨[((1,9),f100),((2,9),f7),((4,8),f4),((4,7),f46),((5,7),f36)],7,f376⟩
private def d378 : Dual := (1,[(1,1),(4,1),(6,1)])
private def v379 : List Dual := [d10,d43,d38,d378,d11,d10]
private def p380 : Plan := ⟨[((1,8),f100),((2,7),f108),((3,6),f46),((4,5),f4)],5,f26⟩
private def d381 : Dual := (1,[(0,1),(2,1),(3,1)])
private def v382 : List Dual := [d10,d43,d378,d381]
private def p383 : Plan := ⟨[((0,8),f4),((2,7),f40),((3,7),f4),((3,6),f46),((4,5),f108)],5,f26⟩
private def v384 : List Dual := [d43,d10]
private def t28 : Tree := (.step p377 v379 (.step p380 v382 (.step p383 v384 (.endAt d110))))
private def f385 : F := ⟨1,0,-1,1,0,0⟩
private def r386 : List F := [f375,f385,f320,f338,f45,f46,f47,f6]
private def r387 : List F := [f26,f100,f7,f26,f36,f36,f26,f324,f4,f126]
private theorem s28 : Safe r386 r387 r55 3 := checks_sound t28 (by decide +kernel)
private def f388 : F := ⟨3,-1,0,0,0,0⟩
private def f389 : F := ⟨0,1,-2,1,0,0⟩
private def p390 : Plan := ⟨[((1,9),f100),((2,9),f51),((2,8),f47),((4,7),f36),((5,7),f36)],7,f389⟩
private def d391 : Dual := (1,[(1,1),(2,1),(5,1)])
private def v392 : List Dual := [d34,d10,d10,d391,d11,d34]
private def p393 : Plan := ⟨[((1,8),f100),((2,7),f8),((3,6),f102)],6,f26⟩
private def v394 : List Dual := [d106,d391,d117]
private def p395 : Plan := ⟨[((2,7),f100),((3,6),f102),((4,5),f8)],5,f26⟩
private def f396 : F := ⟨-3,1,0,0,0,0⟩
private def f397 : F := ⟨3,0,-2,1,0,0⟩
private def p398 : Plan := ⟨[((1,9),f100),((2,9),f51),((2,8),f4),((2,7),f396),((4,7),f36),((5,7),f36)],7,f397⟩
private def v399 : List Dual := [d11,d10,d10,d12]
private def p400 : Plan := ⟨[((1,8),f100),((2,7),f8),((3,6),f5),((4,5),f396)],5,f26⟩
private def v401 : List Dual := [d11,d12,d141]
private def f402 : F := ⟨-5,1,0,0,0,0⟩
private def f403 : F := ⟨-4,1,0,0,0,0⟩
private def p404 : Plan := ⟨[((0,8),f4),((1,8),f403),((2,7),f40),((3,7),f4),((3,6),f5),((4,5),f8)],5,f26⟩
private def p405 : Plan := ⟨[((0,8),f4),((2,7),f40),((3,7),f4),((3,6),f5),((4,5),f8)],5,f26⟩
private def t29 : Tree := (.cut f388 (.step p390 v392 (.step p393 v394 (.step p395 v137 (.endAt d31)))) (.step p398 v399 (.step p400 v401 (.cut f402 (.step p404 v148 (.endAt d10)) (.step p405 v150 (.endAt d10))))))
private def r406 : List F := [f396,f385,f320,f338,f45,f46,f47,f6]
private theorem s29 : Safe r406 r387 r55 3 := checks_sound t29 (by decide +kernel)
private def r407 : List F := [f385,f320,f338,f45,f46,f47,f6]
private theorem s30 : Safe r407 r387 r55 3 := safeCut f375 s28 s29
private def p408 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f6),((3,8),f36),((4,6),f51)],5,f95⟩
private def v409 : List Dual := [d38,d92,d34,d11,d43,d65]
private theorem s31 : Safe r407 r96 r55 4 := safeMove p408 v409 (by decide +kernel) s30
private def r410 : List F := [f320,f338,f45,f46,f47,f6]
private theorem s32 : Safe r410 r96 r55 4 := safeCut f321 s27 s31
private def f411 : F := ⟨0,0,2,-1,0,0⟩
private def f412 : F := ⟨-1,0,2,-1,0,0⟩
private def p413 : Plan := ⟨[((0,9),f4),((1,9),f335),((2,9),f411),((2,8),f41),((4,8),f388),((4,7),f161),((5,7),f36)],7,f45⟩
private def d414 : Dual := (2,[(4,1),(6,1)])
private def d415 : Dual := (1,[(4,1),(8,1)])
private def d416 : Dual := (1,[(5,1),(8,1)])
private def v417 : List Dual := [d414,d65,d415,d11,d416,d110,d10]
private def f418 : F := ⟨3,0,-1,0,0,0⟩
private def f419 : F := ⟨-1,0,3,-1,0,0⟩
private def f420 : F := ⟨-4,2,0,1,0,0⟩
private def p421 : Plan := ⟨[((1,9),f418),((1,8),f335),((1,7),f46),((2,7),f419),((3,6),f420),((4,5),f388)],5,f26⟩
private def d422 : Dual := (1,[(3,1),(5,1)])
private def d423 : Dual := (2,[(4,1),(5,1),(8,4)])
private def v424 : List Dual := [d10,d414,d38,d422,d423,d11,d10,d38]
private def f425 : F := ⟨-2,1,0,1,0,0⟩
private def f426 : F := ⟨-5,2,1,1,0,0⟩
private def p427 : Plan := ⟨[((0,8),f4),((2,8),f128),((2,7),f425),((3,6),f426),((4,5),f419)],5,f26⟩
private def d428 : Dual := (2,[(4,1),(5,1),(8,2)])
private def d429 : Dual := (1,[(5,1),(8,2)])
private def v430 : List Dual := [d362,d428,d429,d422,d362,d416,d362,d416]
private def f431 : F := ⟨-1,1,-1,0,0,0⟩
private def p432 : Plan := ⟨[((0,9),f4),((1,9),f335),((2,9),f411),((2,8),f41),((4,7),f36),((5,7),f36)],7,f431⟩
private def v433 : List Dual := [d414,d65,d415,d110,d110,d362,d34,d11]
private def f434 : F := ⟨0,1,-1,0,0,0⟩
private def p435 : Plan := ⟨[((1,9),f434),((1,8),f335),((1,7),f2),((2,7),f419),((3,6),f7)],6,f26⟩
private def v436 : List Dual := [d362,d414,d28,d422,d164,d362,d28]
private def f437 : F := ⟨0,0,1,1,0,0⟩
private def p438 : Plan := ⟨[((2,8),f434),((2,7),f335),((2,6),f2),((3,6),f437),((4,5),f419)],5,f26⟩
private def v439 : List Dual := [d362,d414,d28,d110,d422,d362,d28,d362,d28]
private def t33 : Tree := (.cut f375 (.step p413 v417 (.step p421 v424 (.step p427 v430 (.endAt d31)))) (.step p432 v433 (.step p435 v436 (.step p438 v439 (.endAt d31)))))
private def f440 : F := ⟨0,0,-1,1,0,0⟩
private def r441 : List F := [f388,f412,f411,f440,f338,f45,f46,f47,f6]
private def f442 : F := ⟨3,0,1,0,0,0⟩
private def r443 : List F := [f4,f335,f160,f26,f36,f36,f26,f160,f335,f442]
private theorem s33 : Safe r441 r443 r55 3 := checks_sound t33 (by decide +kernel)
private def p444 : Plan := ⟨[((0,9),f4),((1,9),f335),((2,9),f411),((2,8),f335),((2,7),f396),((4,7),f36),((5,7),f36)],7,f45⟩
private def d445 : Dual := (2,[(3,1),(5,1)])
private def v446 : List Dual := [d445,d34,d445,d11,d10,d10,d38]
private def p447 : Plan := ⟨[((1,9),f418),((1,8),f335),((1,7),f46),((2,7),f419),((3,6),f54),((4,5),f396)],5,f26⟩
private def d448 : Dual := (1,[(2,1),(4,1)])
private def v449 : List Dual := [d38,d445,d92,d448,d11,d38,d92]
private def p450 : Plan := ⟨[((0,8),f4),((1,8),f56),((2,8),f4),((2,7),f335),((3,6),f8),((4,5),f419)],5,f26⟩
private def v451 : List Dual := [d11,d414,d422]
private def f452 : F := ⟨4,-1,0,1,0,0⟩
private def p453 : Plan := ⟨[((0,8),f4),((2,8),f431),((2,7),f452),((3,6),f8),((4,5),f419)],5,f26⟩
private def d454 : Dual := (1,[(1,1),(6,1)])
private def d455 : Dual := (2,[(0,2),(4,1),(6,1)])
private def v456 : List Dual := [d454,d455,d422,d454,d11,d454,d11]
private def t34 : Tree := (.step p444 v446 (.step p447 v449 (.cut f87 (.step p450 v451 (.endAt d31)) (.step p453 v456 (.endAt d31)))))
private def r457 : List F := [f403,f412,f411,f440,f338,f45,f46,f47,f6]
private theorem s34 : Safe r457 r443 r55 3 := checks_sound t34 (by decide +kernel)
private def r458 : List F := [f412,f411,f440,f338,f45,f46,f47,f6]
private theorem s35 : Safe r458 r443 r55 3 := safeCut f388 s33 s34
private def f459 : F := ⟨3,-1,-2,1,0,0⟩
private def f460 : F := ⟨2,-1,-2,1,0,0⟩
private def f461 : F := ⟨-3,1,3,-1,0,0⟩
private def f462 : F := ⟨2,0,-3,1,0,0⟩
private def p463 : Plan := ⟨[((0,9),f4),((1,9),f335),((2,8),f160),((4,8),f459),((4,7),f461),((5,7),f36)],7,f462⟩
private def d464 : Dual := (1,[(3,1),(5,1),(8,1)])
private def d465 : Dual := (1,[(2,1),(6,1)])
private def v466 : List Dual := [d414,d164,d11,d464,d110,d465,d43,d65]
private def f467 : F := ⟨3,0,-3,1,0,0⟩
private def f468 : F := ⟨-4,2,4,-1,0,0⟩
private def p469 : Plan := ⟨[((1,9),f467),((1,8),f335),((1,7),f419),((2,7),f46),((3,6),f468),((4,5),f459)],5,f26⟩
private def d470 : Dual := (1,[(3,1),(7,1),(8,2)])
private def v471 : List Dual := [d465,d414,d422,d38,d470,d11,d465,d422]
private def f472 : F := ⟨5,-1,-5,2,0,0⟩
private def f473 : F := ⟨-2,1,4,-1,0,0⟩
private def f474 : F := ⟨-5,2,7,-2,0,0⟩
private def p475 : Plan := ⟨[((0,8),f4),((2,8),f472),((2,7),f473),((3,6),f474),((4,5),f46)],5,f26⟩
private def d476 : Dual := (1,[(0,1),(2,1),(6,1)])
private def d477 : Dual := (1,[(3,2),(7,2),(8,2)])
private def d478 : Dual := (1,[(3,2),(5,1),(8,1)])
private def v479 : List Dual := [d476,d167,d477,d38,d476,d478,d476,d478]
private def p480 : Plan := ⟨[((0,9),f4),((1,9),f335),((2,8),f160),((4,7),f36),((5,7),f36)],7,f431⟩
private def v481 : List Dual := [d414,d164,d110,d110,d476,d34,d11,d43,d65]
private def f482 : F := ⟨-1,1,2,0,0,0⟩
private def p483 : Plan := ⟨[((1,9),f434),((1,8),f335),((1,7),f2),((2,7),f46),((3,6),f482)],6,f26⟩
private def d484 : Dual := (1,[(1,1),(3,1),(5,1)])
private def v485 : List Dual := [d476,d414,d484,d38,d164,d476,d484]
private def f486 : F := ⟨0,0,3,0,0,0⟩
private def p487 : Plan := ⟨[((2,8),f434),((2,7),f335),((2,6),f2),((3,6),f486),((4,5),f46)],5,f26⟩
private def v488 : List Dual := [d476,d414,d484,d110,d38,d476,d484,d476,d484]
private def t36 : Tree := (.cut f460 (.step p463 v466 (.step p469 v471 (.step p475 v479 (.endAt d31)))) (.step p480 v481 (.step p483 v485 (.step p487 v488 (.endAt d31)))))
private def f489 : F := ⟨0,0,-2,1,0,0⟩
private def r490 : List F := [f459,f489,f411,f440,f338,f45,f46,f47,f6]
private theorem s36 : Safe r490 r443 r55 3 := checks_sound t36 (by decide +kernel)
private def f491 : F := ⟨-3,1,2,-1,0,0⟩
private def p492 : Plan := ⟨[((0,9),f4),((1,9),f335),((2,8),f335),((2,7),f491),((4,7),f36),((5,7),f36)],7,f462⟩
private def v493 : List Dual := [d445,d445,d11,d10,d10,d28,d65,d34]
private def p494 : Plan := ⟨[((1,9),f467),((1,8),f335),((1,7),f419),((2,7),f46),((3,6),f54),((4,5),f491)],5,f26⟩
private def v495 : List Dual := [d28,d445,d448,d92,d11,d28,d448]
private def f496 : F := ⟨1,0,3,0,0,0⟩
private def p497 : Plan := ⟨[((0,8),f4),((1,8),f56),((2,8),f4),((2,7),f335),((3,6),f496),((4,5),f46)],5,f26⟩
private def v498 : List Dual := [d11,d414,d38]
private def p499 : Plan := ⟨[((0,8),f4),((2,8),f431),((2,7),f452),((3,6),f496),((4,5),f46)],5,f26⟩
private def d500 : Dual := (1,[(1,1),(2,1),(6,1)])
private def v501 : List Dual := [d500,d455,d38,d500,d11,d500,d11]
private def t37 : Tree := (.step p492 v493 (.step p494 v495 (.cut f87 (.step p497 v498 (.endAt d31)) (.step p499 v501 (.endAt d31)))))
private def f502 : F := ⟨-4,1,2,-1,0,0⟩
private def r503 : List F := [f502,f489,f411,f440,f338,f45,f46,f47,f6]
private theorem s37 : Safe r503 r443 r55 3 := checks_sound t37 (by decide +kernel)
private def r504 : List F := [f489,f411,f440,f338,f45,f46,f47,f6]
private theorem s38 : Safe r504 r443 r55 3 := safeCut f459 s36 s37
private def r505 : List F := [f411,f440,f338,f45,f46,f47,f6]
private theorem s39 : Safe r505 r443 r55 3 := safeCut f412 s35 s38
private def p506 : Plan := ⟨[((0,9),f4),((1,9),f16),((1,8),f489),((2,8),f160),((4,8),f388),((4,7),f161),((5,7),f36)],7,f45⟩
private def d507 : Dual := (1,[(4,1),(7,1)])
private def v508 : List Dual := [d65,d110,d11,d507,d10,d38]
private def f509 : F := ⟨-1,0,-1,1,0,0⟩
private def p510 : Plan := ⟨[((1,9),f418),((1,8),f16),((1,7),f46),((2,7),f509),((3,6),f286),((4,5),f388)],5,f26⟩
private def d511 : Dual := (3,[(2,2),(3,1),(4,2)])
private def d512 : Dual := (1,[(6,1),(7,2)])
private def v513 : List Dual := [d38,d92,d511,d512,d11,d38,d92]
private def f514 : F := ⟨-2,1,2,0,0,0⟩
private def f515 : F := ⟨-5,2,3,0,0,0⟩
private def p516 : Plan := ⟨[((0,8),f4),((2,8),f128),((2,7),f514),((3,6),f515),((4,5),f509)],5,f26⟩
private def d517 : Dual := (1,[(0,1),(5,1)])
private def d518 : Dual := (1,[(6,2),(7,2)])
private def v519 : List Dual := [d517,d106,d518,d511,d517,d507,d517,d507]
private def p520 : Plan := ⟨[((0,9),f4),((1,9),f16),((1,8),f489),((2,8),f160),((4,7),f36),((5,7),f36)],7,f431⟩
private def v521 : List Dual := [d65,d110,d10,d10,d517,d34,d11]
private def p522 : Plan := ⟨[((1,9),f434),((1,8),f16),((1,7),f2),((2,7),f509),((3,6),f482)],6,f26⟩
private def v523 : List Dual := [d517,d58,d511,d110,d517,d58]
private def p524 : Plan := ⟨[((2,8),f434),((2,7),f16),((2,6),f2),((3,6),f486),((4,5),f509)],5,f26⟩
private def v525 : List Dual := [d517,d58,d10,d511,d517,d58,d517,d58]
private def t40 : Tree := (.cut f375 (.step p506 v508 (.step p510 v513 (.step p516 v519 (.endAt d31)))) (.step p520 v521 (.step p522 v523 (.step p524 v525 (.endAt d31)))))
private def f526 : F := ⟨-1,0,-2,1,0,0⟩
private def r527 : List F := [f388,f526,f440,f338,f45,f46,f47,f6]
private theorem s40 : Safe r527 r443 r55 3 := checks_sound t40 (by decide +kernel)
private def p528 : Plan := ⟨[((0,9),f4),((1,9),f16),((1,8),f489),((2,8),f16),((2,7),f396),((4,7),f36),((5,7),f36)],7,f45⟩
private def v529 : List Dual := [d34,d11,d38,d38,d92]
private def f530 : F := ⟨2,0,2,0,0,0⟩
private def p531 : Plan := ⟨[((1,9),f418),((1,8),f16),((1,7),f46),((2,7),f509),((3,6),f530),((4,5),f396)],5,f26⟩
private def d532 : Dual := (3,[(1,2),(2,1),(3,2)])
private def v533 : List Dual := [d92,d43,d532,d11,d92,d43]
private def p534 : Plan := ⟨[((0,8),f4),((1,8),f56),((2,8),f4),((2,7),f16),((3,6),f496),((4,5),f509)],5,f26⟩
private def v535 : List Dual := [d11,d511]
private def p536 : Plan := ⟨[((0,8),f4),((2,8),f431),((2,7),f77),((3,6),f496),((4,5),f509)],5,f26⟩
private def v537 : List Dual := [d28,d11,d511,d28,d11,d28,d11]
private def t41 : Tree := (.step p528 v529 (.step p531 v533 (.cut f87 (.step p534 v535 (.endAt d31)) (.step p536 v537 (.endAt d31)))))
private def r538 : List F := [f403,f526,f440,f338,f45,f46,f47,f6]
private theorem s41 : Safe r538 r443 r55 3 := checks_sound t41 (by decide +kernel)
private def r539 : List F := [f526,f440,f338,f45,f46,f47,f6]
private theorem s42 : Safe r539 r443 r55 3 := safeCut f388 s40 s41
private def r540 : List F := [f440,f338,f45,f46,f47,f6]
private theorem s43 : Safe r540 r443 r55 3 := safeCut f411 s39 s42
private def p541 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f6),((3,8),f36),((4,6),f36),((4,5),f385)],5,f16⟩
private def v542 : List Dual := [d92,d43,d43,d11,d65,d34]
private theorem s44 : Safe r540 r96 r55 4 := safeMove p541 v542 (by decide +kernel) s43
private def r543 : List F := [f338,f45,f46,f47,f6]
private theorem s45 : Safe r543 r96 r55 4 := safeCut f320 s32 s44
private def r544 : List F := [f45,f46,f47,f6]
theorem closed : Safe r544 r96 r55 4 := safeCut f0 s23 s45
end FiveCert.Chamber.Replay.Gap15Run01Part1

namespace FiveCert.Chamber.Replay.Gap15Run01Part2
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨0,0,0,-1,0,0⟩
private def f1 : F := ⟨2,-1,0,-2,0,0⟩
private def f2 : F := ⟨2,1,-1,1,0,0⟩
private def f3 : F := ⟨1,1,-1,1,0,0⟩
private def f4 : F := ⟨1,0,0,0,0,0⟩
private def f5 : F := ⟨2,0,0,-1,0,0⟩
private def f6 : F := ⟨0,1,0,1,0,0⟩
private def f7 : F := ⟨-2,0,1,0,0,0⟩
private def f8 : F := ⟨0,-1,1,-1,0,0⟩
private def f9 : F := ⟨2,0,0,0,0,0⟩
private def p10 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((3,7),f7),((4,7),f2),((4,6),f8)],5,f9⟩
private def d11 : Dual := (1,[(4,1)])
private def d12 : Dual := (1,[(8,1)])
private def d13 : Dual := (1,[(5,1)])
private def d14 : Dual := (1,[(0,1)])
private def d15 : Dual := (1,[(2,1),(5,1)])
private def d16 : Dual := (1,[(7,1)])
private def d17 : Dual := (1,[(2,1)])
private def d18 : Dual := (1,[(3,3)])
private def v19 : List Dual := [d11,d12,d13,d14,d15,d16,d17,d17,d16,d18]
private def f20 : F := ⟨3,0,0,0,0,0⟩
private def f21 : F := ⟨1,0,0,-1,0,0⟩
private def f22 : F := ⟨1,3,-2,3,0,0⟩
private def f23 : F := ⟨5,-1,-1,-1,0,0⟩
private def p24 : Plan := ⟨[((1,9),f20),((1,8),f21),((3,8),f4),((3,7),f8),((3,6),f22),((4,6),f7),((5,6),f7)],6,f23⟩
private def d25 : Dual := (1,[(3,1)])
private def d26 : Dual := (1,[(0,2),(7,1)])
private def d27 : Dual := (1,[(0,1),(2,2)])
private def v28 : List Dual := [d25,d15,d26,d13,d13,d27,d15,d14]
private def f29 : F := ⟨-1,0,1,0,0,0⟩
private def f30 : F := ⟨-1,0,1,-1,0,0⟩
private def f31 : F := ⟨1,-1,1,-1,0,0⟩
private def f32 : F := ⟨0,0,0,0,0,0⟩
private def p33 : Plan := ⟨[((0,8),f4),((1,8),f29),((2,8),f4),((2,7),f30),((3,6),f22),((4,5),f31)],5,f32⟩
private def d34 : Dual := (2,[(5,1),(6,1)])
private def d35 : Dual := (1,[(4,1),(5,1)])
private def d36 : Dual := (2,[(2,2),(5,1),(6,1)])
private def d37 : Dual := (1,[(5,1),(7,1)])
private def v38 : List Dual := [d34,d35,d26,d36,d27,d37]
private def d39 : Dual := (1,[(18,1)])
private def p40 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((3,7),f7),((4,6),f9)],5,f9⟩
private def d41 : Dual := (1,[(0,1),(7,1)])
private def d42 : Dual := (1,[(1,1),(2,1)])
private def d43 : Dual := (1,[(1,1)])
private def v44 : List Dual := [d11,d12,d13,d41,d42,d43,d14,d17,d16,d18]
private def p45 : Plan := ⟨[((1,9),f20),((1,8),f21),((2,8),f4),((3,7),f6),((4,6),f7)],5,f7⟩
private def v46 : List Dual := [d25,d12,d13,d34,d43,d14,d17,d16]
private def f47 : F := ⟨5,0,-1,0,0,0⟩
private def f48 : F := ⟨-3,0,1,0,0,0⟩
private def f49 : F := ⟨3,1,-1,1,0,0⟩
private def p50 : Plan := ⟨[((1,9),f7),((1,8),f47),((2,8),f7),((2,7),f21),((3,7),f4),((4,7),f48),((4,6),f49)],5,f6⟩
private def v51 : List Dual := [d13,d42,d13,d25,d41,d43,d14,d43]
private def d52 : Dual := (2,[(2,1),(20,1),(27,1)])
private def t0 : Tree := (.cut f3 (.step p10 v19 (.step p24 v28 (.step p33 v38 (.endAt d39)))) (.step p40 v44 (.step p45 v46 (.step p50 v51 (.endAt d52)))))
private def f53 : F := ⟨-2,1,0,0,0,0⟩
private def f54 : F := ⟨-1,1,0,0,0,0⟩
private def r55 : List F := [f2,f1,f0,f21,f48,f29,f53,f54]
private def f56 : F := ⟨3,0,0,2,0,0⟩
private def r57 : List F := [f4,f5,f6,f7,f9,f9,f7,f6,f5,f56]
private def f58 : F := ⟨1,0,0,1,0,0⟩
private def f59 : F := ⟨1,0,1,0,0,0⟩
private def f60 : F := ⟨3,1,0,0,0,0⟩
private def f61 : F := ⟨1,1,0,0,0,0⟩
private def f62 : F := ⟨0,0,1,0,0,0⟩
private def f63 : F := ⟨2,0,0,1,0,0⟩
private def r64 : List F := [f32,f32,f58,f59,f60,f61,f62,f63,f32,f32]
private theorem s0 : Safe r55 r57 r64 3 := checks_sound t0 (by decide +kernel)
private def f65 : F := ⟨-2,-1,1,-1,0,0⟩
private def p66 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((3,7),f6),((3,6),f65),((4,6),f9)],5,f9⟩
private def d67 : Dual := (1,[(6,1)])
private def d68 : Dual := (1,[(2,3)])
private def v69 : List Dual := [d25,d16,d16,d14,d67,d43,d43,d67,d68]
private def f70 : F := ⟨-4,0,1,0,0,0⟩
private def p71 : Plan := ⟨[((1,9),f20),((1,8),f21),((2,8),f4),((3,7),f9),((3,6),f70),((4,6),f6)],5,f6⟩
private def d72 : Dual := (1,[(0,1),(6,1)])
private def v73 : List Dual := [d17,d72,d16,d43,d67]
private def f74 : F := ⟨3,-1,0,-1,0,0⟩
private def p75 : Plan := ⟨[((1,9),f6),((1,8),f74),((2,8),f6),((2,7),f21),((3,7),f48),((4,6),f9)],5,f9⟩
private def d76 : Dual := (2,[(1,1),(5,1),(7,1)])
private def d77 : Dual := (1,[(1,1),(7,1)])
private def d78 : Dual := (1,[(0,1),(2,1)])
private def v79 : List Dual := [d12,d17,d12,d25,d76,d77,d78,d14,d43]
private def d80 : Dual := (2,[(2,1),(27,1)])
private def f81 : F := ⟨-3,-1,1,-1,0,0⟩
private def p82 : Plan := ⟨[((1,9),f6),((1,8),f74),((2,8),f6),((2,7),f21),((3,7),f6),((3,6),f81),((4,6),f9)],5,f9⟩
private def v83 : List Dual := [d12,d17,d12,d25,d12,d14,d16,d17]
private def t1 : Tree := (.step p66 v69 (.step p71 v73 (.cut f49 (.step p75 v79 (.endAt d80)) (.step p82 v83 (.endAt d80)))))
private def r84 : List F := [f81,f1,f0,f21,f48,f29,f53,f54]
private theorem s1 : Safe r84 r57 r64 3 := checks_sound t1 (by decide +kernel)
private def r85 : List F := [f1,f0,f21,f48,f29,f53,f54]
private theorem s2 : Safe r85 r57 r64 3 := safeCut f2 s0 s1
private def f86 : F := ⟨4,0,-1,-1,0,0⟩
private def f87 : F := ⟨3,0,-1,-1,0,0⟩
private def f88 : F := ⟨-2,1,0,2,0,0⟩
private def f89 : F := ⟨-2,0,1,1,0,0⟩
private def p90 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f5),((2,7),f88),((3,7),f7),((4,7),f86),((4,6),f89)],5,f9⟩
private def v91 : List Dual := [d11,d11,d17,d13,d14,d13,d25,d18]
private def f92 : F := ⟨7,0,-2,-3,0,0⟩
private def f93 : F := ⟨-4,1,1,2,0,0⟩
private def p94 : Plan := ⟨[((1,9),f20),((1,8),f21),((3,8),f4),((3,7),f89),((3,6),f92),((4,6),f93)],5,f93⟩
private def d95 : Dual := (1,[(1,2),(4,1)])
private def d96 : Dual := (1,[(6,1),(8,1)])
private def d97 : Dual := (2,[(6,1),(7,1),(8,2)])
private def d98 : Dual := (1,[(3,1),(4,1)])
private def v99 : List Dual := [d11,d67,d95,d96,d97,d67,d43,d14,d98]
private def f100 : F := ⟨7,-1,-1,-2,0,0⟩
private def f101 : F := ⟨-11,1,3,5,0,0⟩
private def f102 : F := ⟨10,-1,-2,-4,0,0⟩
private def f103 : F := ⟨-1,0,1,1,0,0⟩
private def p104 : Plan := ⟨[((1,9),f93),((1,8),f100),((2,8),f93),((2,7),f21),((3,7),f92),((4,7),f101),((4,6),f102)],5,f103⟩
private def d105 : Dual := (1,[(0,1),(1,1)])
private def d106 : Dual := (1,[(3,1),(6,3)])
private def d107 : Dual := (1,[(0,1),(1,2),(4,1)])
private def v108 : List Dual := [d96,d105,d96,d11,d95,d106,d107,d16,d98,d14]
private def d109 : Dual := (2,[(2,1),(23,1),(26,1)])
private def f110 : F := ⟨-3,1,0,1,0,0⟩
private def p111 : Plan := ⟨[((1,9),f20),((1,8),f21),((3,8),f4),((3,7),f89),((3,6),f92),((4,6),f103),((4,5),f110)],5,f103⟩
private def d112 : Dual := (2,[(6,1),(7,1)])
private def v113 : List Dual := [d11,d67,d95,d112,d14,d16,d67,d43]
private def f114 : F := ⟨0,1,-1,0,0,0⟩
private def f115 : F := ⟨0,0,1,1,0,0⟩
private def f116 : F := ⟨-8,0,3,4,0,0⟩
private def p117 : Plan := ⟨[((0,9),f4),((1,9),f89),((1,8),f114),((2,8),f115),((2,7),f21),((3,7),f92),((4,7),f116),((4,6),f92)],5,f103⟩
private def d118 : Dual := (1,[(6,3)])
private def v119 : List Dual := [d67,d105,d16,d11,d95,d118,d95,d16]
private def d120 : Dual := (3,[(0,1),(26,1)])
private def p121 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f5),((2,7),f88),((3,7),f7),((4,6),f9)],5,f9⟩
private def d122 : Dual := (1,[(0,1),(3,1)])
private def v123 : List Dual := [d11,d11,d17,d13,d122,d43,d43,d14,d18]
private def f124 : F := ⟨-6,1,1,3,0,0⟩
private def p125 : Plan := ⟨[((1,9),f20),((1,8),f21),((2,8),f4),((3,7),f5),((4,6),f5),((4,5),f124)],5,f5⟩
private def v126 : List Dual := [d25,d11,d11,d78,d11,d25]
private def f127 : F := ⟨-6,1,1,4,0,0⟩
private def f128 : F := ⟨3,0,0,-1,0,0⟩
private def p129 : Plan := ⟨[((0,9),f4),((1,9),f21),((1,8),f127),((2,8),f128),((2,7),f21),((3,7),f4),((4,7),f21),((4,6),f4)],5,f5⟩
private def v130 : List Dual := [d25,d78,d11,d25,d25,d11]
private def d131 : Dual := (3,[(0,1),(23,1)])
private def t3 : Tree := (.cut f87 (.step p90 v91 (.cut f74 (.step p94 v99 (.step p104 v108 (.endAt d109))) (.step p111 v113 (.step p117 v119 (.endAt d120))))) (.step p121 v123 (.step p125 v126 (.step p129 v130 (.endAt d131)))))
private def f132 : F := ⟨-3,1,0,2,0,0⟩
private def r133 : List F := [f86,f132,f0,f21,f48,f29,f53,f54]
private theorem s3 : Safe r133 r57 r64 3 := checks_sound t3 (by decide +kernel)
private def f134 : F := ⟨-4,0,1,1,0,0⟩
private def p135 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f5),((2,7),f88),((3,7),f5),((3,6),f134),((4,6),f9)],5,f9⟩
private def v136 : List Dual := [d25,d25,d43,d25,d14,d17,d68]
private def f137 : F := ⟨-2,1,0,1,0,0⟩
private def p138 : Plan := ⟨[((1,9),f20),((1,8),f21),((2,8),f4),((3,7),f9),((3,6),f70),((4,6),f9),((4,5),f137)],5,f9⟩
private def v139 : List Dual := [d17,d78,d42]
private def p140 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f137),((2,8),f20),((2,7),f21),((3,7),f48),((4,6),f9)],5,f9⟩
private def d141 : Dual := (1,[(2,1),(3,1)])
private def d142 : Dual := (2,[(1,1),(3,1),(5,1)])
private def d143 : Dual := (1,[(1,1),(3,1)])
private def v144 : List Dual := [d141,d25,d142,d143,d14,d14,d143]
private def d145 : Dual := (3,[(0,1)])
private def f146 : F := ⟨-5,0,1,0,0,0⟩
private def p147 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f137),((2,8),f20),((2,7),f21),((3,7),f9),((3,6),f146),((4,6),f9)],5,f9⟩
private def v148 : List Dual := [d141,d25,d14]
private def t4 : Tree := (.step p135 v136 (.step p138 v139 (.cut f47 (.step p140 v144 (.endAt d145)) (.step p147 v148 (.endAt d145)))))
private def f149 : F := ⟨-5,0,1,1,0,0⟩
private def r150 : List F := [f149,f132,f0,f21,f48,f29,f53,f54]
private theorem s4 : Safe r150 r57 r64 3 := checks_sound t4 (by decide +kernel)
private def r151 : List F := [f132,f0,f21,f48,f29,f53,f54]
private theorem s5 : Safe r151 r57 r64 3 := safeCut f86 s3 s4
private def r152 : List F := [f0,f21,f48,f29,f53,f54]
private theorem s6 : Safe r152 r57 r64 3 := safeCut f1 s2 s5
private def f153 : F := ⟨2,0,0,2,0,0⟩
private def p154 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f54),((3,8),f9),((3,6),f7),((4,6),f58),((5,6),f21)],5,f153⟩
private def v155 : List Dual := [d11,d17,d14]
private def f156 : F := ⟨0,1,0,0,0,0⟩
private def f157 : F := ⟨3,0,0,1,0,0⟩
private def r158 : List F := [f4,f156,f32,f62,f58,f157,f62,f32,f61,f9]
private theorem s7 : Safe r152 r158 r64 4 := safeMove p154 v155 (by decide +kernel) s6
private def f159 : F := ⟨2,-1,0,0,0,0⟩
private def f160 : F := ⟨3,0,-1,0,0,0⟩
private def f161 : F := ⟨-1,1,0,1,0,0⟩
private def f162 : F := ⟨4,-1,0,-1,0,0⟩
private def f163 : F := ⟨-6,1,1,1,0,0⟩
private def p164 : Plan := ⟨[((1,9),f20),((2,9),f161),((3,8),f7),((4,7),f9),((5,7),f137),((5,6),f162)],6,f163⟩
private def d165 : Dual := (1,[(2,1),(6,1)])
private def d166 : Dual := (1,[(2,1),(4,1),(6,1)])
private def v167 : List Dual := [d67,d11,d165,d143,d166,d14,d11,d43,d67]
private def f168 : F := ⟨5,-1,0,-1,0,0⟩
private def f169 : F := ⟨-3,2,0,2,0,0⟩
private def p170 : Plan := ⟨[((0,8),f4),((1,8),f168),((2,8),f4),((2,7),f169),((3,6),f9),((4,5),f7)],5,f32⟩
private def d171 : Dual := (1,[(6,2)])
private def d172 : Dual := (1,[(0,1),(1,1),(3,1)])
private def v173 : List Dual := [d143,d171,d11,d166,d172]
private def f174 : F := ⟨8,-1,-1,-1,0,0⟩
private def p175 : Plan := ⟨[((0,8),f4),((2,8),f7),((2,7),f174),((3,6),f20),((4,5),f169)],5,f32⟩
private def v176 : List Dual := [d11,d172,d171,d11,d14,d11,d14]
private def t8 : Tree := (.step p164 v167 (.step p170 v173 (.step p175 v176 (.endAt d67))))
private def f177 : F := ⟨-1,0,0,1,0,0⟩
private def r178 : List F := [f160,f159,f177,f21,f48,f29,f53,f54]
private def f179 : F := ⟨4,0,0,1,0,0⟩
private def r180 : List F := [f32,f20,f161,f7,f9,f9,f7,f6,f4,f179]
private theorem s8 : Safe r178 r180 r64 3 := checks_sound t8 (by decide +kernel)
private def p181 : Plan := ⟨[((1,9),f20),((2,9),f161),((3,8),f4),((3,7),f48),((4,7),f9),((5,6),f9)],6,f70⟩
private def d182 : Dual := (1,[(9,1)])
private def d183 : Dual := (1,[(3,1),(4,1),(6,1)])
private def v184 : List Dual := [d182,d25,d25,d14,d183,d11,d182]
private def p185 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f161),((3,6),f9),((4,5),f7)],5,f32⟩
private def d186 : Dual := (1,[(0,1),(4,1),(6,1)])
private def v187 : List Dual := [d182,d16,d25,d186]
private def p188 : Plan := ⟨[((0,8),f4),((1,8),f48),((2,8),f4),((2,7),f20),((3,6),f20),((4,5),f161)],5,f32⟩
private def v189 : List Dual := [d25,d182]
private def f190 : F := ⟨-1,-1,1,-1,0,0⟩
private def p191 : Plan := ⟨[((1,9),f20),((2,9),f161),((3,8),f4),((3,7),f48),((4,7),f49),((4,6),f190),((5,6),f9)],6,f110⟩
private def d192 : Dual := (1,[(5,1),(9,1)])
private def v193 : List Dual := [d182,d25,d43,d14,d192,d11,d182]
private def p194 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f7),((3,6),f49),((4,5),f7)],5,f32⟩
private def d195 : Dual := (1,[(4,1),(6,1)])
private def v196 : List Dual := [d16,d43,d16,d192,d195]
private def f197 : F := ⟨4,1,-1,1,0,0⟩
private def p198 : Plan := ⟨[((0,8),f4),((1,8),f48),((2,8),f4),((2,7),f20),((3,6),f197),((4,5),f7)],5,f32⟩
private def v199 : List Dual := [d25,d17,d16]
private def f200 : F := ⟨-6,0,1,0,0,0⟩
private def p201 : Plan := ⟨[((1,9),f20),((2,9),f161),((3,8),f4),((3,7),f48),((4,6),f9),((5,6),f9)],6,f200⟩
private def d202 : Dual := (1,[(0,1),(4,1),(8,1)])
private def v203 : List Dual := [d12,d17,d202,d43,d14,d25,d12]
private def f204 : F := ⟨1,1,0,1,0,0⟩
private def p205 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f204),((4,5),f7)],5,f32⟩
private def d206 : Dual := (1,[(1,1),(3,1),(5,1)])
private def v207 : List Dual := [d67,d202,d206]
private def p208 : Plan := ⟨[((0,8),f4),((1,8),f48),((2,8),f4),((2,7),f20),((3,6),f4),((4,5),f204)],5,f32⟩
private def v209 : List Dual := [d17]
private def t9 : Tree := (.cut f2 (.cut f3 (.step p181 v184 (.step p185 v187 (.step p188 v189 (.endAt d39)))) (.step p191 v193 (.step p194 v196 (.step p198 v199 (.endAt d39))))) (.step p201 v203 (.step p205 v207 (.step p208 v209 (.endAt d39)))))
private def r210 : List F := [f49,f70,f159,f177,f21,f48,f29,f53,f54]
private theorem s9 : Safe r210 r180 r64 3 := checks_sound t9 (by decide +kernel)
private def p211 : Plan := ⟨[((1,9),f20),((2,9),f161),((3,8),f4),((3,7),f6),((3,6),f81),((4,6),f9),((5,6),f9)],6,f110⟩
private def d212 : Dual := (1,[(3,1),(7,1)])
private def v213 : List Dual := [d16,d12,d14,d212,d17,d16]
private def p214 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f204),((3,6),f81),((4,5),f204)],5,f32⟩
private def d215 : Dual := (1,[(2,1),(4,1)])
private def v216 : List Dual := [d14,d212,d215]
private def p217 : Plan := ⟨[((0,8),f4),((1,8),f6),((2,8),f4),((2,7),f20),((3,6),f65),((4,5),f204)],5,f32⟩
private def d218 : Dual := (3,[(0,2),(1,1),(2,1),(4,1)])
private def v219 : List Dual := [d12,d218]
private def t10 : Tree := (.step p211 v213 (.step p214 v216 (.step p217 v219 (.endAt d39))))
private def f220 : F := ⟨-4,-1,1,-1,0,0⟩
private def r221 : List F := [f220,f70,f159,f177,f21,f48,f29,f53,f54]
private theorem s10 : Safe r221 r180 r64 3 := checks_sound t10 (by decide +kernel)
private def r222 : List F := [f70,f159,f177,f21,f48,f29,f53,f54]
private theorem s11 : Safe r222 r180 r64 3 := safeCut f49 s9 s10
private def r223 : List F := [f159,f177,f21,f48,f29,f53,f54]
private theorem s12 : Safe r223 r180 r64 3 := safeCut f160 s8 s11
private def f224 : F := ⟨3,-1,0,0,0,0⟩
private def f225 : F := ⟨0,1,-1,1,0,0⟩
private def f226 : F := ⟨-1,1,-1,1,0,0⟩
private def f227 : F := ⟨2,-1,1,-1,0,0⟩
private def f228 : F := ⟨-4,1,0,1,0,0⟩
private def p229 : Plan := ⟨[((1,9),f20),((2,9),f58),((2,8),f53),((3,7),f7),((4,7),f9),((5,7),f225),((5,6),f227)],6,f228⟩
private def d230 : Dual := (1,[(4,1),(7,1),(8,1)])
private def d231 : Dual := (1,[(5,1),(6,1)])
private def v232 : List Dual := [d13,d12,d14,d230,d231,d11,d13]
private def f233 : F := ⟨3,-1,1,-1,0,0⟩
private def f234 : F := ⟨1,1,-1,2,0,0⟩
private def p235 : Plan := ⟨[((0,8),f4),((1,8),f233),((2,8),f4),((2,7),f234),((3,6),f156),((4,5),f7)],5,f32⟩
private def d236 : Dual := (2,[(4,2),(7,2),(8,1),(9,1)])
private def d237 : Dual := (1,[(11,1)])
private def d238 : Dual := (1,[(4,1),(7,1)])
private def v239 : List Dual := [d236,d165,d237,d12,d231,d238]
private def f240 : F := ⟨6,-1,0,-1,0,0⟩
private def p241 : Plan := ⟨[((0,8),f4),((2,8),f7),((2,7),f240),((3,6),f61),((4,5),f234)],5,f32⟩
private def d242 : Dual := (1,[(0,1),(4,1),(7,1)])
private def v243 : List Dual := [d12,d238,d165,d12,d242,d12,d242]
private def p244 : Plan := ⟨[((1,9),f20),((2,9),f58),((2,8),f53),((3,7),f7),((4,7),f9),((5,6),f9)],6,f70⟩
private def d245 : Dual := (1,[(0,1),(5,1),(6,1)])
private def v246 : List Dual := [d13,d12,d245,d43,d14,d11,d13]
private def p247 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f58),((3,6),f156),((4,5),f7)],5,f32⟩
private def d248 : Dual := (1,[(1,1),(4,1),(7,1)])
private def v249 : List Dual := [d237,d12,d245,d248]
private def p250 : Plan := ⟨[((0,8),f4),((1,8),f48),((2,8),f4),((2,7),f20),((3,6),f61),((4,5),f58)],5,f32⟩
private def v251 : List Dual := [d245]
private def p252 : Plan := ⟨[((1,9),f20),((2,9),f58),((2,8),f53),((3,7),f7),((4,7),f2),((4,6),f8),((5,6),f9)],6,f228⟩
private def v253 : List Dual := [d11,d16,d43,d14,d35,d25,d11]
private def f254 : F := ⟨1,-1,1,0,0,0⟩
private def f255 : F := ⟨0,2,-1,1,0,0⟩
private def p256 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f254),((3,6),f255),((4,5),f7)],5,f32⟩
private def d257 : Dual := (1,[(3,1),(6,1)])
private def v258 : List Dual := [d212,d215,d16,d35,d257]
private def f259 : F := ⟨1,2,-1,1,0,0⟩
private def p260 : Plan := ⟨[((0,8),f4),((1,8),f48),((2,8),f4),((2,7),f20),((3,6),f259),((4,5),f254)],5,f32⟩
private def d261 : Dual := (2,[(0,1),(4,1),(5,1),(7,1)])
private def d262 : Dual := (1,[(2,1),(9,1)])
private def v263 : List Dual := [d261,d262,d212]
private def t13 : Tree := (.cut f225 (.cut f226 (.step p229 v232 (.step p235 v239 (.step p241 v243 (.endAt d39)))) (.step p244 v246 (.step p247 v249 (.step p250 v251 (.endAt d39))))) (.step p252 v253 (.step p256 v258 (.step p260 v263 (.endAt d39)))))
private def f264 : F := ⟨-3,1,0,0,0,0⟩
private def r265 : List F := [f3,f2,f224,f264,f177,f21,f48,f29,f53,f54]
private theorem s13 : Safe r265 r180 r64 3 := checks_sound t13 (by decide +kernel)
private def p266 : Plan := ⟨[((1,9),f20),((2,9),f58),((2,8),f53),((3,7),f7),((4,6),f9),((5,6),f9)],6,f200⟩
private def d267 : Dual := (1,[(0,1),(3,1),(4,1)])
private def v268 : List Dual := [d25,d67,d267,d43,d14,d17,d25]
private def p269 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f157),((3,6),f53),((4,5),f7)],5,f32⟩
private def d270 : Dual := (1,[(1,1),(2,1),(5,1)])
private def v271 : List Dual := [d25,d67,d267,d270]
private def p272 : Plan := ⟨[((0,8),f4),((1,8),f48),((2,8),f4),((2,7),f20),((3,6),f54),((4,5),f157)],5,f32⟩
private def d273 : Dual := (3,[(0,1),(3,1),(4,1),(6,2)])
private def v274 : List Dual := [d273,d12]
private def t14 : Tree := (.step p266 v268 (.step p269 v271 (.step p272 v274 (.endAt d39))))
private def r275 : List F := [f65,f2,f224,f264,f177,f21,f48,f29,f53,f54]
private theorem s14 : Safe r275 r180 r64 3 := checks_sound t14 (by decide +kernel)
private def r276 : List F := [f2,f224,f264,f177,f21,f48,f29,f53,f54]
private theorem s15 : Safe r276 r180 r64 3 := safeCut f3 s13 s14
private def p277 : Plan := ⟨[((1,9),f20),((2,9),f58),((2,8),f53),((3,7),f6),((3,6),f65),((4,6),f9),((5,6),f9)],6,f228⟩
private def v278 : List Dual := [d17,d12,d14,d141,d43,d17]
private def f279 : F := ⟨-4,0,1,-1,0,0⟩
private def p280 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f157),((3,6),f279),((4,5),f6)],5,f32⟩
private def d281 : Dual := (4,[(0,3),(2,3),(4,1),(5,1)])
private def d282 : Dual := (1,[(1,1),(4,1)])
private def v283 : List Dual := [d281,d12,d141,d282]
private def f284 : F := ⟨-3,0,1,-1,0,0⟩
private def p285 : Plan := ⟨[((0,8),f4),((1,8),f161),((2,8),f4),((2,7),f20),((3,6),f284),((4,5),f157)],5,f32⟩
private def d286 : Dual := (2,[(0,1),(2,1),(4,1),(5,1)])
private def v287 : List Dual := [d16,d286]
private def t16 : Tree := (.step p277 v278 (.step p280 v283 (.step p285 v287 (.endAt d39))))
private def r288 : List F := [f81,f224,f264,f177,f21,f48,f29,f53,f54]
private theorem s16 : Safe r288 r180 r64 3 := checks_sound t16 (by decide +kernel)
private def r289 : List F := [f224,f264,f177,f21,f48,f29,f53,f54]
private theorem s17 : Safe r289 r180 r64 3 := safeCut f2 s15 s16
private def f290 : F := ⟨5,0,-1,1,0,0⟩
private def f291 : F := ⟨4,0,-1,1,0,0⟩
private def f292 : F := ⟨3,0,-1,1,0,0⟩
private def f293 : F := ⟨2,0,-1,1,0,0⟩
private def p294 : Plan := ⟨[((1,9),f20),((2,9),f58),((2,8),f4),((2,7),f264),((3,7),f7),((4,7),f9),((5,7),f292),((5,6),f30)],6,f177⟩
private def d295 : Dual := (1,[(7,1),(8,1)])
private def v296 : List Dual := [d11,d12,d14,d295,d67]
private def f297 : F := ⟨0,0,1,-1,0,0⟩
private def f298 : F := ⟨4,0,-1,2,0,0⟩
private def f299 : F := ⟨-5,1,1,0,0,0⟩
private def p300 : Plan := ⟨[((0,8),f4),((1,8),f297),((2,8),f4),((2,7),f298),((3,6),f20),((4,5),f299)],5,f32⟩
private def d301 : Dual := (2,[(7,2),(8,1),(9,1)])
private def d302 : Dual := (1,[(5,1),(8,1)])
private def v303 : List Dual := [d301,d165,d302,d67,d16]
private def f304 : F := ⟨-6,1,1,0,0,0⟩
private def f305 : F := ⟨4,0,0,0,0,0⟩
private def p306 : Plan := ⟨[((0,8),f4),((1,8),f304),((2,8),f4),((2,7),f297),((3,6),f305),((4,5),f298)],5,f32⟩
private def d307 : Dual := (1,[(4,1),(8,1)])
private def v308 : List Dual := [d307,d301,d165]
private def p309 : Plan := ⟨[((1,9),f20),((2,9),f58),((2,8),f4),((2,7),f264),((3,7),f7),((4,7),f9),((5,6),f9)],6,f70⟩
private def v310 : List Dual := [d11,d12,d72,d43,d14]
private def p311 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f58),((3,6),f20),((4,5),f299)],5,f32⟩
private def v312 : List Dual := [d302,d72,d77]
private def p313 : Plan := ⟨[((0,8),f4),((1,8),f304),((2,8),f4),((2,7),f20),((3,6),f305),((4,5),f58)],5,f32⟩
private def v314 : List Dual := [d307]
private def p315 : Plan := ⟨[((1,9),f20),((2,9),f58),((2,8),f4),((2,7),f264),((3,7),f7),((4,7),f290),((4,6),f284),((5,6),f9)],6,f177⟩
private def v316 : List Dual := [d25,d16,d43,d14,d13]
private def f317 : F := ⟨6,0,-1,1,0,0⟩
private def p318 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f7),((3,6),f317),((4,5),f299)],5,f32⟩
private def v319 : List Dual := [d16,d17,d238,d13,d67]
private def f320 : F := ⟨7,0,-1,1,0,0⟩
private def p321 : Plan := ⟨[((0,8),f4),((1,8),f304),((2,8),f4),((2,7),f20),((3,6),f320),((4,5),f7)],5,f32⟩
private def v322 : List Dual := [d212,d17,d16]
private def t18 : Tree := (.cut f292 (.cut f293 (.step p294 v296 (.step p300 v303 (.step p306 v308 (.endAt d39)))) (.step p309 v310 (.step p311 v312 (.step p313 v314 (.endAt d39))))) (.step p315 v316 (.step p318 v319 (.step p321 v322 (.endAt d39)))))
private def f323 : F := ⟨-4,1,0,0,0,0⟩
private def r324 : List F := [f291,f290,f323,f264,f177,f21,f48,f29,f53,f54]
private theorem s18 : Safe r324 r180 r64 3 := checks_sound t18 (by decide +kernel)
private def p325 : Plan := ⟨[((1,9),f20),((2,9),f58),((2,8),f4),((2,7),f264),((3,7),f7),((4,6),f9),((5,6),f9)],6,f200⟩
private def d326 : Dual := (1,[(0,1),(4,1)])
private def v327 : List Dual := [d17,d67,d326,d43,d14]
private def p328 : Plan := ⟨[((0,8),f4),((1,8),f20),((2,8),f4),((2,7),f157),((3,6),f4),((4,5),f299)],5,f32⟩
private def d329 : Dual := (1,[(1,1),(5,1)])
private def v330 : List Dual := [d257,d326,d329]
private def p331 : Plan := ⟨[((0,8),f4),((1,8),f304),((2,8),f4),((2,7),f20),((3,6),f9),((4,5),f157)],5,f32⟩
private def v332 : List Dual := [d165]
private def t19 : Tree := (.step p325 v327 (.step p328 v330 (.step p331 v332 (.endAt d39))))
private def f333 : F := ⟨-5,0,1,-1,0,0⟩
private def r334 : List F := [f333,f290,f323,f264,f177,f21,f48,f29,f53,f54]
private theorem s19 : Safe r334 r180 r64 3 := checks_sound t19 (by decide +kernel)
private def r335 : List F := [f290,f323,f264,f177,f21,f48,f29,f53,f54]
private theorem s20 : Safe r335 r180 r64 3 := safeCut f291 s18 s19
private def p336 : Plan := ⟨[((1,9),f20),((2,9),f58),((2,8),f4),((2,7),f264),((3,7),f157),((3,6),f333),((4,6),f9),((5,6),f9)],6,f177⟩
private def v337 : List Dual := [d43,d14,d25]
private def d338 : Dual := (4,[(0,3),(4,1),(5,1)])
private def v339 : List Dual := [d338,d12,d25,d11]
private def d340 : Dual := (2,[(0,1),(4,1),(5,1)])
private def v341 : List Dual := [d16,d340]
private def t21 : Tree := (.step p336 v337 (.step p280 v339 (.step p285 v341 (.endAt d39))))
private def f342 : F := ⟨-6,0,1,-1,0,0⟩
private def r343 : List F := [f342,f323,f264,f177,f21,f48,f29,f53,f54]
private theorem s21 : Safe r343 r180 r64 3 := checks_sound t21 (by decide +kernel)
private def r344 : List F := [f323,f264,f177,f21,f48,f29,f53,f54]
private theorem s22 : Safe r344 r180 r64 3 := safeCut f290 s20 s21
private def r345 : List F := [f264,f177,f21,f48,f29,f53,f54]
private theorem s23 : Safe r345 r180 r64 3 := safeCut f224 s17 s22
private def r346 : List F := [f177,f21,f48,f29,f53,f54]
private theorem s24 : Safe r346 r180 r64 3 := safeCut f159 s12 s23
private def p347 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f54),((3,8),f9),((3,6),f7),((4,6),f58)],5,f157⟩
private def v348 : List Dual := [d11,d17,d43,d14]
private theorem s25 : Safe r346 r158 r64 4 := safeMove p347 v348 (by decide +kernel) s24
private def r349 : List F := [f21,f48,f29,f53,f54]
theorem closed : Safe r349 r158 r64 4 := safeCut f0 s7 s25
end FiveCert.Chamber.Replay.Gap15Run01Part2

namespace FiveCert.Chamber.Replay.Gap15Run01Part3
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨4,0,0,-1,0,0⟩
private def f1 : F := ⟨3,0,0,-1,0,0⟩
private def f2 : F := ⟨3,-1,0,0,0,0⟩
private def f3 : F := ⟨2,-1,0,0,0,0⟩
private def f4 : F := ⟨5,-1,-1,0,0,0⟩
private def f5 : F := ⟨1,0,0,0,0,0⟩
private def f6 : F := ⟨0,0,0,1,0,0⟩
private def f7 : F := ⟨-3,1,0,1,0,0⟩
private def f8 : F := ⟨-2,0,1,0,0,0⟩
private def f9 : F := ⟨2,0,0,0,0,0⟩
private def f10 : F := ⟨-1,1,0,0,0,0⟩
private def f11 : F := ⟨-5,1,1,0,0,0⟩
private def p12 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f7),((3,8),f8),((4,7),f9),((5,7),f10),((5,6),f2)],6,f11⟩
private def d13 : Dual := (2,[(5,1)])
private def d14 : Dual := (1,[(3,1)])
private def d15 : Dual := (1,[(5,1),(8,1)])
private def d16 : Dual := (1,[(6,1)])
private def d17 : Dual := (1,[(8,1)])
private def d18 : Dual := (1,[(1,1)])
private def d19 : Dual := (1,[(6,1),(8,1)])
private def d20 : Dual := (1,[(0,1)])
private def v21 : List Dual := [d13,d14,d15,d16,d17,d18,d19,d20,d19]
private def f22 : F := ⟨3,-1,0,1,0,0⟩
private def f23 : F := ⟨3,1,0,-1,0,0⟩
private def f24 : F := ⟨-1,1,0,1,0,0⟩
private def f25 : F := ⟨0,0,0,0,0,0⟩
private def p26 : Plan := ⟨[((0,9),f5),((1,8),f22),((2,7),f23),((3,6),f24),((4,5),f8)],5,f25⟩
private def d27 : Dual := (2,[(2,2),(5,1)])
private def d28 : Dual := (1,[(4,1),(8,1)])
private def v29 : List Dual := [d27,d28,d17,d16,d19,d20]
private def p30 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f22),((3,6),f24),((4,5),f23)],5,f25⟩
private def v31 : List Dual := [d16,d27,d17,d28]
private def t0 : Tree := (.step p12 v21 (.step p26 v29 (.step p30 v31 (.endAt d20))))
private def f32 : F := ⟨-2,0,0,1,0,0⟩
private def f33 : F := ⟨-3,0,1,0,0,0⟩
private def f34 : F := ⟨-1,0,1,0,0,0⟩
private def f35 : F := ⟨-2,1,0,0,0,0⟩
private def r36 : List F := [f4,f3,f2,f1,f0,f32,f33,f34,f35,f10]
private def f37 : F := ⟨1,1,0,0,0,0⟩
private def f38 : F := ⟨5,0,0,0,0,0⟩
private def r39 : List F := [f5,f6,f37,f8,f9,f9,f8,f37,f6,f38]
private def f40 : F := ⟨1,0,0,1,0,0⟩
private def f41 : F := ⟨1,0,1,0,0,0⟩
private def f42 : F := ⟨3,1,0,0,0,0⟩
private def f43 : F := ⟨0,0,1,0,0,0⟩
private def f44 : F := ⟨2,0,0,1,0,0⟩
private def r45 : List F := [f25,f25,f40,f41,f42,f37,f43,f44,f25,f25]
private theorem s0 : Safe r36 r39 r45 3 := checks_sound t0 (by decide +kernel)
private def f46 : F := ⟨6,0,-1,0,0,0⟩
private def f47 : F := ⟨5,0,-1,0,0,0⟩
private def f48 : F := ⟨4,0,-1,0,0,0⟩
private def f49 : F := ⟨-4,0,1,0,0,0⟩
private def p50 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f7),((3,8),f2),((3,7),f11),((4,7),f9),((5,6),f9)],6,f49⟩
private def d51 : Dual := (2,[(8,1)])
private def d52 : Dual := (1,[(8,1),(11,1)])
private def d53 : Dual := (1,[(4,1)])
private def d54 : Dual := (1,[(3,1),(4,1)])
private def v55 : List Dual := [d51,d16,d52,d53,d14,d54,d20,d54]
private def p56 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f0),((3,6),f24),((4,5),f8)],5,f25⟩
private def d57 : Dual := (1,[(11,1)])
private def d58 : Dual := (1,[(9,1)])
private def v59 : List Dual := [d16,d57,d58,d54,d20]
private def p60 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f44),((3,6),f24),((4,5),f0)],5,f25⟩
private def v61 : List Dual := [d58,d57,d16]
private def p62 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f7),((3,8),f2),((3,7),f11),((4,7),f46),((4,6),f49),((5,6),f9)],6,f25⟩
private def v63 : List Dual := [d51,d16,d52,d53,d14,d18,d20]
private def f64 : F := ⟨0,0,1,-1,0,0⟩
private def f65 : F := ⟨3,1,-1,1,0,0⟩
private def p66 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f64),((3,6),f65),((4,5),f8)],5,f25⟩
private def d67 : Dual := (1,[(3,1),(4,1),(6,1)])
private def d68 : Dual := (1,[(2,1),(8,1),(11,1)])
private def v69 : List Dual := [d67,d68,d58]
private def p70 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f44),((3,6),f65),((4,5),f64)],5,f25⟩
private def v71 : List Dual := [d58,d68,d67]
private def f72 : F := ⟨-6,0,1,0,0,0⟩
private def p73 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f7),((3,8),f2),((3,7),f11),((4,6),f9),((5,6),f9)],6,f72⟩
private def d74 : Dual := (2,[(7,1)])
private def d75 : Dual := (1,[(5,1)])
private def d76 : Dual := (1,[(7,1),(10,1)])
private def d77 : Dual := (1,[(2,1)])
private def v78 : List Dual := [d74,d75,d76,d14,d77,d20,d18,d20]
private def f79 : F := ⟨6,0,0,-1,0,0⟩
private def p80 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f79),((3,6),f7),((4,5),f8)],5,f25⟩
private def v81 : List Dual := [d16,d76,d17,d20,d18]
private def p82 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f44),((3,6),f7),((4,5),f79)],5,f25⟩
private def v83 : List Dual := [d17,d76,d16]
private def t1 : Tree := (.cut f47 (.cut f48 (.step p50 v55 (.step p56 v59 (.step p60 v61 (.endAt d20)))) (.step p62 v63 (.step p66 v69 (.step p70 v71 (.endAt d20))))) (.step p73 v78 (.step p80 v81 (.step p82 v83 (.endAt d20)))))
private def f84 : F := ⟨-6,1,1,0,0,0⟩
private def r85 : List F := [f46,f84,f3,f2,f1,f0,f32,f33,f34,f35,f10]
private theorem s1 : Safe r85 r39 r45 3 := checks_sound t1 (by decide +kernel)
private def p86 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f7),((3,8),f2),((3,7),f37),((3,6),f72),((4,6),f9),((5,6),f9)],6,f25⟩
private def d87 : Dual := (2,[(6,1)])
private def d88 : Dual := (1,[(6,1),(9,1)])
private def v89 : List Dual := [d87,d53,d88,d77,d20]
private def f90 : F := ⟨-9,1,1,1,0,0⟩
private def f91 : F := ⟨4,0,0,0,0,0⟩
private def p92 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f79),((3,6),f90),((4,5),f91)],5,f25⟩
private def d93 : Dual := (3,[(0,2),(1,1),(6,3),(9,2)])
private def v94 : List Dual := [d75,d93]
private def p95 : Plan := ⟨[((0,9),f5),((1,8),f91),((2,7),f44),((3,6),f90),((4,5),f79)],5,f25⟩
private def v96 : List Dual := [d93,d75]
private def t2 : Tree := (.step p86 v89 (.step p92 v94 (.step p95 v96 (.endAt d20))))
private def f97 : F := ⟨-7,0,1,0,0,0⟩
private def r98 : List F := [f97,f84,f3,f2,f1,f0,f32,f33,f34,f35,f10]
private theorem s2 : Safe r98 r39 r45 3 := checks_sound t2 (by decide +kernel)
private def r99 : List F := [f84,f3,f2,f1,f0,f32,f33,f34,f35,f10]
private theorem s3 : Safe r99 r39 r45 3 := safeCut f46 s1 s2
private def r100 : List F := [f3,f2,f1,f0,f32,f33,f34,f35,f10]
private theorem s4 : Safe r100 r39 r45 3 := safeCut f4 s0 s3
private def f101 : F := ⟨3,1,-1,0,0,0⟩
private def f102 : F := ⟨2,1,-1,0,0,0⟩
private def f103 : F := ⟨1,1,-1,0,0,0⟩
private def f104 : F := ⟨0,1,-1,0,0,0⟩
private def f105 : F := ⟨1,-1,1,0,0,0⟩
private def f106 : F := ⟨-3,1,0,0,0,0⟩
private def p107 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f7),((3,7),f8),((4,7),f9),((5,7),f103),((5,6),f105)],6,f106⟩
private def d108 : Dual := (1,[(5,1),(9,1)])
private def v109 : List Dual := [d51,d16,d52,d58,d20,d108,d53,d75,d53]
private def f110 : F := ⟨1,-1,1,1,0,0⟩
private def f111 : F := ⟨5,1,-1,-1,0,0⟩
private def p112 : Plan := ⟨[((0,9),f5),((1,8),f110),((2,7),f111),((3,6),f24),((4,5),f8)],5,f25⟩
private def d113 : Dual := (1,[(1,1),(6,1)])
private def v114 : List Dual := [d108,d113,d57,d58,d53,d75]
private def p115 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f110),((3,6),f24),((4,5),f111)],5,f25⟩
private def v116 : List Dual := [d58,d108,d57,d113]
private def p117 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f7),((3,7),f8),((4,7),f9),((5,6),f9)],6,f49⟩
private def d118 : Dual := (1,[(0,1),(4,1)])
private def v119 : List Dual := [d51,d16,d52,d58,d118,d18,d20,d75,d53]
private def d120 : Dual := (1,[(1,1),(5,1)])
private def v121 : List Dual := [d16,d57,d58,d118,d120]
private def f122 : F := ⟨-1,-1,1,0,0,0⟩
private def p123 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f7),((3,7),f8),((4,7),f101),((4,6),f122),((5,6),f9)],6,f106⟩
private def v124 : List Dual := [d74,d75,d76,d17,d18,d20,d14,d53,d14]
private def f125 : F := ⟨3,-1,1,-1,0,0⟩
private def f126 : F := ⟨0,2,-1,1,0,0⟩
private def p127 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f125),((3,6),f126),((4,5),f8)],5,f25⟩
private def d128 : Dual := (2,[(0,1),(4,1),(5,2),(8,1)])
private def d129 : Dual := (1,[(2,1),(7,1),(10,1)])
private def v130 : List Dual := [d128,d129,d17,d14,d53]
private def p131 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f44),((3,6),f126),((4,5),f125)],5,f25⟩
private def v132 : List Dual := [d17,d129,d128]
private def t5 : Tree := (.cut f103 (.cut f104 (.step p107 v109 (.step p112 v114 (.step p115 v116 (.endAt d20)))) (.step p117 v119 (.step p56 v121 (.step p60 v61 (.endAt d20))))) (.step p123 v124 (.step p127 v130 (.step p131 v132 (.endAt d20)))))
private def r133 : List F := [f102,f101,f106,f2,f1,f0,f32,f33,f34,f35,f10]
private theorem s5 : Safe r133 r39 r45 3 := checks_sound t5 (by decide +kernel)
private def p134 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f7),((3,7),f8),((4,6),f9),((5,6),f9)],6,f72⟩
private def d135 : Dual := (1,[(7,1)])
private def d136 : Dual := (1,[(0,1),(2,1)])
private def v137 : List Dual := [d87,d53,d88,d135,d136,d18,d20,d14,d77]
private def d138 : Dual := (1,[(1,1),(3,1)])
private def v139 : List Dual := [d75,d88,d135,d136,d138]
private def v140 : List Dual := [d135,d88,d75]
private def t6 : Tree := (.step p134 v137 (.step p80 v139 (.step p82 v140 (.endAt d20))))
private def f141 : F := ⟨-3,-1,1,0,0,0⟩
private def r142 : List F := [f141,f101,f106,f2,f1,f0,f32,f33,f34,f35,f10]
private theorem s6 : Safe r142 r39 r45 3 := checks_sound t6 (by decide +kernel)
private def r143 : List F := [f101,f106,f2,f1,f0,f32,f33,f34,f35,f10]
private theorem s7 : Safe r143 r39 r45 3 := safeCut f102 s5 s6
private def p144 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f7),((3,7),f37),((3,6),f141),((4,6),f9),((5,6),f9)],6,f106⟩
private def v145 : List Dual := [d13,d14,d15,d20,d18,d77,d18]
private def f146 : F := ⟨-6,0,1,1,0,0⟩
private def p147 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f79),((3,6),f146),((4,5),f37)],5,f25⟩
private def d148 : Dual := (2,[(0,1),(1,1),(5,2),(6,1)])
private def v149 : List Dual := [d53,d148,d18,d77]
private def p150 : Plan := ⟨[((0,9),f5),((1,8),f37),((2,7),f44),((3,6),f146),((4,5),f79)],5,f25⟩
private def v151 : List Dual := [d148,d53]
private def t8 : Tree := (.step p144 v145 (.step p147 v149 (.step p150 v151 (.endAt d20))))
private def f152 : F := ⟨-4,-1,1,0,0,0⟩
private def r153 : List F := [f152,f106,f2,f1,f0,f32,f33,f34,f35,f10]
private theorem s8 : Safe r153 r39 r45 3 := checks_sound t8 (by decide +kernel)
private def r154 : List F := [f106,f2,f1,f0,f32,f33,f34,f35,f10]
private theorem s9 : Safe r154 r39 r45 3 := safeCut f101 s7 s8
private def r155 : List F := [f2,f1,f0,f32,f33,f34,f35,f10]
private theorem s10 : Safe r155 r39 r45 3 := safeCut f3 s4 s9
private def f156 : F := ⟨3,0,-1,0,0,0⟩
private def p157 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f6),((2,7),f106),((3,7),f8),((4,7),f9),((5,7),f48),((5,6),f8)],6,f25⟩
private def v158 : List Dual := [d74,d75,d74,d53,d17,d20,d17]
private def f159 : F := ⟨-2,0,1,1,0,0⟩
private def f160 : F := ⟨8,0,-1,-1,0,0⟩
private def p161 : Plan := ⟨[((0,9),f5),((1,8),f159),((2,7),f160),((3,6),f44),((4,5),f11)],5,f25⟩
private def d162 : Dual := (2,[(4,1),(8,2),(10,1)])
private def v163 : List Dual := [d17,d120,d162]
private def p164 : Plan := ⟨[((0,9),f5),((1,8),f11),((2,7),f159),((3,6),f44),((4,5),f160)],5,f25⟩
private def v165 : List Dual := [d162,d17,d120]
private def p166 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f6),((2,7),f106),((3,7),f8),((4,7),f9),((5,6),f9)],6,f49⟩
private def v167 : List Dual := [d74,d75,d74,d53,d17,d20,d18,d20]
private def p168 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f0),((3,6),f44),((4,5),f11)],5,f25⟩
private def v169 : List Dual := [d75,d162,d20,d18]
private def p170 : Plan := ⟨[((0,9),f5),((1,8),f11),((2,7),f44),((3,6),f44),((4,5),f0)],5,f25⟩
private def v171 : List Dual := [d162,d75]
private def p172 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f6),((2,7),f106),((3,7),f8),((4,7),f46),((4,6),f49),((5,6),f9)],6,f25⟩
private def v173 : List Dual := [d87,d53,d87,d14,d135,d18,d20]
private def f174 : F := ⟨6,0,-1,1,0,0⟩
private def p175 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f64),((3,6),f174),((4,5),f11)],5,f25⟩
private def d176 : Dual := (2,[(0,1),(4,2),(7,1)])
private def d177 : Dual := (2,[(2,2),(6,1)])
private def d178 : Dual := (2,[(3,1),(7,2),(9,1)])
private def v179 : List Dual := [d176,d177,d178]
private def p180 : Plan := ⟨[((0,9),f5),((1,8),f11),((2,7),f44),((3,6),f174),((4,5),f64)],5,f25⟩
private def v181 : List Dual := [d178,d177,d176]
private def t11 : Tree := (.cut f48 (.cut f156 (.step p157 v158 (.step p161 v163 (.step p164 v165 (.endAt d20)))) (.step p166 v167 (.step p168 v169 (.step p170 v171 (.endAt d20))))) (.step p172 v173 (.step p175 v179 (.step p180 v181 (.endAt d20)))))
private def f182 : F := ⟨-4,1,0,0,0,0⟩
private def r183 : List F := [f47,f46,f182,f1,f0,f32,f33,f34,f35,f10]
private theorem s11 : Safe r183 r39 r45 3 := checks_sound t11 (by decide +kernel)
private def p184 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f6),((2,7),f106),((3,7),f8),((4,6),f9),((5,6),f9)],6,f72⟩
private def v185 : List Dual := [d13,d14,d13,d77,d16,d20,d18,d20]
private def p186 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f79),((3,6),f6),((4,5),f11)],5,f25⟩
private def d187 : Dual := (2,[(2,1),(6,2),(8,1)])
private def v188 : List Dual := [d53,d13,d187,d20,d18]
private def p189 : Plan := ⟨[((0,9),f5),((1,8),f11),((2,7),f44),((3,6),f6),((4,5),f79)],5,f25⟩
private def v190 : List Dual := [d187,d13,d53]
private def t12 : Tree := (.step p184 v185 (.step p186 v188 (.step p189 v190 (.endAt d20))))
private def r191 : List F := [f72,f46,f182,f1,f0,f32,f33,f34,f35,f10]
private theorem s12 : Safe r191 r39 r45 3 := checks_sound t12 (by decide +kernel)
private def r192 : List F := [f46,f182,f1,f0,f32,f33,f34,f35,f10]
private theorem s13 : Safe r192 r39 r45 3 := safeCut f47 s11 s12
private def p193 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,9),f0),((2,8),f6),((2,7),f106),((3,7),f91),((3,6),f72),((4,6),f9),((5,6),f9)],6,f25⟩
private def d194 : Dual := (2,[(4,1)])
private def v195 : List Dual := [d194,d77,d194,d18,d20]
private def d196 : Dual := (2,[(0,1),(4,2),(5,1)])
private def v197 : List Dual := [d14,d196]
private def v198 : List Dual := [d196,d14]
private def t14 : Tree := (.step p193 v195 (.step p147 v197 (.step p150 v198 (.endAt d20))))
private def r199 : List F := [f97,f182,f1,f0,f32,f33,f34,f35,f10]
private theorem s14 : Safe r199 r39 r45 3 := checks_sound t14 (by decide +kernel)
private def r200 : List F := [f182,f1,f0,f32,f33,f34,f35,f10]
private theorem s15 : Safe r200 r39 r45 3 := safeCut f46 s13 s14
private def r201 : List F := [f1,f0,f32,f33,f34,f35,f10]
private theorem s16 : Safe r201 r39 r45 3 := safeCut f2 s10 s15
private def f202 : F := ⟨-1,-1,0,1,0,0⟩
private def f203 : F := ⟨-2,-1,0,1,0,0⟩
private def f204 : F := ⟨1,-1,-1,1,0,0⟩
private def p205 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f37),((3,8),f8),((4,7),f9),((5,7),f10),((5,6),f2)],6,f11⟩
private def d206 : Dual := (1,[(1,1),(4,1)])
private def d207 : Dual := (1,[(4,1),(6,1),(8,1)])
private def v208 : List Dual := [d13,d16,d17,d206,d19,d20,d207,d53,d14]
private def p209 : Plan := ⟨[((0,9),f5),((1,8),f22),((2,7),f10),((3,6),f42),((4,5),f8)],5,f25⟩
private def v210 : List Dual := [d77,d17,d16,d19,d118]
private def p211 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f22),((3,6),f42),((4,5),f10)],5,f25⟩
private def v212 : List Dual := [d16,d77,d17]
private def t17 : Tree := (.step p205 v208 (.step p209 v210 (.step p211 v212 (.endAt d20))))
private def f213 : F := ⟨-4,0,0,1,0,0⟩
private def r214 : List F := [f204,f203,f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s17 : Safe r214 r39 r45 3 := checks_sound t17 (by decide +kernel)
private def f215 : F := ⟨2,0,-1,1,0,0⟩
private def f216 : F := ⟨1,0,-1,1,0,0⟩
private def f217 : F := ⟨0,0,-1,1,0,0⟩
private def f218 : F := ⟨-1,1,1,-1,0,0⟩
private def p219 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f37),((3,8),f202),((3,7),f218),((4,7),f9),((5,6),f9)],6,f49⟩
private def d220 : Dual := (1,[(3,1),(4,1),(7,1)])
private def v221 : List Dual := [d51,d53,d14,d54,d20,d220,d135,d16]
private def p222 : Plan := ⟨[((0,9),f5),((1,8),f44),((3,6),f42),((4,5),f8)],5,f25⟩
private def d223 : Dual := (1,[(0,1),(7,1)])
private def v224 : List Dual := [d58,d54,d223]
private def p225 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f44),((3,6),f42)],6,f25⟩
private def v226 : List Dual := [d58]
private def p227 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f37),((3,8),f202),((3,7),f218),((4,7),f215),((4,6),f64),((5,6),f9)],6,f213⟩
private def v228 : List Dual := [d51,d53,d14,d18,d20,d16,d135,d16]
private def v229 : List Dual := [d20,d77,d58,d16,d135]
private def v230 : List Dual := [d58,d77,d20]
private def p231 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f37),((3,8),f202),((3,7),f218),((4,6),f9),((5,6),f9)],6,f72⟩
private def d232 : Dual := (1,[(0,1),(5,1)])
private def v233 : List Dual := [d74,d14,d77,d232,d18,d20,d16,d75]
private def p234 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f9),((3,6),f37),((4,5),f8)],5,f25⟩
private def v235 : List Dual := [d17,d232,d113]
private def p236 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f44),((3,6),f37),((4,5),f9)],5,f25⟩
private def v237 : List Dual := [d17]
private def t18 : Tree := (.cut f216 (.cut f217 (.step p219 v221 (.step p222 v224 (.step p225 v226 (.endAt d20)))) (.step p227 v228 (.step p66 v229 (.step p70 v230 (.endAt d20))))) (.step p231 v233 (.step p234 v235 (.step p236 v237 (.endAt d20)))))
private def f238 : F := ⟨-2,1,1,-1,0,0⟩
private def r239 : List F := [f215,f238,f203,f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s18 : Safe r239 r39 r45 3 := checks_sound t18 (by decide +kernel)
private def f240 : F := ⟨-2,0,1,-1,0,0⟩
private def p241 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f37),((3,8),f202),((3,7),f37),((3,6),f240),((4,6),f9),((5,6),f9)],6,f213⟩
private def v242 : List Dual := [d87,d77,d20,d53,d75,d53]
private def p243 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f9),((3,6),f218),((4,5),f6)],5,f25⟩
private def v244 : List Dual := [d18,d87,d53,d75]
private def p245 : Plan := ⟨[((0,9),f5),((1,8),f6),((2,7),f44),((3,6),f218),((4,5),f9)],5,f25⟩
private def v246 : List Dual := [d87,d18]
private def t19 : Tree := (.step p241 v242 (.step p243 v244 (.step p245 v246 (.endAt d20))))
private def f247 : F := ⟨-3,0,1,-1,0,0⟩
private def r248 : List F := [f247,f238,f203,f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s19 : Safe r248 r39 r45 3 := checks_sound t19 (by decide +kernel)
private def r249 : List F := [f238,f203,f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s20 : Safe r249 r39 r45 3 := safeCut f215 s18 s19
private def r250 : List F := [f203,f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s21 : Safe r250 r39 r45 3 := safeCut f204 s17 s20
private def p251 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f37),((3,7),f8),((4,7),f9),((5,7),f103),((5,6),f105)],6,f106⟩
private def d252 : Dual := (1,[(5,1),(7,1),(9,1)])
private def d253 : Dual := (1,[(4,1),(6,1)])
private def v254 : List Dual := [d51,d58,d20,d252,d253,d75,d53,d135,d16]
private def p255 : Plan := ⟨[((0,9),f5),((1,8),f110),((2,7),f103),((3,6),f42),((4,5),f8)],5,f25⟩
private def d256 : Dual := (1,[(5,1),(7,1)])
private def v257 : List Dual := [d75,d20,d58,d253,d256]
private def p258 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f110),((3,6),f42),((4,5),f103)],5,f25⟩
private def v259 : List Dual := [d58,d75,d20]
private def p260 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f37),((3,7),f8),((4,7),f9),((5,6),f9)],6,f49⟩
private def d261 : Dual := (1,[(0,1),(4,1),(6,1)])
private def v262 : List Dual := [d51,d58,d261,d18,d20,d75,d53,d135,d16]
private def d263 : Dual := (1,[(1,1),(5,1),(7,1)])
private def v264 : List Dual := [d58,d261,d263]
private def p265 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f37),((3,7),f8),((4,7),f101),((4,6),f122),((5,6),f9)],6,f106⟩
private def d266 : Dual := (1,[(3,1),(5,1)])
private def v267 : List Dual := [d74,d17,d18,d20,d266,d53,d14,d16,d75]
private def f268 : F := ⟨4,2,-1,0,0,0⟩
private def p269 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f122),((3,6),f268),((4,5),f8)],5,f25⟩
private def v270 : List Dual := [d20,d77,d17,d266,d253]
private def p271 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f44),((3,6),f268),((4,5),f122)],5,f25⟩
private def v272 : List Dual := [d17,d77,d20]
private def t22 : Tree := (.cut f103 (.cut f104 (.step p251 v254 (.step p255 v257 (.step p258 v259 (.endAt d20)))) (.step p260 v262 (.step p222 v264 (.step p225 v226 (.endAt d20))))) (.step p265 v267 (.step p269 v270 (.step p271 v272 (.endAt d20)))))
private def f273 : F := ⟨1,1,0,-1,0,0⟩
private def r274 : List F := [f102,f101,f273,f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s22 : Safe r274 r39 r45 3 := checks_sound t22 (by decide +kernel)
private def p275 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f37),((3,7),f8),((4,6),f9),((5,6),f9)],6,f72⟩
private def d276 : Dual := (1,[(0,1),(2,1),(4,1)])
private def v277 : List Dual := [d87,d135,d276,d18,d20,d14,d77,d75,d53]
private def d278 : Dual := (1,[(1,1),(3,1),(5,1)])
private def v279 : List Dual := [d135,d276,d278]
private def v280 : List Dual := [d135]
private def t23 : Tree := (.step p275 v277 (.step p234 v279 (.step p236 v280 (.endAt d20))))
private def r281 : List F := [f141,f101,f273,f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s23 : Safe r281 r39 r45 3 := checks_sound t23 (by decide +kernel)
private def r282 : List F := [f101,f273,f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s24 : Safe r282 r39 r45 3 := safeCut f102 s22 s23
private def p283 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f37),((3,7),f37),((3,6),f141),((4,6),f9),((5,6),f9)],6,f106⟩
private def v284 : List Dual := [d13,d20,d138,d77,d18,d53,d14]
private def p285 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f9),((3,6),f8),((4,5),f37)],5,f25⟩
private def d286 : Dual := (1,[(2,1),(4,1)])
private def v287 : List Dual := [d16,d138,d286]
private def p288 : Plan := ⟨[((0,9),f5),((1,8),f37),((2,7),f44),((3,6),f8),((4,5),f9)],5,f25⟩
private def v289 : List Dual := [d16]
private def t25 : Tree := (.step p283 v284 (.step p285 v287 (.step p288 v289 (.endAt d20))))
private def r290 : List F := [f152,f273,f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s25 : Safe r290 r39 r45 3 := checks_sound t25 (by decide +kernel)
private def r291 : List F := [f273,f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s26 : Safe r291 r39 r45 3 := safeCut f101 s24 s25
private def r292 : List F := [f202,f213,f0,f32,f33,f34,f35,f10]
private theorem s27 : Safe r292 r39 r45 3 := safeCut f203 s21 s26
private def f293 : F := ⟨-1,0,-1,1,0,0⟩
private def f294 : F := ⟨2,0,1,-1,0,0⟩
private def p295 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f6),((2,7),f273),((3,7),f8),((4,7),f9),((5,7),f217),((5,6),f294)],6,f213⟩
private def v296 : List Dual := [d74,d74,d53,d17,d20,d19,d75,d16,d75]
private def f297 : F := ⟨2,0,1,0,0,0⟩
private def p298 : Plan := ⟨[((0,9),f5),((1,8),f297),((2,7),f217),((3,6),f44),((4,5),f218)],5,f25⟩
private def d299 : Dual := (2,[(4,1),(6,1),(8,2),(10,1)])
private def v300 : List Dual := [d20,d299,d75,d16]
private def p301 : Plan := ⟨[((0,9),f5),((1,8),f218),((2,7),f297),((3,6),f44),((4,5),f217)],5,f25⟩
private def v302 : List Dual := [d299,d20]
private def p303 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f6),((2,7),f273),((3,7),f8),((4,7),f9),((5,6),f9)],6,f49⟩
private def v304 : List Dual := [d74,d74,d53,d17,d232,d18,d20,d16,d75]
private def p305 : Plan := ⟨[((0,9),f5),((1,8),f44),((3,6),f44),((4,5),f218)],5,f25⟩
private def v306 : List Dual := [d299,d232,d113]
private def p307 : Plan := ⟨[((0,9),f5),((1,8),f218),((2,7),f44),((3,6),f44)],6,f25⟩
private def v308 : List Dual := [d299]
private def p309 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f6),((2,7),f273),((3,7),f8),((4,7),f215),((4,6),f64),((5,6),f9)],6,f213⟩
private def v310 : List Dual := [d87,d87,d14,d135,d18,d20,d53,d75,d53]
private def f311 : F := ⟨2,0,-1,2,0,0⟩
private def p312 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f64),((3,6),f311),((4,5),f218)],5,f25⟩
private def d313 : Dual := (2,[(3,1),(5,1),(7,2),(9,1)])
private def v314 : List Dual := [d20,d177,d313,d53,d75]
private def p315 : Plan := ⟨[((0,9),f5),((1,8),f218),((2,7),f44),((3,6),f311),((4,5),f64)],5,f25⟩
private def v316 : List Dual := [d313,d177,d20]
private def t28 : Tree := (.cut f217 (.cut f293 (.step p295 v296 (.step p298 v300 (.step p301 v302 (.endAt d20)))) (.step p303 v304 (.step p305 v306 (.step p307 v308 (.endAt d20))))) (.step p309 v310 (.step p312 v314 (.step p315 v316 (.endAt d20)))))
private def f317 : F := ⟨0,1,0,-1,0,0⟩
private def r318 : List F := [f216,f215,f317,f213,f0,f32,f33,f34,f35,f10]
private theorem s28 : Safe r318 r39 r45 3 := checks_sound t28 (by decide +kernel)
private def p319 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f6),((2,7),f273),((3,7),f8),((4,6),f9),((5,6),f9)],6,f72⟩
private def d320 : Dual := (1,[(0,1),(3,1)])
private def v321 : List Dual := [d13,d13,d77,d16,d320,d18,d20,d53,d14]
private def p322 : Plan := ⟨[((0,9),f5),((1,8),f44),((2,7),f9),((3,6),f6),((4,5),f218)],5,f25⟩
private def d323 : Dual := (2,[(2,1),(4,1),(6,2),(8,1)])
private def v324 : List Dual := [d13,d323,d320,d206]
private def p325 : Plan := ⟨[((0,9),f5),((1,8),f218),((2,7),f44),((3,6),f6),((4,5),f9)],5,f25⟩
private def v326 : List Dual := [d323,d13]
private def t29 : Tree := (.step p319 v321 (.step p322 v324 (.step p325 v326 (.endAt d20))))
private def r327 : List F := [f240,f215,f317,f213,f0,f32,f33,f34,f35,f10]
private theorem s29 : Safe r327 r39 r45 3 := checks_sound t29 (by decide +kernel)
private def r328 : List F := [f215,f317,f213,f0,f32,f33,f34,f35,f10]
private theorem s30 : Safe r328 r39 r45 3 := safeCut f216 s28 s29
private def p329 : Plan := ⟨[((0,9),f5),((1,9),f6),((2,8),f6),((2,7),f273),((3,7),f6),((3,6),f240),((4,6),f9),((5,6),f9)],6,f213⟩
private def v330 : List Dual := [d194,d194,d18,d194,d20,d77,d14,d77]
private def v331 : List Dual := [d75,d77,d14]
private def v332 : List Dual := [d75]
private def t31 : Tree := (.step p329 v330 (.step p285 v331 (.step p288 v332 (.endAt d20))))
private def r333 : List F := [f247,f317,f213,f0,f32,f33,f34,f35,f10]
private theorem s31 : Safe r333 r39 r45 3 := checks_sound t31 (by decide +kernel)
private def r334 : List F := [f317,f213,f0,f32,f33,f34,f35,f10]
private theorem s32 : Safe r334 r39 r45 3 := safeCut f215 s30 s31
private def r335 : List F := [f213,f0,f32,f33,f34,f35,f10]
private theorem s33 : Safe r335 r39 r45 3 := safeCut f202 s27 s32
private def r336 : List F := [f0,f32,f33,f34,f35,f10]
private theorem s34 : Safe r336 r39 r45 3 := safeCut f1 s16 s33
private def p337 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f37),((3,8),f8),((4,7),f9),((5,7),f10),((5,6),f2)],6,f11⟩
private def v338 : List Dual := [d14,d75,d135,d18,d256,d20,d256]
private def f339 : F := ⟨7,-1,0,0,0,0⟩
private def f340 : F := ⟨-5,1,0,1,0,0⟩
private def p341 : Plan := ⟨[((0,9),f5),((1,8),f339),((2,7),f340),((3,6),f42),((4,5),f8)],5,f25⟩
private def d342 : Dual := (3,[(3,2),(4,1),(7,3)])
private def v343 : List Dual := [d77,d342,d75,d256,d20]
private def p344 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f339),((3,6),f42),((4,5),f340)],5,f25⟩
private def v345 : List Dual := [d75,d77,d342]
private def t35 : Tree := (.step p337 v338 (.step p341 v343 (.step p344 v345 (.endAt d20))))
private def f346 : F := ⟨-5,0,0,1,0,0⟩
private def r347 : List F := [f4,f3,f2,f346,f32,f33,f34,f35,f10]
private theorem s35 : Safe r347 r39 r45 3 := checks_sound t35 (by decide +kernel)
private def p348 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f37),((3,8),f2),((3,7),f11),((4,7),f9),((5,6),f9)],6,f49⟩
private def v349 : List Dual := [d16,d53,d14,d54,d20,d54]
private def f350 : F := ⟨6,0,0,0,0,0⟩
private def p351 : Plan := ⟨[((0,9),f5),((1,8),f350),((2,7),f213),((3,6),f42),((4,5),f8)],5,f25⟩
private def v352 : List Dual := [d16,d17,d54,d20]
private def p353 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f350),((3,6),f42),((4,5),f213)],5,f25⟩
private def v354 : List Dual := [d17,d16]
private def p355 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f37),((3,8),f2),((3,7),f11),((4,7),f46),((4,6),f49),((5,6),f9)],6,f25⟩
private def v356 : List Dual := [d16,d53,d14,d18,d20]
private def f357 : F := ⟨-8,0,1,1,0,0⟩
private def f358 : F := ⟨7,1,-1,0,0,0⟩
private def p359 : Plan := ⟨[((0,9),f5),((1,8),f350),((2,7),f357),((3,6),f358),((4,5),f8)],5,f25⟩
private def v360 : List Dual := [d67,d77,d17]
private def p361 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f350),((3,6),f358),((4,5),f357)],5,f25⟩
private def v362 : List Dual := [d17,d77,d67]
private def p363 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f37),((3,8),f2),((3,7),f11),((4,6),f9),((5,6),f9)],6,f72⟩
private def v364 : List Dual := [d75,d14,d77,d20,d18,d20]
private def p365 : Plan := ⟨[((0,9),f5),((1,8),f350),((2,7),f32),((3,6),f37),((4,5),f8)],5,f25⟩
private def d366 : Dual := (3,[(5,1),(6,2)])
private def v367 : List Dual := [d366,d135,d20,d18]
private def p368 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f350),((3,6),f37),((4,5),f32)],5,f25⟩
private def v369 : List Dual := [d135,d366]
private def t36 : Tree := (.cut f47 (.cut f48 (.step p348 v349 (.step p351 v352 (.step p353 v354 (.endAt d20)))) (.step p355 v356 (.step p359 v360 (.step p361 v362 (.endAt d20))))) (.step p363 v364 (.step p365 v367 (.step p368 v369 (.endAt d20)))))
private def r370 : List F := [f46,f84,f3,f2,f346,f32,f33,f34,f35,f10]
private theorem s36 : Safe r370 r39 r45 3 := checks_sound t36 (by decide +kernel)
private def p371 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f37),((3,8),f2),((3,7),f37),((3,6),f72),((4,6),f9),((5,6),f9)],6,f25⟩
private def v372 : List Dual := [d53,d77,d20]
private def p373 : Plan := ⟨[((0,9),f5),((1,8),f350),((2,7),f32),((3,6),f11),((4,5),f91)],5,f25⟩
private def d374 : Dual := (3,[(4,1),(5,2)])
private def v375 : List Dual := [d374,d18]
private def p376 : Plan := ⟨[((0,9),f5),((1,8),f91),((2,7),f350),((3,6),f11),((4,5),f32)],5,f25⟩
private def v377 : List Dual := [d18,d374]
private def t37 : Tree := (.step p371 v372 (.step p373 v375 (.step p376 v377 (.endAt d20))))
private def r378 : List F := [f97,f84,f3,f2,f346,f32,f33,f34,f35,f10]
private theorem s37 : Safe r378 r39 r45 3 := checks_sound t37 (by decide +kernel)
private def r379 : List F := [f84,f3,f2,f346,f32,f33,f34,f35,f10]
private theorem s38 : Safe r379 r39 r45 3 := safeCut f46 s36 s37
private def r380 : List F := [f3,f2,f346,f32,f33,f34,f35,f10]
private theorem s39 : Safe r380 r39 r45 3 := safeCut f4 s35 s38
private def p381 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f37),((3,7),f8),((4,7),f9),((5,7),f103),((5,6),f105)],6,f106⟩
private def v382 : List Dual := [d16,d17,d20,d15,d53,d75,d53]
private def f383 : F := ⟨5,-1,1,0,0,0⟩
private def f384 : F := ⟨-3,1,-1,1,0,0⟩
private def p385 : Plan := ⟨[((0,9),f5),((1,8),f383),((2,7),f384),((3,6),f42),((4,5),f8)],5,f25⟩
private def v386 : List Dual := [d75,d113,d17,d53,d75]
private def p387 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f383),((3,6),f42),((4,5),f384)],5,f25⟩
private def v388 : List Dual := [d17,d75,d113]
private def p389 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f37),((3,7),f8),((4,7),f9),((5,6),f9)],6,f49⟩
private def v390 : List Dual := [d16,d17,d118,d18,d20,d75,d53]
private def v391 : List Dual := [d16,d17,d118,d120]
private def p392 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f37),((3,7),f8),((4,7),f101),((4,6),f122),((5,6),f9)],6,f106⟩
private def v393 : List Dual := [d75,d135,d18,d20,d14,d53,d14]
private def f394 : F := ⟨-5,-1,1,1,0,0⟩
private def p395 : Plan := ⟨[((0,9),f5),((1,8),f350),((2,7),f394),((3,6),f268),((4,5),f8)],5,f25⟩
private def d396 : Dual := (2,[(0,1),(4,1),(5,2),(7,1)])
private def v397 : List Dual := [d396,d77,d135,d14,d53]
private def p398 : Plan := ⟨[((0,9),f5),((1,8),f8),((2,7),f350),((3,6),f268),((4,5),f394)],5,f25⟩
private def v399 : List Dual := [d135,d77,d396]
private def t40 : Tree := (.cut f103 (.cut f104 (.step p381 v382 (.step p385 v386 (.step p387 v388 (.endAt d20)))) (.step p389 v390 (.step p351 v391 (.step p353 v354 (.endAt d20))))) (.step p392 v393 (.step p395 v397 (.step p398 v399 (.endAt d20)))))
private def r400 : List F := [f102,f101,f106,f2,f346,f32,f33,f34,f35,f10]
private theorem s40 : Safe r400 r39 r45 3 := checks_sound t40 (by decide +kernel)
private def p401 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f37),((3,7),f8),((4,6),f9),((5,6),f9)],6,f72⟩
private def v402 : List Dual := [d53,d16,d136,d18,d20,d14,d77]
private def v403 : List Dual := [d374,d16,d136,d138]
private def v404 : List Dual := [d16,d374]
private def t41 : Tree := (.step p401 v402 (.step p365 v403 (.step p368 v404 (.endAt d20))))
private def r405 : List F := [f141,f101,f106,f2,f346,f32,f33,f34,f35,f10]
private theorem s41 : Safe r405 r39 r45 3 := checks_sound t41 (by decide +kernel)
private def r406 : List F := [f101,f106,f2,f346,f32,f33,f34,f35,f10]
private theorem s42 : Safe r406 r39 r45 3 := safeCut f102 s40 s41
private def p407 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f37),((3,7),f37),((3,6),f141),((4,6),f9),((5,6),f9)],6,f106⟩
private def v408 : List Dual := [d14,d20,d18,d77,d18]
private def p409 : Plan := ⟨[((0,9),f5),((1,8),f350),((2,7),f32),((3,6),f8),((4,5),f37)],5,f25⟩
private def d410 : Dual := (3,[(3,1),(4,2)])
private def v411 : List Dual := [d410,d75,d18,d77]
private def p412 : Plan := ⟨[((0,9),f5),((1,8),f37),((2,7),f350),((3,6),f8),((4,5),f32)],5,f25⟩
private def v413 : List Dual := [d75,d410]
private def t43 : Tree := (.step p407 v408 (.step p409 v411 (.step p412 v413 (.endAt d20))))
private def r414 : List F := [f152,f106,f2,f346,f32,f33,f34,f35,f10]
private theorem s43 : Safe r414 r39 r45 3 := checks_sound t43 (by decide +kernel)
private def r415 : List F := [f106,f2,f346,f32,f33,f34,f35,f10]
private theorem s44 : Safe r415 r39 r45 3 := safeCut f101 s42 s43
private def r416 : List F := [f2,f346,f32,f33,f34,f35,f10]
private theorem s45 : Safe r416 r39 r45 3 := safeCut f3 s39 s44
private def p417 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f91),((2,7),f106),((3,7),f8),((4,7),f9),((5,7),f48),((5,6),f8)],6,f25⟩
private def v418 : List Dual := [d75,d53,d135,d20,d135]
private def p419 : Plan := ⟨[((0,9),f5),((1,8),f297),((2,7),f217),((3,6),f350),((4,5),f11)],5,f25⟩
private def d420 : Dual := (2,[(4,1),(7,2),(9,1)])
private def v421 : List Dual := [d120,d420]
private def p422 : Plan := ⟨[((0,9),f5),((1,8),f11),((2,7),f297),((3,6),f350),((4,5),f217)],5,f25⟩
private def v423 : List Dual := [d420,d120]
private def p424 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f91),((2,7),f106),((3,7),f8),((4,7),f9),((5,6),f9)],6,f49⟩
private def v425 : List Dual := [d75,d53,d135,d20,d18,d20]
private def p426 : Plan := ⟨[((0,9),f5),((1,8),f350),((2,7),f213),((3,6),f350),((4,5),f11)],5,f25⟩
private def v427 : List Dual := [d75,d420,d20,d18]
private def p428 : Plan := ⟨[((0,9),f5),((1,8),f11),((2,7),f350),((3,6),f350),((4,5),f213)],5,f25⟩
private def v429 : List Dual := [d420,d75]
private def p430 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f91),((2,7),f106),((3,7),f8),((4,7),f46),((4,6),f49),((5,6),f9)],6,f25⟩
private def v431 : List Dual := [d53,d14,d16,d18,d20]
private def f432 : F := ⟨10,0,-1,0,0,0⟩
private def p433 : Plan := ⟨[((0,9),f5),((1,8),f350),((2,7),f357),((3,6),f432),((4,5),f11)],5,f25⟩
private def d434 : Dual := (2,[(0,1),(4,2),(6,1)])
private def d435 : Dual := (2,[(3,1),(6,2),(8,1)])
private def v436 : List Dual := [d434,d77,d435]
private def p437 : Plan := ⟨[((0,9),f5),((1,8),f11),((2,7),f350),((3,6),f432),((4,5),f357)],5,f25⟩
private def v438 : List Dual := [d435,d77,d434]
private def t46 : Tree := (.cut f48 (.cut f156 (.step p417 v418 (.step p419 v421 (.step p422 v423 (.endAt d20)))) (.step p424 v425 (.step p426 v427 (.step p428 v429 (.endAt d20))))) (.step p430 v431 (.step p433 v436 (.step p437 v438 (.endAt d20)))))
private def r439 : List F := [f47,f46,f182,f346,f32,f33,f34,f35,f10]
private theorem s46 : Safe r439 r39 r45 3 := checks_sound t46 (by decide +kernel)
private def p440 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f91),((2,7),f106),((3,7),f8),((4,6),f9),((5,6),f9)],6,f72⟩
private def v441 : List Dual := [d14,d77,d75,d20,d18,d20]
private def p442 : Plan := ⟨[((0,9),f5),((1,8),f350),((2,7),f32),((3,6),f91),((4,5),f11)],5,f25⟩
private def d443 : Dual := (2,[(2,1),(5,2),(7,1)])
private def v444 : List Dual := [d410,d443,d20,d18]
private def p445 : Plan := ⟨[((0,9),f5),((1,8),f11),((2,7),f350),((3,6),f91),((4,5),f32)],5,f25⟩
private def v446 : List Dual := [d443,d410]
private def t47 : Tree := (.step p440 v441 (.step p442 v444 (.step p445 v446 (.endAt d20))))
private def r447 : List F := [f72,f46,f182,f346,f32,f33,f34,f35,f10]
private theorem s47 : Safe r447 r39 r45 3 := checks_sound t47 (by decide +kernel)
private def r448 : List F := [f46,f182,f346,f32,f33,f34,f35,f10]
private theorem s48 : Safe r448 r39 r45 3 := safeCut f47 s46 s47
private def p449 : Plan := ⟨[((0,9),f5),((1,9),f91),((1,8),f213),((2,8),f91),((2,7),f106),((3,7),f91),((3,6),f72),((4,6),f9),((5,6),f9)],6,f25⟩
private def v450 : List Dual := [d77,d18,d20]
private def d451 : Dual := (3,[(2,1),(3,2)])
private def v452 : List Dual := [d451,d53]
private def v453 : List Dual := [d53,d451]
private def t49 : Tree := (.step p449 v450 (.step p409 v452 (.step p412 v453 (.endAt d20))))
private def r454 : List F := [f97,f182,f346,f32,f33,f34,f35,f10]
private theorem s49 : Safe r454 r39 r45 3 := checks_sound t49 (by decide +kernel)
private def r455 : List F := [f182,f346,f32,f33,f34,f35,f10]
private theorem s50 : Safe r455 r39 r45 3 := safeCut f46 s48 s49
private def r456 : List F := [f346,f32,f33,f34,f35,f10]
private theorem s51 : Safe r456 r39 r45 3 := safeCut f2 s45 s50
private def r457 : List F := [f32,f33,f34,f35,f10]
private theorem s52 : Safe r457 r39 r45 3 := safeCut f0 s34 s51
private def f458 : F := ⟨-1,0,0,1,0,0⟩
private def p459 : Plan := ⟨[((0,9),f5),((1,9),f5),((1,8),f10),((3,8),f9),((3,6),f8),((4,6),f9),((4,5),f458)],5,f91⟩
private def v460 : List Dual := [d14,d18,d20]
private def f461 : F := ⟨0,1,0,0,0,0⟩
private def f462 : F := ⟨3,0,0,1,0,0⟩
private def r463 : List F := [f5,f461,f25,f43,f40,f462,f43,f25,f37,f9]
theorem closed : Safe r457 r463 r45 4 := safeMove p459 v460 (by decide +kernel) s52
end FiveCert.Chamber.Replay.Gap15Run01Part3

namespace FiveCert.Chamber.Replay.Gap15Run01Part4
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨1,0,0,-1,0,0⟩
private def f1 : F := ⟨0,0,0,-1,0,0⟩
private def f2 : F := ⟨1,0,0,0,0,0⟩
private def f3 : F := ⟨-1,1,0,0,0,0⟩
private def f4 : F := ⟨1,0,0,1,0,0⟩
private def f5 : F := ⟨2,0,0,2,0,0⟩
private def p6 : Plan := ⟨[((0,9),f2),((1,9),f2),((1,8),f3),((4,8),f4),((5,8),f0)],5,f5⟩
private def d7 : Dual := (1,[(3,1)])
private def d8 : Dual := (1,[(0,1)])
private def d9 : Dual := (1,[(2,1)])
private def v10 : List Dual := [d7,d8,d9,d9]
private def f11 : F := ⟨2,-1,0,2,0,0⟩
private def f12 : F := ⟨2,0,0,0,0,0⟩
private def f13 : F := ⟨1,0,0,2,0,0⟩
private def f14 : F := ⟨-1,1,0,-2,0,0⟩
private def f15 : F := ⟨0,0,0,-2,0,0⟩
private def p16 : Plan := ⟨[((1,9),f12),((2,9),f13),((2,8),f14),((4,7),f4),((5,6),f4)],6,f15⟩
private def d17 : Dual := (1,[(1,2),(4,1)])
private def d18 : Dual := (1,[(1,2)])
private def d19 : Dual := (1,[(1,1)])
private def d20 : Dual := (1,[(1,1),(4,1)])
private def d21 : Dual := (1,[(0,1),(1,1)])
private def v22 : List Dual := [d17,d18,d19,d20,d21,d8,d17]
private def f23 : F := ⟨0,1,0,-1,0,0⟩
private def f24 : F := ⟨0,0,0,0,0,0⟩
private def p25 : Plan := ⟨[((0,8),f2),((1,8),f4),((2,8),f2),((2,7),f13),((3,6),f23)],6,f24⟩
private def d26 : Dual := (1,[(2,1),(4,1)])
private def v27 : List Dual := [d26,d18]
private def p28 : Plan := ⟨[((2,8),f2),((2,7),f4),((2,6),f2),((3,6),f23),((4,5),f13)],5,f24⟩
private def v29 : List Dual := [d26]
private def d30 : Dual := (1,[(18,1)])
private def f31 : F := ⟨-2,1,0,-2,0,0⟩
private def p32 : Plan := ⟨[((1,9),f12),((2,9),f13),((2,8),f2),((2,7),f31),((4,7),f4),((5,6),f4)],6,f15⟩
private def v33 : List Dual := [d8,d18,d19,d19]
private def f34 : F := ⟨2,0,0,1,0,0⟩
private def p35 : Plan := ⟨[((0,8),f2),((1,8),f4),((2,8),f2),((2,7),f13),((3,6),f34),((4,5),f31)],5,f24⟩
private def v36 : List Dual := [d8,d18]
private def f37 : F := ⟨-4,1,0,-2,0,0⟩
private def f38 : F := ⟨-3,1,0,-2,0,0⟩
private def f39 : F := ⟨3,0,0,1,0,0⟩
private def p40 : Plan := ⟨[((0,8),f2),((1,8),f38),((2,8),f2),((2,7),f4),((3,6),f39),((4,5),f13)],5,f24⟩
private def v41 : List Dual := [d8]
private def f42 : F := ⟨4,-1,0,3,0,0⟩
private def p43 : Plan := ⟨[((0,8),f2),((2,8),f31),((2,7),f42),((3,6),f39),((4,5),f13)],5,f24⟩
private def v44 : List Dual := [d19,d8,d19,d8,d19,d8]
private def t0 : Tree := (.step p6 v10 (.cut f11 (.step p16 v22 (.step p25 v27 (.step p28 v29 (.endAt d30)))) (.step p32 v33 (.step p35 v36 (.cut f37 (.step p40 v41 (.endAt d30)) (.step p43 v44 (.endAt d30)))))))
private def f45 : F := ⟨0,0,-1,0,0,0⟩
private def f46 : F := ⟨-2,1,0,0,0,0⟩
private def r47 : List F := [f1,f0,f45,f46,f3]
private def f48 : F := ⟨0,1,0,0,0,0⟩
private def f49 : F := ⟨0,0,1,0,0,0⟩
private def f50 : F := ⟨1,1,0,0,0,0⟩
private def r51 : List F := [f2,f48,f24,f49,f4,f39,f49,f24,f50,f12]
private def f52 : F := ⟨1,0,1,0,0,0⟩
private def f53 : F := ⟨3,1,0,0,0,0⟩
private def r54 : List F := [f24,f24,f4,f52,f53,f50,f49,f34,f24,f24]
private theorem s0 : Safe r47 r51 r54 4 := checks_sound t0 (by decide +kernel)
private def f55 : F := ⟨3,-1,0,1,0,0⟩
private def f56 : F := ⟨2,-1,0,1,0,0⟩
private def f57 : F := ⟨1,-1,0,1,0,0⟩
private def f58 : F := ⟨0,0,0,1,0,0⟩
private def f59 : F := ⟨-1,1,0,-1,0,0⟩
private def p60 : Plan := ⟨[((1,9),f12),((2,9),f3),((3,9),f2),((4,9),f58),((5,8),f2),((5,7),f58)],7,f59⟩
private def d61 : Dual := (1,[(6,1)])
private def d62 : Dual := (1,[(4,1),(6,1)])
private def d63 : Dual := (1,[(0,1),(4,1)])
private def v64 : List Dual := [d61,d7,d7,d62,d63,d61]
private def f65 : F := ⟨-1,1,0,1,0,0⟩
private def p66 : Plan := ⟨[((1,8),f12),((2,7),f65),((3,6),f12),((4,5),f58)],5,f24⟩
private def v67 : List Dual := [d61,d7,d62,d8]
private def p68 : Plan := ⟨[((0,8),f2),((2,7),f2),((3,7),f2),((3,6),f12),((4,5),f65)],5,f24⟩
private def d69 : Dual := (1,[(4,1)])
private def v70 : List Dual := [d61,d7,d69,d7,d69]
private def f71 : F := ⟨-2,1,0,-1,0,0⟩
private def p72 : Plan := ⟨[((1,9),f12),((2,9),f3),((3,9),f2),((4,8),f58),((5,7),f4)],7,f71⟩
private def v73 : List Dual := [d61,d7,d8,d69,d7,d19,d8]
private def f74 : F := ⟨0,1,0,1,0,0⟩
private def p75 : Plan := ⟨[((1,8),f12),((2,7),f74),((3,6),f2),((4,5),f58)],5,f24⟩
private def d76 : Dual := (1,[(7,1)])
private def v77 : List Dual := [d76,d7,d8,d19]
private def p78 : Plan := ⟨[((0,8),f2),((2,7),f2),((3,7),f2),((3,6),f2),((4,5),f74)],5,f24⟩
private def v79 : List Dual := [d76,d7,d69,d7,d69]
private def p80 : Plan := ⟨[((1,9),f12),((2,9),f3),((3,8),f2),((4,7),f58),((5,7),f4)],7,f31⟩
private def d81 : Dual := (1,[(5,1)])
private def d82 : Dual := (1,[(0,1),(3,1)])
private def v83 : List Dual := [d81,d9,d82,d19,d8]
private def p84 : Plan := ⟨[((1,8),f12),((2,7),f74),((3,6),f58),((4,5),f2)],5,f24⟩
private def d85 : Dual := (1,[(1,1),(2,1)])
private def v86 : List Dual := [d61,d9,d82,d85]
private def p87 : Plan := ⟨[((0,8),f2),((2,7),f2),((3,7),f2),((3,6),f58),((4,5),f74)],5,f24⟩
private def v88 : List Dual := [d9,d61]
private def t1 : Tree := (.cut f56 (.cut f57 (.step p60 v64 (.step p66 v67 (.step p68 v70 (.endAt d30)))) (.step p72 v73 (.step p75 v77 (.step p78 v79 (.endAt d30))))) (.step p80 v83 (.step p84 v86 (.step p87 v88 (.endAt d30)))))
private def f89 : F := ⟨-1,0,0,1,0,0⟩
private def r90 : List F := [f55,f89,f0,f45,f46,f3]
private def f91 : F := ⟨4,0,0,1,0,0⟩
private def r92 : List F := [f24,f12,f3,f2,f58,f4,f24,f3,f2,f91]
private theorem s1 : Safe r90 r92 r54 3 := checks_sound t1 (by decide +kernel)
private def f93 : F := ⟨4,-1,0,1,0,0⟩
private def f94 : F := ⟨-3,1,0,-1,0,0⟩
private def p95 : Plan := ⟨[((1,9),f12),((2,9),f34),((2,8),f94),((3,7),f2),((4,7),f58),((5,7),f4)],7,f38⟩
private def d96 : Dual := (1,[(1,1),(3,1)])
private def v97 : List Dual := [d19,d9,d96,d8,d19]
private def f98 : F := ⟨3,0,0,2,0,0⟩
private def f99 : F := ⟨-3,1,0,0,0,0⟩
private def p100 : Plan := ⟨[((1,8),f12),((2,7),f98),((3,6),f99),((4,5),f2)],5,f24⟩
private def d101 : Dual := (3,[(1,2),(2,2),(5,1)])
private def d102 : Dual := (1,[(0,1),(2,1)])
private def v103 : List Dual := [d101,d96,d102]
private def p104 : Plan := ⟨[((0,8),f2),((2,7),f2),((3,7),f2),((3,6),f99),((4,5),f98)],5,f24⟩
private def v105 : List Dual := [d101]
private def f106 : F := ⟨-4,1,0,-1,0,0⟩
private def p107 : Plan := ⟨[((1,9),f12),((2,9),f34),((2,8),f2),((2,7),f106),((3,7),f2),((4,7),f58),((5,7),f4)],7,f0⟩
private def v108 : List Dual := [d8,d9,d7]
private def p109 : Plan := ⟨[((1,8),f12),((2,7),f98),((3,6),f4),((4,5),f94)],5,f24⟩
private def v110 : List Dual := [d19,d7,d9]
private def p111 : Plan := ⟨[((0,8),f2),((1,8),f106),((2,7),f2),((3,7),f2),((3,6),f4),((4,5),f98)],5,f24⟩
private def t2 : Tree := (.cut f93 (.step p95 v97 (.step p100 v103 (.step p104 v105 (.endAt d30)))) (.step p107 v108 (.step p109 v110 (.step p111 v41 (.endAt d30)))))
private def r112 : List F := [f106,f89,f0,f45,f46,f3]
private theorem s2 : Safe r112 r92 r54 3 := checks_sound t2 (by decide +kernel)
private def r113 : List F := [f89,f0,f45,f46,f3]
private theorem s3 : Safe r113 r92 r54 3 := safeCut f55 s1 s2
private def p114 : Plan := ⟨[((0,9),f2),((1,9),f2),((1,8),f3),((4,8),f4)],5,f39⟩
private def v115 : List Dual := [d7,d9,d9,d19,d8]
private theorem s4 : Safe r113 r51 r54 4 := safeMove p114 v115 (by decide +kernel) s3
private def r116 : List F := [f0,f45,f46,f3]
private theorem s5 : Safe r116 r51 r54 4 := safeCut f1 s0 s4
private def f117 : F := ⟨4,0,0,-1,0,0⟩
private def f118 : F := ⟨3,0,0,-1,0,0⟩
private def f119 : F := ⟨5,-1,0,-1,0,0⟩
private def f120 : F := ⟨4,-1,0,-1,0,0⟩
private def f121 : F := ⟨-3,1,0,1,0,0⟩
private def f122 : F := ⟨3,-1,0,0,0,0⟩
private def p123 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,9),f3),((4,9),f119),((4,8),f121),((5,8),f122),((5,7),f3)],7,f24⟩
private def d124 : Dual := (2,[(4,1)])
private def v125 : List Dual := [d124,d61,d8,d62,d63,d61]
private def f126 : F := ⟨-3,2,0,0,0,0⟩
private def p127 : Plan := ⟨[((1,9),f2),((1,8),f58),((1,7),f2),((2,7),f126),((3,6),f122),((4,5),f12)],5,f24⟩
private def d128 : Dual := (1,[(6,2)])
private def v129 : List Dual := [d124,d128,d63]
private def f130 : F := ⟨4,-1,0,0,0,0⟩
private def p131 : Plan := ⟨[((0,8),f2),((1,8),f2),((2,8),f2),((2,7),f58),((3,6),f130),((4,5),f126)],5,f24⟩
private def v132 : List Dual := [d124,d20,d128]
private def f133 : F := ⟨-3,0,0,1,0,0⟩
private def f134 : F := ⟨-2,0,0,1,0,0⟩
private def f135 : F := ⟨-5,1,0,1,0,0⟩
private def p136 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,9),f3),((4,8),f12),((5,8),f134),((5,7),f117)],7,f135⟩
private def d137 : Dual := (2,[(5,1)])
private def v138 : List Dual := [d137,d76,d8,d7,d19,d9,d19]
private def f139 : F := ⟨-4,1,0,1,0,0⟩
private def f140 : F := ⟨6,-1,0,-1,0,0⟩
private def f141 : F := ⟨2,1,0,-1,0,0⟩
private def p142 : Plan := ⟨[((1,9),f139),((1,8),f58),((1,7),f140),((2,7),f141),((3,6),f134),((4,5),f12)],5,f24⟩
private def d143 : Dual := (1,[(3,1),(7,1)])
private def v144 : List Dual := [d19,d137,d9,d143,d8,d19,d9]
private def p145 : Plan := ⟨[((0,8),f2),((1,8),f139),((2,8),f2),((2,7),f58),((3,6),f130),((4,5),f141)],5,f24⟩
private def d146 : Dual := (1,[(2,1),(5,1)])
private def v147 : List Dual := [d19,d137,d146,d143]
private def p148 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,9),f3),((4,8),f12),((5,7),f12)],7,f99⟩
private def v149 : List Dual := [d137,d76,d21,d81,d8,d9,d19]
private def p150 : Plan := ⟨[((1,9),f46),((1,8),f58),((1,7),f130),((2,7),f48),((4,5),f12)],5,f24⟩
private def d151 : Dual := (1,[(8,1)])
private def v152 : List Dual := [d21,d137,d146,d151,d21,d146]
private def p153 : Plan := ⟨[((0,8),f2),((1,8),f46),((2,8),f2),((2,7),f58),((3,6),f130),((4,5),f48)],5,f24⟩
private def v154 : List Dual := [d21,d137,d146,d151]
private def t6 : Tree := (.cut f120 (.step p123 v125 (.step p127 v129 (.step p131 v132 (.endAt d30)))) (.cut f133 (.step p136 v138 (.step p142 v144 (.step p145 v147 (.endAt d30)))) (.step p148 v149 (.step p150 v152 (.step p153 v154 (.endAt d30))))))
private def r155 : List F := [f119,f118,f117,f134,f45,f46,f3]
private def f156 : F := ⟨5,0,0,0,0,0⟩
private def r157 : List F := [f2,f58,f3,f24,f12,f12,f24,f3,f58,f156]
private theorem s6 : Safe r155 r157 r54 3 := checks_sound t6 (by decide +kernel)
private def f158 : F := ⟨5,-1,0,0,0,0⟩
private def p159 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,9),f117),((2,8),f135),((4,8),f12),((5,7),f12)],7,f99⟩
private def d160 : Dual := (2,[(6,1)])
private def d161 : Dual := (1,[(3,1),(4,1)])
private def v162 : List Dual := [d160,d69,d7,d161,d8,d161]
private def f163 : F := ⟨5,0,0,-1,0,0⟩
private def p164 : Plan := ⟨[((1,9),f46),((1,8),f58),((1,7),f130),((2,7),f163),((3,6),f135),((4,5),f12)],5,f24⟩
private def v165 : List Dual := [d161,d160,d8,d81,d7,d161,d8]
private def p166 : Plan := ⟨[((0,8),f2),((1,8),f46),((2,8),f2),((2,7),f58),((3,6),f89),((4,5),f163)],5,f24⟩
private def v167 : List Dual := [d161,d160,d61,d81]
private def p168 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,9),f117),((2,8),f135),((4,8),f158),((4,7),f99),((5,7),f12)],7,f24⟩
private def v169 : List Dual := [d160,d69,d7,d19,d8]
private def f170 : F := ⟨-8,2,0,1,0,0⟩
private def p171 : Plan := ⟨[((1,9),f2),((1,8),f58),((1,7),f2),((2,7),f163),((3,6),f170),((4,5),f158)],5,f24⟩
private def d172 : Dual := (1,[(3,2),(4,1)])
private def v173 : List Dual := [d160,d81,d172,d19]
private def f174 : F := ⟨-7,2,0,1,0,0⟩
private def p175 : Plan := ⟨[((0,8),f2),((2,8),f158),((2,7),f139),((3,6),f174),((4,5),f163)],5,f24⟩
private def d176 : Dual := (2,[(3,1),(6,1),(8,1)])
private def d177 : Dual := (1,[(3,1),(8,1)])
private def v178 : List Dual := [d19,d176,d177,d81,d19,d8,d19,d8]
private def f179 : F := ⟨-5,1,0,0,0,0⟩
private def p180 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,9),f117),((2,8),f135),((4,7),f12),((5,7),f12)],7,f179⟩
private def v181 : List Dual := [d137,d7,d9,d8,d19,d8]
private def f182 : F := ⟨-4,1,0,0,0,0⟩
private def f183 : F := ⟨6,-1,0,0,0,0⟩
private def p184 : Plan := ⟨[((1,9),f182),((1,8),f58),((1,7),f183),((2,7),f163),((3,6),f121)],6,f24⟩
private def d185 : Dual := (1,[(5,1),(7,1)])
private def v186 : List Dual := [d8,d137,d19,d69,d185,d8,d19]
private def p187 : Plan := ⟨[((2,8),f182),((2,7),f58),((2,6),f183),((3,6),f34),((4,5),f163)],5,f24⟩
private def v188 : List Dual := [d8,d137,d19,d69,d8,d19,d8,d19]
private def t7 : Tree := (.cut f130 (.cut f122 (.step p159 v162 (.step p164 v165 (.step p166 v167 (.endAt d30)))) (.step p168 v169 (.step p171 v173 (.step p175 v178 (.endAt d30))))) (.step p180 v181 (.step p184 v186 (.step p187 v188 (.endAt d30)))))
private def f189 : F := ⟨-6,1,0,1,0,0⟩
private def r190 : List F := [f158,f189,f118,f117,f134,f45,f46,f3]
private theorem s7 : Safe r190 r157 r54 3 := checks_sound t7 (by decide +kernel)
private def p191 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,9),f117),((2,8),f58),((2,7),f179),((4,7),f12),((5,7),f12)],7,f24⟩
private def v192 : List Dual := [d124,d9,d124,d8]
private def p193 : Plan := ⟨[((1,9),f2),((1,8),f58),((1,7),f2),((2,7),f163),((3,6),f34),((4,5),f179)],5,f24⟩
private def v194 : List Dual := [d124,d7,d8]
private def f195 : F := ⟨-7,1,0,0,0,0⟩
private def f196 : F := ⟨-6,1,0,0,0,0⟩
private def p197 : Plan := ⟨[((0,8),f2),((1,8),f196),((2,8),f2),((2,7),f58),((3,6),f39),((4,5),f163)],5,f24⟩
private def v198 : List Dual := [d8,d137,d69]
private def f199 : F := ⟨6,-1,0,1,0,0⟩
private def p200 : Plan := ⟨[((0,8),f2),((2,8),f179),((2,7),f199),((3,6),f39),((4,5),f163)],5,f24⟩
private def d201 : Dual := (2,[(0,2),(5,1)])
private def v202 : List Dual := [d19,d201,d69,d19,d8,d19,d8]
private def t8 : Tree := (.step p191 v192 (.step p193 v194 (.cut f195 (.step p197 v198 (.endAt d30)) (.step p200 v202 (.endAt d30)))))
private def r203 : List F := [f196,f189,f118,f117,f134,f45,f46,f3]
private theorem s8 : Safe r203 r157 r54 3 := checks_sound t8 (by decide +kernel)
private def r204 : List F := [f189,f118,f117,f134,f45,f46,f3]
private theorem s9 : Safe r204 r157 r54 3 := safeCut f158 s7 s8
private def r205 : List F := [f118,f117,f134,f45,f46,f3]
private theorem s10 : Safe r205 r157 r54 3 := safeCut f119 s6 s9
private def f206 : F := ⟨0,-1,0,1,0,0⟩
private def f207 : F := ⟨-1,-1,0,1,0,0⟩
private def f208 : F := ⟨-2,-1,0,1,0,0⟩
private def f209 : F := ⟨3,1,0,-1,0,0⟩
private def f210 : F := ⟨-4,0,0,1,0,0⟩
private def p211 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,8),f3),((4,8),f12),((5,8),f207),((5,7),f209)],7,f210⟩
private def d212 : Dual := (1,[(5,1),(8,1)])
private def v213 : List Dual := [d160,d151,d8,d212,d69,d81,d69]
private def p214 : Plan := ⟨[((1,9),f133),((1,8),f58),((1,7),f163),((3,6),f134),((4,5),f12)],5,f24⟩
private def d215 : Dual := (2,[(4,1),(6,1)])
private def d216 : Dual := (1,[(0,1),(5,1)])
private def v217 : List Dual := [d69,d160,d81,d215,d212,d8,d151,d216]
private def f218 : F := ⟨3,0,0,0,0,0⟩
private def p219 : Plan := ⟨[((0,8),f2),((1,8),f133),((2,8),f2),((2,7),f58),((3,6),f218)],6,f24⟩
private def v220 : List Dual := [d69,d160]
private def d221 : Dual := (2,[(15,1)])
private def p222 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,8),f3),((4,8),f12),((5,7),f12)],7,f99⟩
private def v223 : List Dual := [d160,d151,d63,d19,d8,d81,d69]
private def p224 : Plan := ⟨[((1,9),f46),((1,8),f58),((1,7),f130),((2,7),f2),((3,6),f3),((4,5),f12)],5,f24⟩
private def d225 : Dual := (1,[(1,1),(5,1)])
private def v226 : List Dual := [d63,d160,d225,d151,d63,d225]
private def p227 : Plan := ⟨[((0,8),f2),((1,8),f46),((2,8),f2),((2,7),f58),((3,6),f218),((4,5),f2)],5,f24⟩
private def v228 : List Dual := [d63,d160]
private def f229 : F := ⟨1,1,0,-1,0,0⟩
private def p230 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,8),f3),((4,8),f57),((4,7),f229),((5,7),f12)],7,f210⟩
private def v231 : List Dual := [d137,d76,d19,d8,d7,d69,d7]
private def f232 : F := ⟨0,2,0,-1,0,0⟩
private def p233 : Plan := ⟨[((1,9),f133),((1,8),f58),((1,7),f163),((2,7),f2),((3,6),f232),((4,5),f57)],5,f24⟩
private def d234 : Dual := (2,[(0,1),(4,1),(7,3)])
private def v235 : List Dual := [d7,d137,d69,d234,d19,d7,d69]
private def f236 : F := ⟨-3,-1,0,2,0,0⟩
private def f237 : F := ⟨4,1,0,-1,0,0⟩
private def f238 : F := ⟨5,2,0,-2,0,0⟩
private def p239 : Plan := ⟨[((0,8),f2),((2,8),f236),((2,7),f237),((3,6),f238),((4,5),f2)],5,f24⟩
private def d240 : Dual := (1,[(4,1),(8,1)])
private def d241 : Dual := (1,[(4,2),(7,2)])
private def v242 : List Dual := [d96,d240,d241,d96,d63,d96,d63]
private def t11 : Tree := (.cut f207 (.cut f208 (.step p211 v213 (.step p214 v217 (.step p219 v220 (.endAt d221)))) (.step p222 v223 (.step p224 v226 (.step p227 v228 (.endAt d30))))) (.step p230 v231 (.step p233 v235 (.step p239 v242 (.endAt d30)))))
private def r243 : List F := [f206,f57,f210,f117,f134,f45,f46,f3]
private theorem s11 : Safe r243 r157 r54 3 := checks_sound t11 (by decide +kernel)
private def p244 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,8),f3),((4,7),f12),((5,7),f12)],7,f179⟩
private def v245 : List Dual := [d124,d61,d102,d19,d8,d7,d9]
private def p246 : Plan := ⟨[((1,9),f182),((1,8),f58),((1,7),f183),((2,7),f2),((3,6),f50)],6,f24⟩
private def v247 : List Dual := [d102,d124,d96,d102,d96]
private def f248 : F := ⟨6,0,0,0,0,0⟩
private def p249 : Plan := ⟨[((2,8),f182),((2,7),f58),((2,6),f183),((3,6),f248),((4,5),f2)],5,f24⟩
private def v250 : List Dual := [d102,d124,d96,d102,d96,d102,d96]
private def t12 : Tree := (.step p244 v245 (.step p246 v247 (.step p249 v250 (.endAt d9))))
private def r251 : List F := [f59,f57,f210,f117,f134,f45,f46,f3]
private theorem s12 : Safe r251 r157 r54 3 := checks_sound t12 (by decide +kernel)
private def r252 : List F := [f57,f210,f117,f134,f45,f46,f3]
private theorem s13 : Safe r252 r157 r54 3 := safeCut f206 s11 s12
private def p253 : Plan := ⟨[((0,9),f2),((1,9),f58),((2,8),f58),((2,7),f59),((4,7),f12),((5,7),f12)],7,f210⟩
private def d254 : Dual := (2,[(3,1)])
private def v255 : List Dual := [d254,d254,d8,d19,d9,d19]
private def p256 : Plan := ⟨[((1,9),f133),((1,8),f58),((1,7),f163),((2,7),f2),((3,6),f34),((4,5),f59)],5,f24⟩
private def v257 : List Dual := [d19,d254,d9,d8,d19,d9]
private def f258 : F := ⟨7,0,0,0,0,0⟩
private def p259 : Plan := ⟨[((0,8),f2),((1,8),f196),((2,8),f2),((2,7),f58),((3,6),f258),((4,5),f2)],5,f24⟩
private def v260 : List Dual := [d8,d124]
private def p261 : Plan := ⟨[((0,8),f2),((2,8),f179),((2,7),f199),((3,6),f258),((4,5),f2)],5,f24⟩
private def d262 : Dual := (2,[(0,2),(4,1)])
private def v263 : List Dual := [d85,d262,d85,d8,d85,d8]
private def t14 : Tree := (.step p253 v255 (.step p256 v257 (.cut f195 (.step p259 v260 (.endAt d30)) (.step p261 v263 (.endAt d30)))))
private def r264 : List F := [f71,f210,f117,f134,f45,f46,f3]
private theorem s14 : Safe r264 r157 r54 3 := checks_sound t14 (by decide +kernel)
private def r265 : List F := [f210,f117,f134,f45,f46,f3]
private theorem s15 : Safe r265 r157 r54 3 := safeCut f57 s13 s14
private def r266 : List F := [f117,f134,f45,f46,f3]
private theorem s16 : Safe r266 r157 r54 3 := safeCut f118 s10 s15
private def f267 : F := ⟨2,-1,0,0,0,0⟩
private def f268 : F := ⟨4,0,0,0,0,0⟩
private def p269 : Plan := ⟨[((0,9),f2),((1,9),f268),((1,8),f210),((2,8),f3),((4,8),f12),((5,8),f122),((5,7),f3)],7,f24⟩
private def v270 : List Dual := [d69,d76,d8,d76]
private def p271 : Plan := ⟨[((1,9),f2),((1,8),f268),((1,7),f2),((2,7),f189),((3,6),f12),((4,5),f12)],5,f24⟩
private def d272 : Dual := (1,[(4,1),(7,1)])
private def v273 : List Dual := [d272]
private def p274 : Plan := ⟨[((0,8),f2),((1,8),f2),((2,8),f2),((2,7),f268),((3,6),f218),((4,5),f189)],5,f24⟩
private def p275 : Plan := ⟨[((0,9),f2),((1,9),f268),((1,8),f210),((2,8),f3),((4,8),f12),((5,7),f12)],7,f99⟩
private def v276 : List Dual := [d69,d76,d8,d19,d8]
private def p277 : Plan := ⟨[((1,9),f46),((1,8),f268),((1,7),f130),((2,7),f133),((3,6),f3),((4,5),f12)],5,f24⟩
private def d278 : Dual := (3,[(4,2),(5,1)])
private def v279 : List Dual := [d8,d19,d278,d76,d8,d19]
private def p280 : Plan := ⟨[((0,8),f2),((1,8),f46),((2,8),f2),((2,7),f268),((3,6),f218),((4,5),f133)],5,f24⟩
private def v281 : List Dual := [d8,d278]
private def p282 : Plan := ⟨[((0,9),f2),((1,9),f268),((1,8),f210),((2,8),f3),((4,8),f158),((4,7),f99),((5,7),f12)],7,f24⟩
private def v283 : List Dual := [d7,d61,d19,d8]
private def f284 : F := ⟨-4,2,0,0,0,0⟩
private def p285 : Plan := ⟨[((1,9),f2),((1,8),f268),((1,7),f2),((2,7),f133),((3,6),f284),((4,5),f158)],5,f24⟩
private def d286 : Dual := (3,[(3,2),(4,1)])
private def d287 : Dual := (2,[(0,1),(6,3)])
private def v288 : List Dual := [d286,d287,d19]
private def p289 : Plan := ⟨[((0,8),f2),((2,8),f158),((2,7),f48),((3,6),f126),((4,5),f133)],5,f24⟩
private def v290 : List Dual := [d19,d76,d128,d286,d19,d8,d19,d8]
private def d291 : Dual := (1,[(9,1)])
private def t17 : Tree := (.cut f122 (.cut f267 (.step p269 v270 (.step p271 v273 (.step p274 v273 (.endAt d30)))) (.step p275 v276 (.step p277 v279 (.step p280 v281 (.endAt d30))))) (.step p282 v283 (.step p285 v288 (.step p289 v290 (.endAt d291)))))
private def f292 : F := ⟨-5,0,0,1,0,0⟩
private def r293 : List F := [f130,f158,f292,f134,f45,f46,f3]
private theorem s17 : Safe r293 r157 r54 3 := checks_sound t17 (by decide +kernel)
private def p294 : Plan := ⟨[((0,9),f2),((1,9),f268),((1,8),f210),((2,8),f3),((4,7),f12),((5,7),f12)],7,f179⟩
private def v295 : List Dual := [d9,d81,d8,d19,d8]
private def p296 : Plan := ⟨[((1,9),f182),((1,8),f268),((1,7),f183),((2,7),f133),((3,6),f50)],6,f24⟩
private def d297 : Dual := (3,[(2,2),(3,1)])
private def v298 : List Dual := [d8,d19,d297,d8,d19]
private def p299 : Plan := ⟨[((2,8),f182),((2,7),f268),((2,6),f183),((3,6),f248),((4,5),f133)],5,f24⟩
private def v300 : List Dual := [d8,d19,d297,d8,d19,d8,d19]
private def t18 : Tree := (.step p294 v295 (.step p296 v298 (.step p299 v300 (.endAt d30))))
private def r301 : List F := [f179,f158,f292,f134,f45,f46,f3]
private theorem s18 : Safe r301 r157 r54 3 := checks_sound t18 (by decide +kernel)
private def r302 : List F := [f158,f292,f134,f45,f46,f3]
private theorem s19 : Safe r302 r157 r54 3 := safeCut f130 s17 s18
private def p303 : Plan := ⟨[((0,9),f2),((1,9),f268),((1,8),f210),((2,8),f268),((2,7),f179),((4,7),f12),((5,7),f12)],7,f24⟩
private def v304 : List Dual := [d19,d8]
private def p305 : Plan := ⟨[((1,9),f2),((1,8),f268),((1,7),f2),((2,7),f133),((3,6),f248),((4,5),f179)],5,f24⟩
private def d306 : Dual := (3,[(1,2),(2,1)])
private def v307 : List Dual := [d306,d8]
private def p308 : Plan := ⟨[((0,8),f2),((1,8),f196),((2,8),f2),((2,7),f268),((3,6),f258),((4,5),f133)],5,f24⟩
private def v309 : List Dual := [d8,d297]
private def f310 : F := ⟨10,-1,0,0,0,0⟩
private def p311 : Plan := ⟨[((0,8),f2),((2,8),f179),((2,7),f310),((3,6),f258),((4,5),f133)],5,f24⟩
private def v312 : List Dual := [d19,d8,d297,d19,d8,d19,d8]
private def t20 : Tree := (.step p303 v304 (.step p305 v307 (.cut f195 (.step p308 v309 (.endAt d30)) (.step p311 v312 (.endAt d30)))))
private def r313 : List F := [f196,f292,f134,f45,f46,f3]
private theorem s20 : Safe r313 r157 r54 3 := checks_sound t20 (by decide +kernel)
private def r314 : List F := [f292,f134,f45,f46,f3]
private theorem s21 : Safe r314 r157 r54 3 := safeCut f158 s19 s20
private def r315 : List F := [f134,f45,f46,f3]
private theorem s22 : Safe r315 r157 r54 3 := safeCut f117 s16 s21
private def p316 : Plan := ⟨[((0,9),f2),((1,9),f2),((1,8),f3),((4,8),f12),((4,5),f89)],5,f268⟩
private def v317 : List Dual := [d9,d8,d19,d19]
private theorem s23 : Safe r315 r51 r54 4 := safeMove p316 v317 (by decide +kernel) s22
private def r318 : List F := [f45,f46,f3]
theorem closed : Safe r318 r51 r54 4 := safeCut f0 s5 s23
end FiveCert.Chamber.Replay.Gap15Run01Part4

namespace FiveCert.Chamber.Replay.Gap15Run01Part5
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨1,0,-1,0,0,0⟩
private def f1 : F := ⟨0,1,0,-1,0,0⟩
private def f2 : F := ⟨1,0,0,0,0,0⟩
private def f3 : F := ⟨0,0,1,0,0,0⟩
private def f4 : F := ⟨1,0,0,1,0,0⟩
private def f5 : F := ⟨3,0,-1,1,0,0⟩
private def p6 : Plan := ⟨[((0,9),f2),((3,9),f3),((4,8),f4),((5,6),f3)],5,f5⟩
private def d7 : Dual := (1,[(2,1)])
private def d8 : Dual := (1,[(1,1)])
private def d9 : Dual := (1,[(3,1)])
private def d10 : Dual := (1,[(0,1)])
private def v11 : List Dual := [d7,d7,d8,d9,d10,d9,d8,d7]
private def f12 : F := ⟨-1,0,1,-1,0,0⟩
private def p13 : Plan := ⟨[((0,9),f2),((1,9),f3),((3,9),f3),((4,8),f4),((5,6),f4)],6,f12⟩
private def d14 : Dual := (1,[(0,1),(2,1),(3,1)])
private def d15 : Dual := (1,[(1,3)])
private def d16 : Dual := (1,[(0,1),(2,3),(3,1)])
private def v17 : List Dual := [d7,d7,d14,d14,d8,d15,d16]
private def f18 : F := ⟨1,0,1,1,0,0⟩
private def f19 : F := ⟨0,0,0,0,0,0⟩
private def p20 : Plan := ⟨[((0,9),f2),((1,8),f18),((3,6),f3),((4,5),f4)],5,f19⟩
private def v21 : List Dual := [d7,d14,d8]
private def p22 : Plan := ⟨[((0,9),f2),((1,8),f4),((2,7),f18),((3,6),f3)],6,f19⟩
private def v23 : List Dual := [d7]
private def t0 : Tree := (.step p6 v11 (.step p13 v17 (.step p20 v21 (.step p22 v23 (.endAt d10)))))
private def f24 : F := ⟨-1,0,1,0,0,0⟩
private def f25 : F := ⟨0,-1,0,0,0,0⟩
private def r26 : List F := [f1,f0,f24,f25]
private def f27 : F := ⟨0,1,0,0,0,0⟩
private def f28 : F := ⟨3,0,0,1,0,0⟩
private def f29 : F := ⟨1,1,0,0,0,0⟩
private def f30 : F := ⟨2,0,0,0,0,0⟩
private def r31 : List F := [f2,f27,f19,f3,f4,f28,f3,f19,f29,f30]
private def f32 : F := ⟨1,0,1,0,0,0⟩
private def f33 : F := ⟨3,1,0,0,0,0⟩
private def f34 : F := ⟨2,0,0,1,0,0⟩
private def r35 : List F := [f19,f19,f4,f32,f33,f29,f3,f34,f19,f19]
private theorem s0 : Safe r26 r31 r35 4 := checks_sound t0 (by decide +kernel)
private def f36 : F := ⟨0,1,1,-1,0,0⟩
private def f37 : F := ⟨0,-1,0,1,0,0⟩
private def p38 : Plan := ⟨[((0,9),f2),((3,9),f3),((4,8),f29),((4,6),f37)],5,f28⟩
private def d39 : Dual := (1,[(4,1)])
private def d40 : Dual := (1,[(1,1),(2,1)])
private def v41 : List Dual := [d9,d8,d39,d10,d40,d7,d9]
private def f42 : F := ⟨0,-1,-1,1,0,0⟩
private def p43 : Plan := ⟨[((1,9),f30),((3,9),f3),((4,9),f29),((5,9),f29),((6,7),f3)],7,f42⟩
private def d44 : Dual := (1,[(0,1),(2,1)])
private def d45 : Dual := (1,[(1,1),(2,1),(4,1)])
private def v46 : List Dual := [d9,d9,d40,d8,d44,d45,d10]
private def f47 : F := ⟨2,2,0,0,0,0⟩
private def p48 : Plan := ⟨[((0,8),f2),((1,8),f3),((2,8),f2),((3,6),f3),((4,5),f47)],5,f19⟩
private def v49 : List Dual := [d9,d9,d40,d10]
private def f50 : F := ⟨1,2,0,0,0,0⟩
private def p51 : Plan := ⟨[((0,8),f2),((1,8),f50),((2,8),f2),((2,7),f3),((3,6),f32)],6,f19⟩
private def v52 : List Dual := [d9]
private def d53 : Dual := (1,[(14,1),(20,1),(22,1)])
private def t1 : Tree := (.step p38 v41 (.step p43 v46 (.step p48 v49 (.step p51 v52 (.endAt d53)))))
private def f54 : F := ⟨-1,-1,0,1,0,0⟩
private def r55 : List F := [f36,f54,f0,f24,f25]
private theorem s1 : Safe r55 r31 r35 4 := checks_sound t1 (by decide +kernel)
private def f56 : F := ⟨3,2,2,-1,0,0⟩
private def f57 : F := ⟨2,2,2,-1,0,0⟩
private def f58 : F := ⟨2,2,1,-1,0,0⟩
private def f59 : F := ⟨2,2,0,-1,0,0⟩
private def p60 : Plan := ⟨[((0,9),f2),((1,9),f42),((2,9),f3),((3,9),f3),((4,9),f29),((5,8),f29),((6,7),f3)],7,f19⟩
private def d61 : Dual := (1,[(7,1)])
private def d62 : Dual := (1,[(4,1),(8,1)])
private def d63 : Dual := (1,[(0,1),(7,1)])
private def d64 : Dual := (1,[(0,1),(8,1)])
private def d65 : Dual := (1,[(4,1),(7,1)])
private def v66 : List Dual := [d39,d61,d61,d61,d62,d63,d64,d65]
private def f67 : F := ⟨1,1,1,0,0,0⟩
private def p68 : Plan := ⟨[((0,9),f2),((1,8),f37),((2,7),f3),((3,6),f67),((4,5),f29)],5,f19⟩
private def d69 : Dual := (1,[(5,1)])
private def v70 : List Dual := [d69,d61]
private def p71 : Plan := ⟨[((0,9),f2),((1,8),f29),((2,7),f37),((3,6),f67),((4,5),f3)],5,f19⟩
private def p72 : Plan := ⟨[((0,9),f2),((1,9),f42),((2,9),f3),((3,9),f3),((4,8),f29),((5,8),f29),((6,7),f3)],7,f19⟩
private def d73 : Dual := (1,[(0,1),(6,1),(8,1)])
private def d74 : Dual := (1,[(1,1),(6,1)])
private def v75 : List Dual := [d39,d61,d61,d61,d73,d8,d74,d10]
private def p76 : Plan := ⟨[((0,9),f2),((1,9),f42),((2,9),f3),((3,8),f3),((4,8),f29),((5,8),f29),((6,7),f3)],7,f19⟩
private def d77 : Dual := (1,[(6,1)])
private def d78 : Dual := (1,[(0,1),(5,1),(7,1)])
private def d79 : Dual := (1,[(1,1),(5,1)])
private def v80 : List Dual := [d9,d77,d77,d77,d78,d8,d79,d10]
private def p81 : Plan := ⟨[((0,9),f2),((1,8),f37),((2,7),f3),((3,6),f29),((4,5),f67)],5,f19⟩
private def v82 : List Dual := [d39,d77]
private def p83 : Plan := ⟨[((0,9),f2),((1,8),f67),((2,7),f37),((3,6),f29),((4,5),f3)],5,f19⟩
private def t2 : Tree := (.cut f58 (.cut f59 (.step p60 v66 (.step p68 v70 (.step p71 v70 (.endAt d10)))) (.step p72 v75 (.step p68 v70 (.step p71 v70 (.endAt d10))))) (.step p76 v80 (.step p81 v82 (.step p83 v82 (.endAt d10)))))
private def f84 : F := ⟨-1,-1,-1,1,0,0⟩
private def r85 : List F := [f57,f56,f84,f54,f0,f24,f25]
private def f86 : F := ⟨4,1,1,0,0,0⟩
private def r87 : List F := [f2,f42,f3,f3,f29,f29,f3,f3,f42,f86]
private theorem s2 : Safe r85 r87 r35 3 := checks_sound t2 (by decide +kernel)
private def p88 : Plan := ⟨[((0,9),f2),((1,9),f42),((2,8),f3),((3,8),f3),((4,8),f29),((5,8),f29),((6,7),f3)],7,f19⟩
private def d89 : Dual := (1,[(0,1),(4,1),(6,1)])
private def v90 : List Dual := [d7,d69,d69,d69,d89,d79,d8,d10]
private def p91 : Plan := ⟨[((0,9),f2),((1,8),f37),((3,6),f67),((4,5),f67)],5,f19⟩
private def p92 : Plan := ⟨[((0,9),f2),((1,8),f67),((2,7),f37),((3,6),f67)],6,f19⟩
private def t3 : Tree := (.step p88 v90 (.step p91 v52 (.step p92 v52 (.endAt d10))))
private def f93 : F := ⟨-3,-2,-2,1,0,0⟩
private def r94 : List F := [f93,f56,f84,f54,f0,f24,f25]
private theorem s3 : Safe r94 r87 r35 3 := checks_sound t3 (by decide +kernel)
private def r95 : List F := [f56,f84,f54,f0,f24,f25]
private theorem s4 : Safe r95 r87 r35 3 := safeCut f57 s2 s3
private def f96 : F := ⟨3,1,1,0,0,0⟩
private def p97 : Plan := ⟨[((0,9),f2),((1,9),f96),((1,8),f93),((2,8),f3),((3,8),f3),((4,8),f29),((5,8),f29),((6,7),f3)],7,f19⟩
private def d98 : Dual := (1,[(3,1),(5,1)])
private def v99 : List Dual := [d10,d39,d39,d39,d98,d39]
private def f100 : F := ⟨3,1,2,0,0,0⟩
private def p101 : Plan := ⟨[((0,9),f2),((1,8),f100),((2,7),f93),((3,6),f67),((4,5),f67)],5,f19⟩
private def v102 : List Dual := [d10]
private def p103 : Plan := ⟨[((0,9),f2),((1,8),f67),((2,7),f100),((3,6),f67),((4,5),f93)],5,f19⟩
private def t5 : Tree := (.step p97 v99 (.step p101 v102 (.step p103 v102 (.endAt d10))))
private def f104 : F := ⟨-4,-2,-2,1,0,0⟩
private def r105 : List F := [f104,f84,f54,f0,f24,f25]
private theorem s5 : Safe r105 r87 r35 3 := checks_sound t5 (by decide +kernel)
private def r106 : List F := [f84,f54,f0,f24,f25]
private theorem s6 : Safe r106 r87 r35 3 := safeCut f56 s4 s5
private def p107 : Plan := ⟨[((0,9),f2),((3,9),f3),((4,8),f29),((4,6),f3),((4,5),f42)],5,f96⟩
private def v108 : List Dual := [d9,d9,d10,d39,d7,d9]
private theorem s7 : Safe r106 r31 r35 4 := safeMove p107 v108 (by decide +kernel) s6
private def r109 : List F := [f54,f0,f24,f25]
private theorem s8 : Safe r109 r31 r35 4 := safeCut f36 s1 s7
private def r110 : List F := [f0,f24,f25]
private theorem s9 : Safe r110 r31 r35 4 := safeCut f1 s0 s8
private def f111 : F := ⟨2,1,-1,0,0,0⟩
private def f112 : F := ⟨-2,0,1,-1,0,0⟩
private def f113 : F := ⟨4,0,-1,2,0,0⟩
private def p114 : Plan := ⟨[((0,9),f2),((3,9),f2),((3,8),f24),((4,6),f4),((5,6),f12)],5,f113⟩
private def d115 : Dual := (1,[(2,1),(5,1)])
private def v116 : List Dual := [d9,d10,d115,d69,d7,d98]
private def f117 : F := ⟨2,0,-1,0,0,0⟩
private def p118 : Plan := ⟨[((0,9),f2),((1,9),f12),((2,9),f4),((3,8),f2),((4,7),f24),((5,6),f24)],6,f117⟩
private def d119 : Dual := (1,[(2,2),(5,2)])
private def d120 : Dual := (1,[(0,2)])
private def v121 : List Dual := [d10,d9,d9,d115,d115,d10,d10,d115,d119,d120]
private def f122 : F := ⟨-2,0,2,-1,0,0⟩
private def p123 : Plan := ⟨[((0,9),f2),((1,8),f122),((2,7),f4),((3,6),f24),((4,5),f2)],5,f19⟩
private def d124 : Dual := (1,[(1,1),(3,1)])
private def v125 : List Dual := [d124,d9,d115,d9]
private def p126 : Plan := ⟨[((0,9),f2),((1,8),f2),((2,7),f122),((3,6),f24),((4,5),f4)],5,f19⟩
private def v127 : List Dual := [d124,d9]
private def p128 : Plan := ⟨[((0,9),f2),((3,9),f2),((3,8),f24),((4,6),f4)],5,f28⟩
private def v129 : List Dual := [d9,d69,d8,d10,d7,d98]
private def f130 : F := ⟨0,0,0,1,0,0⟩
private def f131 : F := ⟨1,0,-1,1,0,0⟩
private def p132 : Plan := ⟨[((1,9),f30),((2,9),f130),((3,9),f2),((4,9),f24),((5,7),f24),((6,7),f2)],7,f131⟩
private def d133 : Dual := (1,[(0,1),(3,1)])
private def v134 : List Dual := [d133,d9,d9,d10,d115,d9]
private def f135 : F := ⟨-1,0,1,1,0,0⟩
private def p136 : Plan := ⟨[((0,8),f2),((1,8),f2),((2,8),f2),((2,7),f135),((3,6),f2),((4,5),f24)],5,f19⟩
private def v137 : List Dual := [d9,d9,d10,d8]
private def f138 : F := ⟨3,0,-1,0,0,0⟩
private def p139 : Plan := ⟨[((0,8),f2),((2,8),f24),((2,7),f138),((3,6),f30),((4,5),f135)],5,f19⟩
private def v140 : List Dual := [d9,d115,d9,d9,d115,d9,d115]
private def t10 : Tree := (.cut f112 (.step p114 v116 (.step p118 v121 (.step p123 v125 (.step p126 v127 (.endAt d10))))) (.step p128 v129 (.step p132 v134 (.step p136 v137 (.step p139 v140 (.endAt d77))))))
private def f141 : F := ⟨-2,0,1,0,0,0⟩
private def r142 : List F := [f12,f111,f141,f24,f25]
private theorem s10 : Safe r142 r31 r35 4 := checks_sound t10 (by decide +kernel)
private def f143 : F := ⟨1,0,2,-1,0,0⟩
private def f144 : F := ⟨0,0,2,-1,0,0⟩
private def f145 : F := ⟨1,0,1,-1,0,0⟩
private def f146 : F := ⟨0,0,1,-1,0,0⟩
private def p147 : Plan := ⟨[((0,9),f2),((1,9),f131),((2,9),f3),((3,9),f2),((4,8),f24),((5,7),f24),((6,7),f2)],7,f19⟩
private def d148 : Dual := (1,[(4,1),(5,1),(8,1)])
private def d149 : Dual := (1,[(0,1),(6,1)])
private def v150 : List Dual := [d39,d61,d77,d77,d148,d149,d10,d39]
private def f151 : F := ⟨2,0,-1,1,0,0⟩
private def f152 : F := ⟨-1,0,2,0,0,0⟩
private def p153 : Plan := ⟨[((0,9),f2),((1,8),f151),((2,7),f152),((3,6),f2),((4,5),f24)],5,f19⟩
private def d154 : Dual := (2,[(4,1),(5,1),(8,1)])
private def d155 : Dual := (1,[(7,2)])
private def v156 : List Dual := [d154,d155,d77]
private def p157 : Plan := ⟨[((0,9),f2),((1,8),f24),((2,7),f151),((3,6),f2),((4,5),f152)],5,f19⟩
private def v158 : List Dual := [d77,d154,d155]
private def p159 : Plan := ⟨[((0,9),f2),((1,9),f131),((2,9),f3),((3,8),f2),((4,8),f24),((5,7),f24),((6,7),f2)],7,f19⟩
private def d160 : Dual := (1,[(0,1),(5,1),(8,1)])
private def v161 : List Dual := [d39,d61,d77,d77,d160,d74,d8,d10]
private def p162 : Plan := ⟨[((0,9),f2),((1,8),f151),((2,7),f152),((4,5),f3)],5,f19⟩
private def v163 : List Dual := [d154,d155,d61]
private def p164 : Plan := ⟨[((0,9),f2),((1,8),f3),((2,7),f151),((4,5),f152)],5,f19⟩
private def v165 : List Dual := [d61,d154,d155]
private def f166 : F := ⟨-1,0,-1,1,0,0⟩
private def p167 : Plan := ⟨[((0,9),f2),((1,9),f131),((2,9),f143),((2,8),f166),((3,8),f2),((4,8),f24),((5,7),f24),((6,7),f2)],7,f19⟩
private def v168 : List Dual := [d9,d8,d10,d69,d69,d65,d69]
private def f169 : F := ⟨0,0,3,-1,0,0⟩
private def p170 : Plan := ⟨[((0,9),f2),((1,8),f151),((2,7),f169),((3,6),f166),((4,5),f3)],5,f19⟩
private def d171 : Dual := (2,[(3,1),(4,1),(7,1)])
private def v172 : List Dual := [d171,d115,d10,d77]
private def p173 : Plan := ⟨[((0,9),f2),((1,8),f3),((2,7),f151),((3,6),f166),((4,5),f169)],5,f19⟩
private def v174 : List Dual := [d77,d171,d10,d115]
private def t11 : Tree := (.cut f145 (.cut f146 (.step p147 v150 (.step p153 v156 (.step p157 v158 (.endAt d10)))) (.step p159 v161 (.step p162 v163 (.step p164 v165 (.endAt d10))))) (.step p167 v168 (.step p170 v172 (.step p173 v174 (.endAt d10)))))
private def f175 : F := ⟨0,0,-1,1,0,0⟩
private def r176 : List F := [f144,f143,f175,f111,f141,f24,f25]
private def f177 : F := ⟨3,0,1,0,0,0⟩
private def r178 : List F := [f2,f131,f3,f2,f24,f24,f2,f3,f131,f177]
private theorem s11 : Safe r176 r178 r35 3 := checks_sound t11 (by decide +kernel)
private def p179 : Plan := ⟨[((0,9),f2),((1,9),f131),((2,8),f3),((3,8),f2),((4,8),f24),((5,7),f24),((6,7),f2)],7,f19⟩
private def d180 : Dual := (1,[(0,1),(3,1),(6,1)])
private def d181 : Dual := (1,[(1,1),(4,1)])
private def v182 : List Dual := [d7,d69,d39,d39,d180,d181,d8,d10]
private def p183 : Plan := ⟨[((0,9),f2),((1,8),f151),((2,7),f24),((3,6),f3),((4,5),f3)],5,f19⟩
private def d184 : Dual := (2,[(2,1),(3,1),(6,1)])
private def v185 : List Dual := [d184,d39,d69,d69]
private def p186 : Plan := ⟨[((0,9),f2),((1,8),f3),((2,7),f151),((3,6),f3),((4,5),f24)],5,f19⟩
private def v187 : List Dual := [d69,d184,d69,d39]
private def t12 : Tree := (.step p179 v182 (.step p183 v185 (.step p186 v187 (.endAt d10))))
private def f188 : F := ⟨-1,0,-2,1,0,0⟩
private def r189 : List F := [f188,f143,f175,f111,f141,f24,f25]
private theorem s12 : Safe r189 r178 r35 3 := checks_sound t12 (by decide +kernel)
private def r190 : List F := [f143,f175,f111,f141,f24,f25]
private theorem s13 : Safe r190 r178 r35 3 := safeCut f144 s11 s12
private def f191 : F := ⟨2,0,1,0,0,0⟩
private def p192 : Plan := ⟨[((0,9),f2),((1,9),f191),((1,8),f188),((2,8),f3),((3,8),f2),((4,8),f24),((5,7),f24),((6,7),f2)],7,f19⟩
private def v193 : List Dual := [d10,d39,d9,d9,d115,d9]
private def f194 : F := ⟨-2,0,-1,1,0,0⟩
private def p195 : Plan := ⟨[((0,9),f2),((1,8),f177),((2,7),f194),((3,6),f3),((4,5),f3)],5,f19⟩
private def d196 : Dual := (4,[(0,3),(1,1),(3,3)])
private def v197 : List Dual := [d196,d39,d39]
private def p198 : Plan := ⟨[((0,9),f2),((1,8),f3),((2,7),f177),((3,6),f3),((4,5),f194)],5,f19⟩
private def v199 : List Dual := [d39,d39,d196]
private def t14 : Tree := (.step p192 v193 (.step p195 v197 (.step p198 v199 (.endAt d10))))
private def f200 : F := ⟨-2,0,-2,1,0,0⟩
private def r201 : List F := [f200,f175,f111,f141,f24,f25]
private theorem s14 : Safe r201 r178 r35 3 := checks_sound t14 (by decide +kernel)
private def r202 : List F := [f175,f111,f141,f24,f25]
private theorem s15 : Safe r202 r178 r35 3 := safeCut f143 s13 s14
private def p203 : Plan := ⟨[((0,9),f2),((3,9),f2),((3,8),f24),((4,6),f3),((4,5),f131)],5,f191⟩
private def d204 : Dual := (1,[(2,1),(4,1)])
private def v205 : List Dual := [d7,d9,d10,d39,d8,d204]
private theorem s16 : Safe r202 r31 r35 4 := safeMove p203 v205 (by decide +kernel) s15
private def r206 : List F := [f111,f141,f24,f25]
private theorem s17 : Safe r206 r31 r35 4 := safeCut f12 s10 s16
private def f207 : F := ⟨1,1,0,-1,0,0⟩
private def f208 : F := ⟨-2,-1,1,0,0,0⟩
private def f209 : F := ⟨2,-1,0,2,0,0⟩
private def p210 : Plan := ⟨[((0,9),f2),((3,9),f2),((3,8),f29),((3,6),f208),((4,6),f4),((5,6),f207)],5,f209⟩
private def v211 : List Dual := [d7,d10,d69,d69]
private def f212 : F := ⟨3,2,-1,0,0,0⟩
private def f213 : F := ⟨-2,-2,1,1,0,0⟩
private def f214 : F := ⟨-3,-3,1,0,0,0⟩
private def p215 : Plan := ⟨[((0,9),f2),((1,9),f207),((2,9),f4),((3,8),f207),((3,7),f213),((4,6),f29),((5,6),f29)],6,f214⟩
private def d216 : Dual := (1,[(3,1),(6,1)])
private def d217 : Dual := (1,[(3,1),(6,2)])
private def d218 : Dual := (1,[(6,2)])
private def d219 : Dual := (1,[(1,2)])
private def v220 : List Dual := [d8,d8,d216,d217,d10,d216,d218,d219]
private def f221 : F := ⟨2,1,0,1,0,0⟩
private def f222 : F := ⟨-1,-1,1,0,0,0⟩
private def p223 : Plan := ⟨[((0,9),f2),((1,8),f59),((2,7),f221),((4,5),f222)],5,f19⟩
private def d224 : Dual := (1,[(4,1),(6,1)])
private def v225 : List Dual := [d7,d224,d217,d10]
private def p226 : Plan := ⟨[((0,9),f2),((1,8),f222),((2,7),f59),((4,5),f221)],5,f19⟩
private def v227 : List Dual := [d224,d7]
private def f228 : F := ⟨-3,-2,1,0,0,0⟩
private def p229 : Plan := ⟨[((0,9),f2),((1,9),f207),((2,9),f4),((3,8),f207),((3,7),f4),((3,6),f228),((4,6),f29),((5,6),f29)],6,f25⟩
private def v230 : List Dual := [d8,d8,d10,d77,d218,d219]
private def f231 : F := ⟨2,1,0,0,0,0⟩
private def p232 : Plan := ⟨[((0,9),f2),((1,8),f59),((2,7),f221),((3,6),f228),((4,5),f231)],5,f19⟩
private def v233 : List Dual := [d7,d10,d77]
private def p234 : Plan := ⟨[((0,9),f2),((1,8),f231),((2,7),f59),((3,6),f228),((4,5),f221)],5,f19⟩
private def v235 : List Dual := [d7,d10]
private def t18 : Tree := (.step p210 v211 (.cut f212 (.step p215 v220 (.step p223 v225 (.step p226 v227 (.endAt d10)))) (.step p229 v230 (.step p232 v233 (.step p234 v235 (.endAt d10))))))
private def f236 : F := ⟨-3,-1,1,0,0,0⟩
private def r237 : List F := [f1,f207,f236,f141,f24,f25]
private theorem s18 : Safe r237 r31 r35 4 := checks_sound t18 (by decide +kernel)
private def f238 : F := ⟨3,1,-1,0,0,0⟩
private def p239 : Plan := ⟨[((1,9),f30),((2,9),f130),((3,9),f222),((4,7),f29),((5,7),f29)],6,f222⟩
private def d240 : Dual := (1,[(5,1),(6,1)])
private def v241 : List Dual := [d8,d224,d240,d74,d7,d10,d9]
private def f242 : F := ⟨1,1,0,1,0,0⟩
private def f243 : F := ⟨-1,-1,1,-1,0,0⟩
private def p244 : Plan := ⟨[((1,9),f30),((2,8),f242),((3,7),f242),((3,6),f243)],6,f242⟩
private def d245 : Dual := (1,[(2,1),(3,1),(6,1)])
private def d246 : Dual := (1,[(2,1),(6,2)])
private def v247 : List Dual := [d245,d246,d8,d9,d10]
private def f248 : F := ⟨0,1,0,1,0,0⟩
private def f249 : F := ⟨2,-1,0,-1,0,0⟩
private def p250 : Plan := ⟨[((1,9),f2),((2,9),f248),((2,8),f249),((3,8),f248),((3,6),f243),((4,6),f242)],5,f242⟩
private def v251 : List Dual := [d8,d246,d8,d245]
private def t19 : Tree := (.step p239 v241 (.step p244 v247 (.step p250 v251 (.endAt d7))))
private def r252 : List F := [f238,f54,f207,f236,f141,f24,f25]
private def f253 : F := ⟨4,0,0,1,0,0⟩
private def r254 : List F := [f19,f30,f130,f222,f29,f29,f222,f4,f19,f253]
private theorem s19 : Safe r252 r254 r35 3 := checks_sound t19 (by decide +kernel)
private def f255 : F := ⟨4,1,-1,1,0,0⟩
private def f256 : F := ⟨3,1,-1,1,0,0⟩
private def f257 : F := ⟨-2,-2,1,0,0,0⟩
private def p258 : Plan := ⟨[((1,9),f30),((2,9),f130),((3,9),f30),((3,7),f236),((4,7),f29),((5,6),f29)],6,f257⟩
private def d259 : Dual := (1,[(6,1),(8,2)])
private def v260 : List Dual := [d9,d7,d259,d64,d204]
private def f261 : F := ⟨2,1,0,-1,0,0⟩
private def f262 : F := ⟨8,3,-2,0,0,0⟩
private def p263 : Plan := ⟨[((0,9),f2),((1,9),f29),((2,8),f4),((3,8),f261),((3,7),f130),((3,6),f2),((4,6),f236),((5,6),f236)],6,f262⟩
private def d264 : Dual := (1,[(0,2),(4,2),(8,1)])
private def d265 : Dual := (1,[(2,1),(8,2)])
private def d266 : Dual := (1,[(0,1),(4,1)])
private def v267 : List Dual := [d39,d9,d7,d7,d264,d265,d266]
private def p268 : Plan := ⟨[((0,9),f2),((1,8),f141),((2,7),f236),((3,6),f34),((4,5),f231)],5,f19⟩
private def d269 : Dual := (1,[(2,2),(8,1)])
private def v270 : List Dual := [d69,d7,d264,d269]
private def p271 : Plan := ⟨[((1,9),f30),((2,9),f130),((3,9),f30),((3,7),f236),((4,6),f29),((5,6),f29)],6,f214⟩
private def d272 : Dual := (1,[(5,1),(8,2)])
private def v273 : List Dual := [d9,d7,d272,d8,d10]
private def p274 : Plan := ⟨[((0,9),f2),((1,9),f29),((2,8),f221),((3,7),f30),((4,6),f236)],5,f236⟩
private def d275 : Dual := (1,[(1,1),(4,1),(8,1)])
private def d276 : Dual := (1,[(4,1),(8,2)])
private def d277 : Dual := (1,[(0,1),(3,1),(8,2)])
private def v278 : List Dual := [d7,d69,d275,d133,d9,d276,d62,d9,d277,d181]
private def f279 : F := ⟨-4,-1,1,0,0,0⟩
private def f280 : F := ⟨5,2,-1,1,0,0⟩
private def p281 : Plan := ⟨[((1,9),f33),((2,8),f279),((3,7),f236),((3,6),f280),((4,6),f30)],5,f30⟩
private def v282 : List Dual := [d133,d7,d8,d133,d275,d181,d133,d133,d181]
private def d283 : Dual := (3,[(2,1)])
private def f284 : F := ⟨-4,-1,1,-1,0,0⟩
private def f285 : F := ⟨1,-2,0,1,0,0⟩
private def p286 : Plan := ⟨[((1,9),f30),((2,9),f130),((3,9),f30),((3,7),f4),((3,6),f284),((4,6),f29),((5,6),f29)],6,f285⟩
private def v287 : List Dual := [d7,d10,d155]
private def f288 : F := ⟨-3,-2,1,-2,0,0⟩
private def p289 : Plan := ⟨[((0,9),f2),((1,9),f29),((2,8),f221),((3,7),f242),((3,6),f288),((4,6),f4)],5,f4⟩
private def d290 : Dual := (1,[(0,1),(3,1),(7,2)])
private def d291 : Dual := (1,[(3,1),(7,1)])
private def d292 : Dual := (1,[(2,1),(7,2)])
private def v293 : List Dual := [d290,d61,d291,d7,d292,d9]
private def f294 : F := ⟨-2,-1,1,-2,0,0⟩
private def p295 : Plan := ⟨[((1,9),f33),((2,8),f130),((3,7),f4),((3,6),f294),((4,6),f242)],5,f242⟩
private def d296 : Dual := (2,[(0,1),(1,1),(3,3),(7,3)])
private def v297 : List Dual := [d7,d296,d61,d9,d7,d7,d9]
private def t20 : Tree := (.cut f255 (.cut f256 (.step p258 v260 (.step p263 v267 (.step p268 v270 (.endAt d10)))) (.step p271 v273 (.step p274 v278 (.step p281 v282 (.endAt d283))))) (.step p286 v287 (.step p289 v293 (.step p295 v297 (.endAt d283)))))
private def r298 : List F := [f279,f54,f207,f236,f141,f24,f25]
private theorem s20 : Safe r298 r254 r35 3 := checks_sound t20 (by decide +kernel)
private def r299 : List F := [f54,f207,f236,f141,f24,f25]
private theorem s21 : Safe r299 r254 r35 3 := safeCut f238 s19 s20
private def p300 : Plan := ⟨[((0,9),f2),((3,9),f2),((3,8),f29),((3,6),f208),((4,6),f4)],5,f28⟩
private def v301 : List Dual := [d7,d69,d8,d10]
private theorem s22 : Safe r299 r31 r35 4 := safeMove p300 v301 (by decide +kernel) s21
private def r302 : List F := [f207,f236,f141,f24,f25]
private theorem s23 : Safe r302 r31 r35 4 := safeCut f1 s18 s22
private def f303 : F := ⟨5,2,0,-1,0,0⟩
private def f304 : F := ⟨4,2,0,-1,0,0⟩
private def f305 : F := ⟨3,1,0,-1,0,0⟩
private def f306 : F := ⟨-4,-2,1,1,0,0⟩
private def p307 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f231),((3,9),f305),((3,8),f306),((4,7),f29),((5,7),f29)],6,f222⟩
private def d308 : Dual := (1,[(8,1),(9,1)])
private def d309 : Dual := (1,[(9,1)])
private def v310 : List Dual := [d69,d8,d240,d308,d309,d10,d77]
private def f311 : F := ⟨1,-1,0,1,0,0⟩
private def f312 : F := ⟨3,3,0,-1,0,0⟩
private def f313 : F := ⟨12,6,-2,-3,0,0⟩
private def p314 : Plan := ⟨[((1,9),f311),((2,8),f54),((2,7),f312),((3,7),f304),((4,6),f306),((5,6),f306)],6,f313⟩
private def d315 : Dual := (1,[(0,2),(1,3)])
private def d316 : Dual := (1,[(5,2),(9,1)])
private def d317 : Dual := (1,[(0,1),(5,1)])
private def v318 : List Dual := [d309,d69,d8,d7,d240,d240,d315,d316,d219,d74,d317]
private def f319 : F := ⟨-5,-3,1,2,0,0⟩
private def f320 : F := ⟨7,5,0,-2,0,0⟩
private def p321 : Plan := ⟨[((0,8),f2),((1,8),f319),((2,8),f2),((2,7),f306),((3,6),f54),((4,5),f320)],5,f19⟩
private def d322 : Dual := (2,[(5,3),(6,2),(9,1)])
private def d323 : Dual := (1,[(2,2)])
private def d324 : Dual := (1,[(5,3),(6,2),(9,1)])
private def v325 : List Dual := [d322,d240,d69,d323,d315,d324]
private def d326 : Dual := (1,[(18,1)])
private def t24 : Tree := (.step p307 v310 (.step p314 v318 (.step p321 v325 (.endAt d326))))
private def f327 : F := ⟨-2,-1,0,1,0,0⟩
private def r328 : List F := [f238,f261,f305,f304,f303,f327,f236,f141,f24,f25]
private def f329 : F := ⟨5,1,0,0,0,0⟩
private def r330 : List F := [f2,f54,f231,f222,f29,f29,f222,f231,f54,f329]
private theorem s24 : Safe r328 r330 r35 3 := checks_sound t24 (by decide +kernel)
private def f331 : F := ⟨5,2,-1,0,0,0⟩
private def f332 : F := ⟨4,2,-1,0,0,0⟩
private def p333 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f231),((3,9),f305),((3,8),f54),((3,7),f236),((4,7),f29),((5,6),f29)],6,f257⟩
private def d334 : Dual := (1,[(9,1),(11,2)])
private def d335 : Dual := (1,[(0,1),(11,1)])
private def v336 : List Dual := [d61,d9,d61,d7,d334,d335,d7]
private def p337 : Plan := ⟨[((0,9),f2),((1,9),f130),((2,8),f231),((3,7),f304),((4,6),f306)],5,f306⟩
private def d338 : Dual := (2,[(7,1)])
private def d339 : Dual := (1,[(7,1),(8,1)])
private def d340 : Dual := (2,[(7,1),(8,2),(11,1)])
private def d341 : Dual := (1,[(0,1),(3,2)])
private def d342 : Dual := (1,[(2,1),(7,2),(11,1)])
private def d343 : Dual := (1,[(2,1),(3,1),(11,2)])
private def v344 : List Dual := [d338,d39,d339,d340,d341,d342,d61,d9,d61,d9,d343,d63]
private def f345 : F := ⟨-3,-2,1,1,0,0⟩
private def f346 : F := ⟨-5,-2,1,1,0,0⟩
private def p347 : Plan := ⟨[((1,9),f345),((1,8),f331),((2,8),f346),((3,7),f231),((4,6),f304)],5,f304⟩
private def d348 : Dual := (1,[(2,1),(7,1)])
private def d349 : Dual := (1,[(2,1),(7,1),(11,1)])
private def v350 : List Dual := [d340,d10,d348,d39,d69,d61,d9,d349,d133]
private def d351 : Dual := (3,[(2,1),(22,1),(27,1)])
private def p352 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f231),((3,9),f305),((3,8),f54),((3,7),f236),((4,6),f29),((5,6),f29)],6,f214⟩
private def d353 : Dual := (1,[(8,1),(11,2)])
private def v354 : List Dual := [d61,d9,d61,d7,d353,d8,d10]
private def f355 : F := ⟨3,2,0,-1,0,0⟩
private def f356 : F := ⟨-3,-1,0,2,0,0⟩
private def f357 : F := ⟨-4,-2,1,0,0,0⟩
private def p358 : Plan := ⟨[((0,9),f2),((1,9),f130),((2,8),f130),((2,7),f355),((3,7),f305),((4,7),f356),((4,6),f305),((4,5),f357)],5,f130⟩
private def d359 : Dual := (1,[(0,1),(3,1),(11,2)])
private def d360 : Dual := (1,[(1,1),(7,1)])
private def v361 : List Dual := [d338,d338,d9,d9,d155,d9,d10,d359,d360]
private def f362 : F := ⟨6,3,0,-2,0,0⟩
private def p363 : Plan := ⟨[((0,9),f2),((1,9),f130),((1,8),f357),((2,8),f305),((3,8),f356),((3,7),f305),((3,6),f356),((4,6),f362)],5,f362⟩
private def d364 : Dual := (1,[(3,1),(4,1)])
private def d365 : Dual := (1,[(4,2)])
private def d366 : Dual := (1,[(7,3)])
private def d367 : Dual := (1,[(3,3)])
private def v368 : List Dual := [d338,d10,d9,d155,d9,d155,d364,d365,d366,d367]
private def d369 : Dual := (4,[(16,1),(27,1)])
private def t25 : Tree := (.cut f332 (.step p333 v336 (.step p337 v344 (.step p347 v350 (.endAt d351)))) (.step p352 v354 (.step p358 v361 (.step p363 v368 (.endAt d369)))))
private def r370 : List F := [f331,f279,f261,f305,f304,f303,f327,f236,f141,f24,f25]
private theorem s25 : Safe r370 r330 r35 3 := checks_sound t25 (by decide +kernel)
private def f371 : F := ⟨-5,-2,1,0,0,0⟩
private def f372 : F := ⟨2,-1,0,0,0,0⟩
private def p373 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f231),((3,9),f305),((3,8),f54),((3,7),f231),((3,6),f371),((4,6),f29),((5,6),f29)],6,f372⟩
private def d374 : Dual := (1,[(10,1)])
private def v375 : List Dual := [d77,d7,d77,d10,d374]
private def f376 : F := ⟨2,1,-1,2,0,0⟩
private def f377 : F := ⟨-2,-1,1,-1,0,0⟩
private def f378 : F := ⟨3,1,-1,2,0,0⟩
private def p379 : Plan := ⟨[((0,9),f2),((1,9),f130),((2,8),f130),((2,7),f355),((3,7),f377),((4,6),f377),((4,5),f378)],5,f377⟩
private def d380 : Dual := (2,[(1,1),(2,1),(3,2),(11,1)])
private def d381 : Dual := (1,[(2,1),(3,1),(11,1)])
private def d382 : Dual := (1,[(1,1),(3,2),(11,1)])
private def d383 : Dual := (1,[(3,1),(11,2)])
private def v384 : List Dual := [d338,d338,d9,d380,d380,d10,d381,d10,d382,d383,d61]
private def f385 : F := ⟨5,2,-2,4,0,0⟩
private def f386 : F := ⟨1,1,1,-3,0,0⟩
private def p387 : Plan := ⟨[((0,9),f2),((1,9),f377),((1,8),f385),((2,8),f377),((3,7),f130),((4,6),f130),((4,5),f386)],5,f130⟩
private def d388 : Dual := (1,[(1,1),(3,3)])
private def v389 : List Dual := [d380,d120,d380,d338,d338,d388,d382,d10]
private def p390 : Plan := ⟨[((0,9),f2),((1,9),f130),((2,8),f130),((2,7),f355),((3,7),f130),((3,6),f294),((4,6),f130),((4,5),f2)],5,f130⟩
private def v391 : List Dual := [d338,d338,d9,d338,d10,d338,d383,d61]
private def p392 : Plan := ⟨[((0,9),f2),((1,9),f130),((1,8),f2),((2,8),f130),((3,7),f130),((3,6),f294),((4,6),f130),((4,5),f355)],5,f130⟩
private def v393 : List Dual := [d338,d338,d338,d10,d338,d9]
private def t26 : Tree := (.step p373 v375 (.cut f376 (.step p379 v384 (.step p387 v389 (.endAt d326))) (.step p390 v391 (.step p392 v393 (.endAt d69)))))
private def f394 : F := ⟨-6,-2,1,0,0,0⟩
private def r395 : List F := [f394,f279,f261,f305,f304,f303,f327,f236,f141,f24,f25]
private theorem s26 : Safe r395 r330 r35 3 := checks_sound t26 (by decide +kernel)
private def r396 : List F := [f279,f261,f305,f304,f303,f327,f236,f141,f24,f25]
private theorem s27 : Safe r396 r330 r35 3 := safeCut f331 s25 s26
private def r397 : List F := [f261,f305,f304,f303,f327,f236,f141,f24,f25]
private theorem s28 : Safe r397 r330 r35 3 := safeCut f238 s24 s27
private def p398 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f231),((3,8),f222),((4,7),f29),((5,7),f29)],6,f222⟩
private def d399 : Dual := (1,[(7,1),(9,1)])
private def d400 : Dual := (1,[(2,1),(6,1)])
private def v401 : List Dual := [d69,d399,d308,d309,d10,d400,d7,d8]
private def f402 : F := ⟨0,-1,1,0,0,0⟩
private def f403 : F := ⟨4,3,-1,0,0,0⟩
private def p404 : Plan := ⟨[((1,9),f402),((1,8),f131),((2,8),f208),((2,7),f403),((3,7),f29),((4,7),f257),((4,6),f29)],5,f222⟩
private def d405 : Dual := (1,[(6,1),(9,1)])
private def v406 : List Dual := [d308,d10,d77,d44,d405,d308]
private def f407 : F := ⟨2,1,-1,1,0,0⟩
private def f408 : F := ⟨-4,-3,2,0,0,0⟩
private def f409 : F := ⟨5,4,-1,0,0,0⟩
private def p410 : Plan := ⟨[((1,9),f222),((1,8),f2),((2,8),f407),((3,7),f408),((4,6),f409)],5,f409⟩
private def d411 : Dual := (1,[(6,1),(7,1),(9,2)])
private def d412 : Dual := (1,[(6,3),(9,4)])
private def d413 : Dual := (1,[(0,3),(2,3)])
private def d414 : Dual := (1,[(0,3),(2,2)])
private def d415 : Dual := (1,[(2,1),(6,3),(9,2)])
private def d416 : Dual := (1,[(2,1),(6,2),(9,1)])
private def d417 : Dual := (1,[(0,2),(2,1)])
private def v418 : List Dual := [d399,d10,d411,d133,d266,d412,d413,d414,d415,d416,d417]
private def d419 : Dual := (2,[(2,1),(26,1)])
private def t29 : Tree := (.step p398 v401 (.step p404 v406 (.step p410 v418 (.endAt d419))))
private def f420 : F := ⟨-3,-1,0,1,0,0⟩
private def r421 : List F := [f175,f420,f305,f304,f303,f327,f236,f141,f24,f25]
private theorem s29 : Safe r421 r330 r35 3 := checks_sound t29 (by decide +kernel)
private def f422 : F := ⟨1,1,-1,1,0,0⟩
private def p423 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f231),((3,8),f54),((3,7),f146),((4,7),f29),((5,6),f29)],6,f257⟩
private def v424 : List Dual := [d61,d61,d7,d334,d335,d7,d39,d9]
private def f425 : F := ⟨2,2,-1,1,0,0⟩
private def p426 : Plan := ⟨[((0,9),f2),((1,9),f257),((1,8),f425),((2,8),f231),((3,7),f29),((4,7),f2),((4,6),f29),((4,5),f228)],5,f231⟩
private def d427 : Dual := (1,[(8,1),(11,1)])
private def v428 : List Dual := [d427,d10,d381,d343,d266]
private def f429 : F := ⟨-7,-5,2,0,0,0⟩
private def f430 : F := ⟨3,3,-1,1,0,0⟩
private def f431 : F := ⟨0,-2,1,-1,0,0⟩
private def p432 : Plan := ⟨[((0,9),f2),((1,9),f231),((1,8),f429),((2,8),f430),((3,7),f430),((3,6),f431),((4,6),f29),((5,6),f29)],6,f422⟩
private def d433 : Dual := (1,[(2,2),(3,2),(11,3)])
private def d434 : Dual := (1,[(2,1),(11,2)])
private def v435 : List Dual := [d433,d8,d8,d434,d10,d434,d10]
private def p436 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f231),((3,8),f54),((3,7),f146),((4,6),f29),((5,6),f29)],6,f214⟩
private def v437 : List Dual := [d61,d61,d7,d353,d8,d10,d39,d9]
private def f438 : F := ⟨6,5,-1,0,0,0⟩
private def p439 : Plan := ⟨[((0,9),f2),((1,9),f214),((1,8),f430),((2,8),f214),((2,7),f438),((4,7),f214),((4,5),f47)],5,f214⟩
private def v440 : List Dual := [d343,d8,d343,d181,d343,d353]
private def f441 : F := ⟨-6,-6,2,-1,0,0⟩
private def f442 : F := ⟨-15,-13,3,0,0,0⟩
private def p443 : Plan := ⟨[((0,9),f2),((1,9),f214),((1,8),f47),((2,8),f430),((3,8),f441),((3,7),f430),((3,6),f214),((4,6),f438),((5,6),f438)],6,f442⟩
private def d444 : Dual := (1,[(0,2),(3,1),(11,3)])
private def d445 : Dual := (1,[(0,3),(3,3),(11,7)])
private def v446 : List Dual := [d343,d8,d444,d8,d343,d181,d181,d445]
private def t30 : Tree := (.cut f422 (.step p423 v424 (.step p426 v428 (.step p432 v435 (.endAt d326)))) (.step p436 v437 (.step p439 v440 (.step p443 v446 (.endAt d326)))))
private def r447 : List F := [f407,f12,f420,f305,f304,f303,f327,f236,f141,f24,f25]
private theorem s30 : Safe r447 r330 r35 3 := checks_sound t30 (by decide +kernel)
private def f448 : F := ⟨-1,-2,0,1,0,0⟩
private def p449 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f231),((3,8),f54),((3,7),f231),((3,6),f377),((4,6),f29),((5,6),f29)],6,f448⟩
private def d450 : Dual := (2,[(6,1),(10,3)])
private def v451 : List Dual := [d77,d77,d10,d450,d9,d7]
private def f452 : F := ⟨1,-1,-1,2,0,0⟩
private def f453 : F := ⟨0,-1,-1,2,0,0⟩
private def f454 : F := ⟨4,4,0,-1,0,0⟩
private def p455 : Plan := ⟨[((0,9),f2),((1,9),f448),((1,8),f50),((2,8),f448),((2,7),f454),((3,7),f377),((4,7),f452),((4,6),f377),((4,5),f47)],5,f448⟩
private def d456 : Dual := (1,[(8,1),(12,1)])
private def d457 : Dual := (2,[(8,1),(12,3)])
private def v458 : List Dual := [d456,d456,d69,d7,d10,d7,d457]
private def f459 : F := ⟨-1,1,1,-1,0,0⟩
private def f460 : F := ⟨1,-4,-2,4,0,0⟩
private def f461 : F := ⟨2,3,1,-2,0,0⟩
private def p462 : Plan := ⟨[((0,9),f2),((1,9),f448),((1,8),f47),((2,8),f459),((3,7),f459),((3,6),f460),((4,6),f461)],5,f461⟩
private def d463 : Dual := (2,[(2,1),(3,1)])
private def d464 : Dual := (1,[(0,2),(12,2)])
private def d465 : Dual := (2,[(2,1),(3,1),(5,2)])
private def d466 : Dual := (1,[(4,1),(12,1)])
private def d467 : Dual := (1,[(0,1),(12,2)])
private def v468 : List Dual := [d456,d463,d463,d464,d465,d98,d466,d69,d467,d115]
private def d469 : Dual := (4,[(16,1),(24,1),(32,1)])
private def p470 : Plan := ⟨[((0,9),f2),((1,9),f448),((1,8),f50),((2,8),f448),((2,7),f454),((3,7),f377),((4,6),f377),((4,5),f378)],5,f377⟩
private def d471 : Dual := (2,[(2,1),(3,1),(12,1)])
private def v472 : List Dual := [d456,d456,d69,d7,d7,d8,d471,d8,d10]
private def f473 : F := ⟨4,0,-2,4,0,0⟩
private def f474 : F := ⟨3,5,1,-3,0,0⟩
private def p475 : Plan := ⟨[((0,9),f2),((1,9),f377),((1,8),f473),((2,8),f377),((2,7),f50),((3,7),f448),((4,6),f448),((4,5),f474)],5,f448⟩
private def v476 : List Dual := [d7,d219,d7,d456,d456,d317,d457,d10,d8]
private def f477 : F := ⟨-1,1,1,-2,0,0⟩
private def p478 : Plan := ⟨[((0,9),f2),((1,9),f448),((1,8),f50),((2,8),f448),((2,7),f454),((3,7),f448),((3,6),f477),((4,6),f448),((4,5),f47)],5,f448⟩
private def d479 : Dual := (1,[(7,1),(11,1)])
private def d480 : Dual := (2,[(7,1),(11,3)])
private def v481 : List Dual := [d479,d479,d39,d479,d10,d479,d480]
private def p482 : Plan := ⟨[((0,9),f2),((1,9),f448),((1,8),f47),((2,8),f448),((2,7),f50),((3,7),f448),((3,6),f477),((4,6),f448),((4,5),f454)],5,f448⟩
private def v483 : List Dual := [d479,d479,d479,d10,d479,d39,d480]
private def t31 : Tree := (.step p449 v451 (.cut f452 (.cut f453 (.step p455 v458 (.step p462 v468 (.endAt d469))) (.step p470 v472 (.step p475 v476 (.endAt d326)))) (.step p478 v481 (.step p482 v483 (.endAt d69)))))
private def f484 : F := ⟨-3,-1,1,-1,0,0⟩
private def r485 : List F := [f484,f12,f420,f305,f304,f303,f327,f236,f141,f24,f25]
private theorem s31 : Safe r485 r330 r35 3 := checks_sound t31 (by decide +kernel)
private def r486 : List F := [f12,f420,f305,f304,f303,f327,f236,f141,f24,f25]
private theorem s32 : Safe r486 r330 r35 3 := safeCut f407 s30 s31
private def r487 : List F := [f420,f305,f304,f303,f327,f236,f141,f24,f25]
private theorem s33 : Safe r487 r330 r35 3 := safeCut f175 s29 s32
private def r488 : List F := [f305,f304,f303,f327,f236,f141,f24,f25]
private theorem s34 : Safe r488 r330 r35 3 := safeCut f261 s28 s33
private def p489 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f303),((2,8),f420),((3,8),f222),((4,7),f29),((5,7),f29)],6,f222⟩
private def d490 : Dual := (1,[(6,1),(8,1)])
private def d491 : Dual := (1,[(8,1)])
private def v492 : List Dual := [d39,d7,d8,d490,d339,d491,d10,d69]
private def f493 : F := ⟨5,3,0,-1,0,0⟩
private def f494 : F := ⟨-2,0,0,1,0,0⟩
private def p495 : Plan := ⟨[((1,9),f402),((1,8),f131),((2,8),f493),((3,7),f494),((4,6),f222)],5,f222⟩
private def d496 : Dual := (2,[(0,2),(1,1),(4,1)])
private def d497 : Dual := (2,[(1,1),(4,1)])
private def d498 : Dual := (1,[(0,1),(1,1)])
private def d499 : Dual := (1,[(2,1),(5,1),(8,2)])
private def d500 : Dual := (1,[(1,2),(8,1)])
private def d501 : Dual := (1,[(1,1),(5,1),(8,2)])
private def v502 : List Dual := [d339,d496,d7,d497,d490,d339,d498,d499,d269,d500,d501,d44]
private def f503 : F := ⟨-6,-4,1,1,0,0⟩
private def f504 : F := ⟨4,4,-1,0,0,0⟩
private def p505 : Plan := ⟨[((1,9),f222),((1,8),f2),((2,8),f222),((2,7),f131),((3,7),f493),((4,7),f503),((4,6),f504)],5,f494⟩
private def v506 : List Dual := [d490,d490,d496,d7,d501,d10,d39,d499,d498]
private def d507 : Dual := (2,[(2,1),(25,1)])
private def t35 : Tree := (.step p489 v492 (.step p495 v502 (.step p505 v506 (.endAt d507))))
private def f508 : F := ⟨-4,-1,0,1,0,0⟩
private def r509 : List F := [f238,f508,f304,f303,f327,f236,f141,f24,f25]
private theorem s35 : Safe r509 r330 r35 3 := checks_sound t35 (by decide +kernel)
private def p510 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f303),((2,8),f420),((3,8),f30),((3,7),f236),((4,7),f29),((5,6),f29)],6,f257⟩
private def d511 : Dual := (1,[(8,1),(10,2)])
private def d512 : Dual := (1,[(0,1),(10,1)])
private def v513 : List Dual := [d77,d39,d9,d7,d511,d512,d7]
private def f514 : F := ⟨-7,-4,1,1,0,0⟩
private def f515 : F := ⟨1,-1,1,-1,0,0⟩
private def p516 : Plan := ⟨[((0,9),f2),((1,9),f257),((1,8),f425),((2,8),f303),((3,8),f514),((3,7),f409),((4,6),f494),((4,5),f515)],5,f494⟩
private def d517 : Dual := (1,[(7,1),(10,1)])
private def d518 : Dual := (1,[(2,1),(3,1),(10,2)])
private def d519 : Dual := (2,[(3,1),(6,1)])
private def d520 : Dual := (1,[(2,1),(4,1),(10,2)])
private def d521 : Dual := (1,[(2,1),(4,1),(10,3)])
private def v522 : List Dual := [d517,d124,d39,d518,d10,d519,d520,d77,d521,d133]
private def f523 : F := ⟨1,-3,2,-2,0,0⟩
private def f524 : F := ⟨-7,-2,0,2,0,0⟩
private def p525 : Plan := ⟨[((0,9),f2),((1,9),f494),((1,8),f523),((2,8),f494),((2,7),f425),((3,7),f303),((4,7),f524),((4,6),f303)],5,f494⟩
private def d526 : Dual := (1,[(2,2),(4,2),(10,5)])
private def d527 : Dual := (1,[(3,2)])
private def v528 : List Dual := [d519,d526,d519,d124,d39,d527,d39,d77]
private def d529 : Dual := (4,[(16,1),(23,1)])
private def p530 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f303),((2,8),f420),((3,8),f30),((3,7),f236),((4,6),f29),((5,6),f29)],6,f214⟩
private def d531 : Dual := (1,[(7,1),(10,2)])
private def v532 : List Dual := [d77,d39,d9,d7,d531,d8,d10]
private def f533 : F := ⟨6,3,0,-1,0,0⟩
private def f534 : F := ⟨9,4,0,-2,0,0⟩
private def p535 : Plan := ⟨[((0,9),f2),((1,9),f214),((1,8),f430),((2,8),f533),((3,7),f420),((4,7),f534),((4,6),f420),((4,5),f514)],5,f533⟩
private def d536 : Dual := (1,[(2,1),(10,2)])
private def d537 : Dual := (2,[(1,2),(3,1),(6,1)])
private def d538 : Dual := (1,[(0,1),(3,1),(10,3)])
private def v539 : List Dual := [d536,d537,d69,d9,d365,d9,d518,d69,d538,d181]
private def f540 : F := ⟨-16,-10,2,2,0,0⟩
private def f541 : F := ⟨-6,-1,-1,3,0,0⟩
private def f542 : F := ⟨12,5,0,-3,0,0⟩
private def p543 : Plan := ⟨[((0,9),f2),((1,9),f533),((1,8),f540),((2,8),f533),((2,7),f541),((3,7),f533),((3,6),f534),((4,6),f420),((5,6),f420)],6,f542⟩
private def d544 : Dual := (1,[(0,1),(2,1),(3,2),(10,5)])
private def d545 : Dual := (1,[(4,3),(10,1)])
private def v546 : List Dual := [d69,d544,d69,d388,d69,d365,d9,d9,d545]
private def t36 : Tree := (.cut f332 (.step p510 v513 (.step p516 v522 (.step p525 v528 (.endAt d529)))) (.step p530 v532 (.step p535 v539 (.step p543 v546 (.endAt d326)))))
private def r547 : List F := [f331,f279,f508,f304,f303,f327,f236,f141,f24,f25]
private theorem s36 : Safe r547 r330 r35 3 := checks_sound t36 (by decide +kernel)
private def p548 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,9),f303),((2,8),f420),((3,8),f30),((3,7),f231),((3,6),f371),((4,6),f29),((5,6),f29)],6,f372⟩
private def v549 : List Dual := [d69,d9,d7,d10,d309]
private def f550 : F := ⟨14,6,-1,-2,0,0⟩
private def f551 : F := ⟨-2,1,0,1,0,0⟩
private def f552 : F := ⟨-8,-3,1,1,0,0⟩
private def f553 : F := ⟨12,4,-1,-1,0,0⟩
private def p554 : Plan := ⟨[((0,9),f2),((1,9),f372),((1,8),f551),((2,8),f533),((3,7),f552),((4,6),f552),((4,5),f553)],5,f552⟩
private def d555 : Dual := (2,[(1,1),(2,1),(3,2),(10,1)])
private def d556 : Dual := (2,[(0,2),(3,1),(6,1),(10,2)])
private def d557 : Dual := (1,[(2,1),(3,1),(10,1)])
private def d558 : Dual := (1,[(1,1),(3,2),(10,2)])
private def d559 : Dual := (1,[(3,1),(10,3)])
private def v560 : List Dual := [d374,d519,d69,d555,d555,d556,d557,d10,d558,d559,d39]
private def f561 : F := ⟨22,6,-2,-2,0,0⟩
private def p562 : Plan := ⟨[((0,9),f2),((1,9),f552),((1,8),f561),((2,8),f552),((2,7),f551),((3,7),f533),((4,6),f552)],5,f552⟩
private def d563 : Dual := (2,[(0,4),(3,3),(6,1),(10,8)])
private def v564 : List Dual := [d555,d563,d555,d519,d69,d555,d557,d10,d558,d558,d10]
private def d565 : Dual := (4,[(16,1),(21,1),(23,1)])
private def f566 : F := ⟨-14,-6,1,2,0,0⟩
private def f567 : F := ⟨-2,-2,0,1,0,0⟩
private def p568 : Plan := ⟨[((0,9),f2),((1,9),f372),((1,8),f551),((2,8),f533),((3,7),f533),((3,6),f566),((4,6),f533),((4,5),f567)],5,f533⟩
private def d569 : Dual := (2,[(3,1),(6,1),(10,2)])
private def v570 : List Dual := [d374,d519,d69,d69,d10,d69,d569,d69,d559,d39]
private def f571 : F := ⟨-6,-6,0,2,0,0⟩
private def p572 : Plan := ⟨[((0,9),f2),((1,9),f533),((1,8),f571),((2,8),f533),((2,7),f551),((3,7),f533),((3,6),f566),((4,6),f533)],5,f533⟩
private def d573 : Dual := (2,[(3,3),(6,1),(10,8)])
private def v574 : List Dual := [d69,d573,d69,d519,d69,d10,d69,d69]
private def d575 : Dual := (4,[(7,1),(24,1)])
private def t37 : Tree := (.step p548 v549 (.cut f550 (.step p554 v560 (.step p562 v564 (.endAt d565))) (.step p568 v570 (.step p572 v574 (.endAt d575)))))
private def r576 : List F := [f394,f279,f508,f304,f303,f327,f236,f141,f24,f25]
private theorem s37 : Safe r576 r330 r35 3 := checks_sound t37 (by decide +kernel)
private def r577 : List F := [f279,f508,f304,f303,f327,f236,f141,f24,f25]
private theorem s38 : Safe r577 r330 r35 3 := safeCut f331 s36 s37
private def r578 : List F := [f508,f304,f303,f327,f236,f141,f24,f25]
private theorem s39 : Safe r578 r330 r35 3 := safeCut f238 s35 s38
private def r579 : List F := [f304,f303,f327,f236,f141,f24,f25]
private theorem s40 : Safe r579 r330 r35 3 := safeCut f305 s34 s39
private def f580 : F := ⟨-2,-1,-1,1,0,0⟩
private def p581 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,8),f231),((3,8),f222),((4,7),f29),((5,7),f29)],6,f222⟩
private def d582 : Dual := (1,[(5,1),(7,1)])
private def d583 : Dual := (1,[(6,1),(7,1)])
private def v584 : List Dual := [d9,d582,d583,d61,d10,d204,d7,d8]
private def p585 : Plan := ⟨[((1,9),f402),((1,8),f131),((3,8),f208),((3,7),f29),((3,6),f332),((4,6),f222)],5,f222⟩
private def v586 : List Dual := [d583,d10,d39,d44,d582,d583,d61,d61]
private def f587 : F := ⟨-5,-3,2,0,0,0⟩
private def p588 : Plan := ⟨[((1,9),f222),((1,8),f2),((2,8),f222),((2,7),f131),((3,7),f332),((4,7),f587),((4,6),f403)],5,f24⟩
private def d589 : Dual := (1,[(4,2),(7,1)])
private def v590 : List Dual := [d582,d582,d10,d44,d589,d44,d77,d61]
private def d591 : Dual := (2,[(2,1),(24,1)])
private def t41 : Tree := (.step p581 v584 (.step p585 v586 (.step p588 v590 (.endAt d591))))
private def f592 : F := ⟨-5,-2,0,1,0,0⟩
private def r593 : List F := [f580,f592,f303,f327,f236,f141,f24,f25]
private theorem s41 : Safe r593 r330 r35 3 := checks_sound t41 (by decide +kernel)
private def f594 : F := ⟨-3,-2,0,1,0,0⟩
private def f595 : F := ⟨2,1,1,-1,0,0⟩
private def p596 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,8),f231),((3,8),f594),((3,7),f595),((4,7),f29),((5,6),f29)],6,f257⟩
private def d597 : Dual := (3,[(3,2),(5,1),(9,1)])
private def d598 : Dual := (1,[(7,1),(9,2)])
private def d599 : Dual := (1,[(0,1),(9,1)])
private def v600 : List Dual := [d69,d597,d7,d598,d599,d7,d39,d9]
private def p601 : Plan := ⟨[((0,9),f2),((1,9),f257),((1,8),f425),((3,8),f257),((3,6),f409),((4,6),f257),((4,5),f29)],5,f257⟩
private def v602 : List Dual := [d405,d8,d405,d266,d405,d598]
private def f603 : F := ⟨-7,-6,2,0,0,0⟩
private def p604 : Plan := ⟨[((0,9),f2),((1,9),f257),((1,8),f29),((2,8),f257),((2,7),f425),((3,7),f409),((4,7),f603),((4,6),f409)],5,f257⟩
private def d605 : Dual := (1,[(2,2),(3,2),(9,4)])
private def v606 : List Dual := [d405,d405,d8,d266,d605,d266,d598]
private def d607 : Dual := (4,[(16,1),(22,1),(23,1),(29,1)])
private def p608 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,8),f231),((3,8),f594),((3,7),f595),((4,6),f29),((5,6),f29)],6,f214⟩
private def d609 : Dual := (1,[(6,1),(9,2)])
private def v610 : List Dual := [d69,d597,d7,d609,d8,d10,d39,d9]
private def f611 : F := ⟨-4,-4,1,0,0,0⟩
private def p612 : Plan := ⟨[((0,9),f2),((1,9),f214),((1,8),f430),((2,8),f29),((3,8),f611),((3,7),f438),((4,6),f231),((4,5),f228)],5,f231⟩
private def d613 : Dual := (1,[(2,1),(3,1),(9,2)])
private def d614 : Dual := (1,[(0,1),(3,1),(9,2)])
private def d615 : Dual := (1,[(2,1),(3,1),(9,1)])
private def v616 : List Dual := [d613,d8,d614,d181,d615,d614,d181]
private def f617 : F := ⟨-8,-6,2,0,0,0⟩
private def p618 : Plan := ⟨[((0,9),f2),((1,9),f231),((1,8),f617),((2,8),f231),((2,7),f430),((3,7),f29),((4,7),f2),((4,6),f29)],5,f231⟩
private def d619 : Dual := (1,[(0,1),(2,1),(3,2),(9,3)])
private def v620 : List Dual := [d619,d8]
private def d621 : Dual := (4,[(16,1)])
private def t42 : Tree := (.cut f166 (.step p596 v600 (.step p601 v602 (.step p604 v606 (.endAt d607)))) (.step p608 v610 (.step p612 v616 (.step p618 v620 (.endAt d621)))))
private def f622 : F := ⟨1,1,1,-1,0,0⟩
private def r623 : List F := [f175,f622,f592,f303,f327,f236,f141,f24,f25]
private theorem s42 : Safe r623 r330 r35 3 := checks_sound t42 (by decide +kernel)
private def f624 : F := ⟨-3,-3,0,1,0,0⟩
private def p625 : Plan := ⟨[((0,9),f2),((1,9),f54),((2,8),f231),((3,8),f594),((3,7),f231),((3,6),f146),((4,6),f29),((5,6),f29)],6,f624⟩
private def d626 : Dual := (3,[(2,2),(4,1),(8,1)])
private def d627 : Dual := (3,[(2,1),(4,2),(8,5)])
private def v628 : List Dual := [d39,d626,d10,d627,d9,d7]
private def f629 : F := ⟨3,3,0,0,0,0⟩
private def f630 : F := ⟨-4,-4,0,1,0,0⟩
private def f631 : F := ⟨5,4,1,-2,0,0⟩
private def p632 : Plan := ⟨[((0,9),f2),((1,9),f624),((1,8),f629),((2,8),f29),((3,8),f630),((3,7),f29),((3,6),f631),((4,6),f624),((4,5),f47)],5,f624⟩
private def d633 : Dual := (3,[(2,2),(4,1),(8,4)])
private def v634 : List Dual := [d633,d265,d133,d633,d627]
private def f635 : F := ⟨-9,-8,-1,3,0,0⟩
private def f636 : F := ⟨6,5,1,-2,0,0⟩
private def p637 : Plan := ⟨[((0,9),f2),((1,9),f624),((1,8),f47),((2,8),f624),((2,7),f629),((3,7),f636),((4,6),f624)],5,f624⟩
private def d638 : Dual := (3,[(3,2),(5,1),(9,4)])
private def d639 : Dual := (2,[(1,1),(2,1),(4,2)])
private def d640 : Dual := (3,[(3,1),(5,2),(9,5)])
private def d641 : Dual := (1,[(1,1),(4,2)])
private def v642 : List Dual := [d638,d638,d639,d638,d640,d641,d10,d10,d641]
private def d643 : Dual := (4,[(16,1),(23,1),(29,1)])
private def f644 : F := ⟨9,8,1,-3,0,0⟩
private def p645 : Plan := ⟨[((0,9),f2),((1,9),f624),((1,8),f47),((2,8),f624),((2,7),f629),((3,7),f624),((3,6),f644),((4,6),f624)],5,f624⟩
private def v646 : List Dual := [d638,d638,d638,d10,d638,d640]
private def t43 : Tree := (.step p625 v628 (.step p632 v634 (.cut f635 (.step p637 v642 (.endAt d643)) (.step p645 v646 (.endAt d643)))))
private def r647 : List F := [f12,f622,f592,f303,f327,f236,f141,f24,f25]
private theorem s43 : Safe r647 r330 r35 3 := checks_sound t43 (by decide +kernel)
private def r648 : List F := [f622,f592,f303,f327,f236,f141,f24,f25]
private theorem s44 : Safe r648 r330 r35 3 := safeCut f175 s42 s43
private def r649 : List F := [f592,f303,f327,f236,f141,f24,f25]
private theorem s45 : Safe r649 r330 r35 3 := safeCut f580 s41 s44
private def r650 : List F := [f303,f327,f236,f141,f24,f25]
private theorem s46 : Safe r650 r330 r35 3 := safeCut f304 s40 s45
private def f651 : F := ⟨4,1,0,0,0,0⟩
private def p652 : Plan := ⟨[((0,9),f2),((1,9),f651),((1,8),f592),((2,8),f231),((3,8),f222),((4,7),f29),((5,7),f29)],6,f222⟩
private def v653 : List Dual := [d8,d224,d240,d77,d10,d9]
private def f654 : F := ⟨3,0,1,-1,0,0⟩
private def f655 : F := ⟨6,2,-1,0,0,0⟩
private def f656 : F := ⟨-5,-1,0,1,0,0⟩
private def f657 : F := ⟨7,3,0,-1,0,0⟩
private def p658 : Plan := ⟨[((1,9),f402),((1,8),f655),((2,8),f656),((3,7),f508),((3,6),f657),((4,6),f222)],5,f222⟩
private def d659 : Dual := (4,[(2,3),(3,1)])
private def v660 : List Dual := [d583,d8,d7,d659,d498,d582,d583,d40,d10,d10,d40]
private def p661 : Plan := ⟨[((1,9),f222),((1,8),f2),((2,8),f222),((2,7),f655),((3,7),f47),((4,6),f508)],5,f508⟩
private def d662 : Dual := (1,[(4,1),(7,2)])
private def v663 : List Dual := [d582,d582,d8,d659,d463,d498,d348,d662,d8]
private def f664 : F := ⟨-3,0,-1,1,0,0⟩
private def p665 : Plan := ⟨[((1,9),f402),((1,8),f655),((2,8),f208),((2,7),f664),((3,7),f222),((3,6),f403),((4,6),f222)],5,f222⟩
private def v666 : List Dual := [d583,d8,d39,d10,d582,d8,d582,d583]
private def f667 : F := ⟨-6,-3,0,1,0,0⟩
private def p668 : Plan := ⟨[((1,9),f222),((1,8),f2),((2,8),f222),((2,7),f655),((3,7),f47),((4,6),f47),((4,5),f667)],5,f47⟩
private def d669 : Dual := (1,[(0,1),(4,1),(7,2)])
private def v670 : List Dual := [d582,d582,d8,d669,d662,d8]
private def t47 : Tree := (.step p652 v653 (.cut f654 (.step p658 v660 (.step p661 v663 (.endAt d591))) (.step p665 v666 (.step p668 v670 (.endAt d326)))))
private def f671 : F := ⟨-6,-2,0,1,0,0⟩
private def r672 : List F := [f238,f671,f327,f236,f141,f24,f25]
private theorem s47 : Safe r672 r330 r35 3 := checks_sound t47 (by decide +kernel)
private def p673 : Plan := ⟨[((0,9),f2),((1,9),f651),((1,8),f592),((2,8),f231),((3,8),f30),((3,7),f236),((4,7),f29),((5,6),f29)],6,f257⟩
private def v674 : List Dual := [d9,d7,d259,d64,d7]
private def f675 : F := ⟨2,0,1,-1,0,0⟩
private def f676 : F := ⟨7,4,-1,0,0,0⟩
private def p677 : Plan := ⟨[((0,9),f2),((1,9),f257),((1,8),f676),((2,8),f592),((3,8),f654),((3,7),f592),((3,6),f409),((4,6),f257),((4,5),f29)],5,f257⟩
private def v678 : List Dual := [d517,d9,d69,d10,d69,d7,d517,d511]
private def f679 : F := ⟨0,2,-1,1,0,0⟩
private def p680 : Plan := ⟨[((0,9),f2),((1,9),f257),((1,8),f29),((2,8),f257),((2,7),f676),((3,7),f679),((4,6),f257)],5,f257⟩
private def d681 : Dual := (1,[(2,2),(5,1)])
private def d682 : Dual := (1,[(0,1),(4,1),(10,3)])
private def v683 : List Dual := [d517,d517,d9,d98,d517,d511,d681,d682,d682,d681]
private def d684 : Dual := (4,[(16,1),(24,1),(30,1)])
private def f685 : F := ⟨8,4,0,-1,0,0⟩
private def f686 : F := ⟨4,1,1,-1,0,0⟩
private def p687 : Plan := ⟨[((0,9),f2),((1,9),f257),((1,8),f676),((2,8),f592),((3,7),f592),((3,6),f685),((4,6),f592),((4,5),f686)],5,f592⟩
private def d688 : Dual := (4,[(5,3),(6,1),(10,1)])
private def v689 : List Dual := [d517,d9,d69,d69,d40,d69,d8,d688,d8,d10]
private def f690 : F := ⟨7,1,2,-2,0,0⟩
private def p691 : Plan := ⟨[((0,9),f2),((1,9),f592),((1,8),f690),((2,8),f592),((2,7),f676),((3,7),f592),((3,6),f685),((4,6),f592)],5,f592⟩
private def v692 : List Dual := [d69,d219,d69,d9,d69,d40,d69,d688]
private def d693 : Dual := (4,[(16,1),(20,1),(24,1),(30,1)])
private def p694 : Plan := ⟨[((0,9),f2),((1,9),f257),((1,8),f676),((2,8),f257),((2,7),f664),((3,7),f257),((3,6),f409),((4,6),f257),((4,5),f29)],5,f257⟩
private def v695 : List Dual := [d405,d7,d405,d10,d405,d8,d405,d598]
private def p696 : Plan := ⟨[((0,9),f2),((1,9),f257),((1,8),f29),((2,8),f257),((2,7),f676),((3,7),f257),((3,6),f409),((4,6),f257),((4,5),f664)],5,f257⟩
private def v697 : List Dual := [d405,d405,d7,d405,d8,d405,d10,d598]
private def t48 : Tree := (.step p673 v674 (.cut f654 (.cut f675 (.step p677 v678 (.step p680 v683 (.endAt d684))) (.step p687 v689 (.step p691 v692 (.endAt d693)))) (.step p694 v695 (.step p696 v697 (.endAt d326)))))
private def r698 : List F := [f332,f331,f279,f671,f327,f236,f141,f24,f25]
private theorem s48 : Safe r698 r330 r35 3 := checks_sound t48 (by decide +kernel)
private def p699 : Plan := ⟨[((0,9),f2),((1,9),f651),((1,8),f592),((2,8),f231),((3,8),f30),((3,7),f236),((4,6),f29),((5,6),f29)],6,f214⟩
private def f700 : F := ⟨1,-2,1,-1,0,0⟩
private def f701 : F := ⟨8,5,-1,0,0,0⟩
private def p702 : Plan := ⟨[((0,9),f2),((1,9),f214),((1,8),f701),((2,8),f508),((3,7),f231),((4,6),f231),((4,5),f228)],5,f231⟩
private def d703 : Dual := (1,[(3,1),(9,2)])
private def d704 : Dual := (4,[(4,3),(5,1)])
private def d705 : Dual := (1,[(3,1),(9,1)])
private def v706 : List Dual := [d703,d7,d704,d705,d39,d44,d10,d204]
private def p707 : Plan := ⟨[((0,9),f2),((1,9),f231),((1,8),f617),((2,8),f231),((2,7),f701),((3,7),f508),((4,6),f231)],5,f231⟩
private def d708 : Dual := (1,[(1,1),(3,1),(9,3)])
private def v709 : List Dual := [d708,d7,d704,d39,d44,d44,d39]
private def f710 : F := ⟨-1,2,-1,1,0,0⟩
private def p711 : Plan := ⟨[((0,9),f2),((1,9),f214),((1,8),f701),((2,8),f214),((2,7),f710),((3,7),f231),((4,6),f231),((4,5),f228)],5,f231⟩
private def d712 : Dual := (1,[(1,1),(9,2)])
private def v713 : List Dual := [d703,d7,d703,d10,d705,d712,d7]
private def f714 : F := ⟨4,6,-2,1,0,0⟩
private def p715 : Plan := ⟨[((0,9),f2),((1,9),f231),((1,8),f617),((2,8),f231),((2,7),f701),((3,7),f214),((4,6),f214),((4,5),f714)],5,f214⟩
private def v716 : List Dual := [d708,d7,d703,d703,d44,d609,d7,d712]
private def t49 : Tree := (.step p699 v273 (.cut f700 (.step p702 v706 (.step p707 v709 (.endAt d621))) (.step p711 v713 (.step p715 v716 (.endAt d326)))))
private def r717 : List F := [f371,f331,f279,f671,f327,f236,f141,f24,f25]
private theorem s49 : Safe r717 r330 r35 3 := checks_sound t49 (by decide +kernel)
private def r718 : List F := [f331,f279,f671,f327,f236,f141,f24,f25]
private theorem s50 : Safe r718 r330 r35 3 := safeCut f332 s48 s49
private def p719 : Plan := ⟨[((0,9),f2),((1,9),f651),((1,8),f592),((2,8),f231),((3,8),f30),((3,7),f231),((3,6),f371),((4,6),f29),((5,6),f29)],6,f372⟩
private def v720 : List Dual := [d7,d10,d61]
private def f721 : F := ⟨6,0,0,-1,0,0⟩
private def f722 : F := ⟨8,2,0,-1,0,0⟩
private def p723 : Plan := ⟨[((0,9),f2),((1,9),f372),((1,8),f629),((2,8),f508),((3,7),f508),((3,6),f145),((4,6),f508),((4,5),f722)],5,f508⟩
private def d724 : Dual := (4,[(3,3),(4,1)])
private def d725 : Dual := (2,[(3,1),(4,1)])
private def v726 : List Dual := [d491,d724,d724,d498,d724,d10,d725,d10,d9]
private def f727 : F := ⟨14,2,0,-2,0,0⟩
private def p728 : Plan := ⟨[((0,9),f2),((1,9),f508),((1,8),f727),((2,8),f508),((2,7),f629),((3,7),f508),((3,6),f145),((4,6),f508)],5,f508⟩
private def v729 : List Dual := [d724,d120,d724,d724,d498,d724,d725]
private def f730 : F := ⟨-6,0,0,1,0,0⟩
private def f731 : F := ⟨-5,0,1,0,0,0⟩
private def p732 : Plan := ⟨[((0,9),f2),((1,9),f372),((1,8),f629),((2,8),f372),((2,7),f730),((3,7),f372),((3,6),f731),((4,6),f372),((4,5),f47)],5,f372⟩
private def v733 : List Dual := [d491,d491,d10,d491,d8,d491,d491]
private def p734 : Plan := ⟨[((0,9),f2),((1,9),f372),((1,8),f47),((2,8),f372),((2,7),f629),((3,7),f372),((3,6),f731),((4,6),f372),((4,5),f730)],5,f372⟩
private def v735 : List Dual := [d491,d491,d491,d8,d491,d10,d491]
private def t51 : Tree := (.step p719 v720 (.cut f721 (.step p723 v726 (.step p728 v729 (.endAt d529))) (.step p732 v733 (.step p734 v735 (.endAt d326)))))
private def r736 : List F := [f394,f279,f671,f327,f236,f141,f24,f25]
private theorem s51 : Safe r736 r330 r35 3 := checks_sound t51 (by decide +kernel)
private def r737 : List F := [f279,f671,f327,f236,f141,f24,f25]
private theorem s52 : Safe r737 r330 r35 3 := safeCut f331 s50 s51
private def r738 : List F := [f671,f327,f236,f141,f24,f25]
private theorem s53 : Safe r738 r330 r35 3 := safeCut f238 s47 s52
private def r739 : List F := [f327,f236,f141,f24,f25]
private theorem s54 : Safe r739 r330 r35 3 := safeCut f303 s46 s53
private def p740 : Plan := ⟨[((0,9),f2),((3,9),f2),((3,8),f29),((3,6),f208),((4,6),f231),((4,5),f54)],5,f651⟩
private def v741 : List Dual := [d8,d10,d39]
private theorem s55 : Safe r739 r31 r35 4 := safeMove p740 v741 (by decide +kernel) s54
private def r742 : List F := [f236,f141,f24,f25]
private theorem s56 : Safe r742 r31 r35 4 := safeCut f207 s23 s55
private def r743 : List F := [f141,f24,f25]
private theorem s57 : Safe r743 r31 r35 4 := safeCut f111 s17 s56
private def r744 : List F := [f24,f25]
theorem closed : Safe r744 r31 r35 4 := safeCut f0 s9 s57
end FiveCert.Chamber.Replay.Gap15Run01Part5

namespace FiveCert.Chamber.Replay.Gap15Run01Part6
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨0,0,0,-1,0,0⟩
private def f1 : F := ⟨1,0,0,0,0,0⟩
private def f2 : F := ⟨1,0,0,1,0,0⟩
private def f3 : F := ⟨1,1,0,0,0,0⟩
private def f4 : F := ⟨2,-1,0,1,0,0⟩
private def p5 : Plan := ⟨[((0,9),f1),((4,9),f2),((5,8),f3)],5,f4⟩
private def d6 : Dual := (1,[(2,1)])
private def d7 : Dual := (1,[(1,1)])
private def d8 : Dual := (1,[(0,1)])
private def v9 : List Dual := [d6,d6,d7,d7,d8]
private def f10 : F := ⟨0,1,0,-1,0,0⟩
private def p11 : Plan := ⟨[((1,9),f1),((2,9),f1),((4,9),f2),((5,6),f2)],6,f10⟩
private def v12 : List Dual := [d8,d6,d6]
private def f13 : F := ⟨1,0,0,-1,0,0⟩
private def f14 : F := ⟨0,0,0,0,0,0⟩
private def p15 : Plan := ⟨[((0,8),f1),((2,8),f2),((2,7),f13),((4,5),f2)],5,f14⟩
private def v16 : List Dual := [d8,d8,d8,d8,d6]
private def p17 : Plan := ⟨[((0,8),f1),((2,8),f1),((3,6),f2),((4,5),f13)],5,f14⟩
private def v18 : List Dual := [d8,d8,d8]
private def d19 : Dual := (1,[(18,1)])
private def t0 : Tree := (.step p5 v9 (.step p11 v12 (.step p15 v16 (.step p17 v18 (.endAt d19)))))
private def f20 : F := ⟨0,0,-1,0,0,0⟩
private def f21 : F := ⟨0,-1,0,0,0,0⟩
private def r22 : List F := [f0,f20,f21]
private def f23 : F := ⟨0,1,0,0,0,0⟩
private def f24 : F := ⟨0,0,1,0,0,0⟩
private def f25 : F := ⟨3,0,0,1,0,0⟩
private def f26 : F := ⟨2,0,0,0,0,0⟩
private def r27 : List F := [f1,f23,f14,f24,f2,f25,f24,f14,f3,f26]
private def f28 : F := ⟨1,0,1,0,0,0⟩
private def f29 : F := ⟨3,1,0,0,0,0⟩
private def f30 : F := ⟨2,0,0,1,0,0⟩
private def r31 : List F := [f14,f14,f2,f28,f29,f3,f24,f30,f14,f14]
private theorem s0 : Safe r22 r27 r31 4 := checks_sound t0 (by decide +kernel)
private def f32 : F := ⟨1,1,0,-1,0,0⟩
private def f33 : F := ⟨0,0,0,1,0,0⟩
private def p34 : Plan := ⟨[((0,9),f1),((4,9),f1),((4,8),f33)],5,f25⟩
private def d35 : Dual := (1,[(3,1)])
private def d36 : Dual := (1,[(1,1),(3,1)])
private def v37 : List Dual := [d7,d35,d6,d6,d8,d36]
private def p38 : Plan := ⟨[((1,9),f1),((3,9),f1),((4,9),f33),((5,9),f2)],9,f13⟩
private def d39 : Dual := (1,[(0,1),(3,1)])
private def v40 : List Dual := [d7,d39]
private def f41 : F := ⟨0,0,0,2,0,0⟩
private def p42 : Plan := ⟨[((2,8),f1),((3,6),f1),((3,5),f1),((4,5),f41)],5,f14⟩
private def v43 : List Dual := [d7,d39,d7]
private def f44 : F := ⟨-1,0,0,2,0,0⟩
private def p45 : Plan := ⟨[((0,8),f1),((1,8),f44),((2,7),f1),((3,6),f1),((4,6),f1)],6,f14⟩
private def d46 : Dual := (1,[(1,2)])
private def v47 : List Dual := [d46]
private def t1 : Tree := (.step p34 v37 (.step p38 v40 (.step p42 v43 (.step p45 v47 (.endAt d6)))))
private def f48 : F := ⟨-1,0,0,1,0,0⟩
private def r49 : List F := [f32,f48,f20,f21]
private theorem s1 : Safe r49 r27 r31 4 := checks_sound t1 (by decide +kernel)
private def f50 : F := ⟨5,2,0,-1,0,0⟩
private def f51 : F := ⟨4,2,0,-1,0,0⟩
private def f52 : F := ⟨3,1,0,-1,0,0⟩
private def f53 : F := ⟨2,1,0,-1,0,0⟩
private def f54 : F := ⟨-1,-1,0,1,0,0⟩
private def f55 : F := ⟨2,1,0,0,0,0⟩
private def p56 : Plan := ⟨[((0,9),f1),((1,9),f54),((4,9),f55),((5,9),f52),((5,8),f48)],8,f21⟩
private def d57 : Dual := (1,[(4,1)])
private def d58 : Dual := (1,[(7,1)])
private def v59 : List Dual := [d57,d8,d57,d58]
private def f60 : F := ⟨1,-1,0,0,0,0⟩
private def p61 : Plan := ⟨[((1,9),f60),((1,8),f48),((2,6),f1),((4,5),f50)],5,f14⟩
private def d62 : Dual := (1,[(0,1),(7,1)])
private def v63 : List Dual := [d58,d57,d6,d57,d62,d57,d62,d58]
private def f64 : F := ⟨4,1,0,-1,0,0⟩
private def p65 : Plan := ⟨[((0,8),f1),((1,8),f64),((2,8),f1),((2,7),f48),((4,5),f1)],5,f14⟩
private def v66 : List Dual := [d7,d57]
private def f67 : F := ⟨-3,-2,0,1,0,0⟩
private def p68 : Plan := ⟨[((0,9),f1),((1,9),f54),((4,9),f55),((5,8),f55)],8,f67⟩
private def v69 : List Dual := [d57,d62,d7,d8]
private def f70 : F := ⟨-2,-2,0,1,0,0⟩
private def p71 : Plan := ⟨[((1,9),f70),((1,8),f55),((2,6),f1),((3,6),f3),((4,5),f55)],5,f14⟩
private def v72 : List Dual := [d62,d62,d7]
private def f73 : F := ⟨-2,-1,0,1,0,0⟩
private def p74 : Plan := ⟨[((0,8),f1),((1,8),f73),((2,8),f1),((2,7),f55),((3,6),f3),((4,5),f1)],5,f14⟩
private def v75 : List Dual := [d8]
private def d76 : Dual := (1,[(8,1)])
private def f77 : F := ⟨-3,-1,0,1,0,0⟩
private def p78 : Plan := ⟨[((0,9),f1),((1,9),f54),((4,9),f50),((4,8),f77),((5,8),f55)],8,f21⟩
private def d79 : Dual := (1,[(6,1)])
private def v80 : List Dual := [d35,d7,d8,d79]
private def p81 : Plan := ⟨[((1,9),f60),((1,8),f48),((2,6),f1),((3,6),f3),((4,5),f55)],5,f14⟩
private def v82 : List Dual := [d79,d35,d79]
private def p83 : Plan := ⟨[((0,8),f1),((1,8),f1),((2,8),f1),((2,7),f48),((3,6),f3),((4,5),f1)],5,f14⟩
private def v84 : List Dual := [d35]
private def t2 : Tree := (.cut f52 (.cut f53 (.step p56 v59 (.step p61 v63 (.step p65 v66 (.endAt d19)))) (.step p68 v69 (.step p71 v72 (.step p74 v75 (.endAt d76))))) (.step p78 v80 (.step p81 v82 (.step p83 v84 (.endAt d19)))))
private def r85 : List F := [f51,f50,f73,f48,f20,f21]
private def f86 : F := ⟨5,1,0,0,0,0⟩
private def r87 : List F := [f1,f54,f14,f14,f55,f55,f14,f14,f54,f86]
private theorem s2 : Safe r85 r87 r31 3 := checks_sound t2 (by decide +kernel)
private def f88 : F := ⟨-5,-3,0,1,0,0⟩
private def p89 : Plan := ⟨[((0,9),f1),((1,9),f54),((4,8),f55),((5,8),f55)],8,f88⟩
private def d90 : Dual := (1,[(0,1),(5,1)])
private def v91 : List Dual := [d6,d90,d7,d8]
private def f92 : F := ⟨-4,-3,0,1,0,0⟩
private def f93 : F := ⟨4,2,0,0,0,0⟩
private def p94 : Plan := ⟨[((1,9),f92),((1,8),f93),((2,6),f1),((3,6),f3),((4,5),f55)],5,f14⟩
private def v95 : List Dual := [d90,d90,d7]
private def f96 : F := ⟨-4,-2,0,1,0,0⟩
private def p97 : Plan := ⟨[((0,8),f1),((1,8),f96),((2,8),f1),((2,7),f93),((3,6),f3),((4,5),f1)],5,f14⟩
private def t3 : Tree := (.step p89 v91 (.step p94 v95 (.step p97 v75 (.endAt d19))))
private def f98 : F := ⟨-5,-2,0,1,0,0⟩
private def r99 : List F := [f98,f50,f73,f48,f20,f21]
private theorem s3 : Safe r99 r87 r31 3 := checks_sound t3 (by decide +kernel)
private def r100 : List F := [f50,f73,f48,f20,f21]
private theorem s4 : Safe r100 r87 r31 3 := safeCut f51 s2 s3
private def f101 : F := ⟨4,1,0,0,0,0⟩
private def p102 : Plan := ⟨[((0,9),f1),((1,9),f101),((1,8),f98),((4,8),f55),((5,8),f55)],8,f21⟩
private def v103 : List Dual := [d8,d57]
private def p104 : Plan := ⟨[((1,9),f60),((1,8),f93),((2,7),f98),((2,6),f1),((3,6),f3),((4,5),f55)],5,f14⟩
private def v105 : List Dual := [d57,d8,d57]
private def p106 : Plan := ⟨[((0,8),f1),((1,8),f1),((2,8),f1),((2,7),f93),((3,6),f3),((4,5),f96)],5,f14⟩
private def d107 : Dual := (4,[(0,3),(1,1),(4,1)])
private def v108 : List Dual := [d107]
private def t5 : Tree := (.step p102 v103 (.step p104 v105 (.step p106 v108 (.endAt d19))))
private def f109 : F := ⟨-6,-2,0,1,0,0⟩
private def r110 : List F := [f109,f73,f48,f20,f21]
private theorem s5 : Safe r110 r87 r31 3 := checks_sound t5 (by decide +kernel)
private def r111 : List F := [f73,f48,f20,f21]
private theorem s6 : Safe r111 r87 r31 3 := safeCut f50 s4 s5
private def p112 : Plan := ⟨[((0,9),f1),((4,9),f1),((4,8),f3),((4,5),f54)],5,f101⟩
private def v113 : List Dual := [d8,d35,d6,d6]
private theorem s7 : Safe r111 r27 r31 4 := safeMove p112 v113 (by decide +kernel) s6
private def r114 : List F := [f48,f20,f21]
private theorem s8 : Safe r114 r27 r31 4 := safeCut f32 s1 s7
private def r115 : List F := [f20,f21]
theorem closed : Safe r115 r27 r31 4 := safeCut f0 s0 s8
end FiveCert.Chamber.Replay.Gap15Run01Part6

namespace FiveCert.Chamber.Replay.Gap15Run01
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,1,0,0,0,0⟩
private def f1 : F := ⟨1,-1,0,0,0,0⟩
private def f2 : F := ⟨-1,0,1,0,0,0⟩
private def f3 : F := ⟨2,0,-1,0,0,0⟩
private def f4 : F := ⟨1,0,0,-1,0,0⟩
private def f5 : F := ⟨-3,0,1,0,0,0⟩
private def f6 : F := ⟨-2,1,0,0,0,0⟩
private def r7 : List F := [f5,f2,f6,f0]
private def f8 : F := ⟨1,0,0,0,0,0⟩
private def f9 : F := ⟨0,1,0,0,0,0⟩
private def f10 : F := ⟨0,0,0,0,0,0⟩
private def f11 : F := ⟨0,0,1,0,0,0⟩
private def f12 : F := ⟨1,0,0,1,0,0⟩
private def f13 : F := ⟨3,0,0,1,0,0⟩
private def f14 : F := ⟨1,1,0,0,0,0⟩
private def f15 : F := ⟨2,0,0,0,0,0⟩
private def r16 : List F := [f8,f9,f10,f11,f12,f13,f11,f10,f14,f15]
private def f17 : F := ⟨1,0,1,0,0,0⟩
private def f18 : F := ⟨3,1,0,0,0,0⟩
private def f19 : F := ⟨2,0,0,1,0,0⟩
private def r20 : List F := [f10,f10,f12,f17,f18,f14,f11,f19,f10,f10]
private theorem s0 : Safe r7 r16 r20 4 := safeCut f4 FiveCert.Chamber.Replay.Gap15Run01Part2.closed FiveCert.Chamber.Replay.Gap15Run01Part3.closed
private def r21 : List F := [f2,f6,f0]
private theorem s1 : Safe r21 r16 r20 4 := safeCut f3 FiveCert.Chamber.Replay.Gap15Run01Part1.closed s0
private def r22 : List F := [f6,f0]
private theorem s2 : Safe r22 r16 r20 4 := safeCut f2 s1 FiveCert.Chamber.Replay.Gap15Run01Part4.closed
private def r23 : List F := [f0]
private theorem s3 : Safe r23 r16 r20 4 := safeCut f1 FiveCert.Chamber.Replay.Gap15Run01Part0.closed s2
private def f24 : F := ⟨0,-1,0,0,0,0⟩
private def r25 : List F := [f24]
private theorem s4 : Safe r25 r16 r20 4 := safeCut f2 FiveCert.Chamber.Replay.Gap15Run01Part5.closed FiveCert.Chamber.Replay.Gap15Run01Part6.closed
private def r26 : List F := []
theorem closed : Safe r26 r16 r20 4 := safeCut f0 s3 s4
end FiveCert.Chamber.Replay.Gap15Run01

namespace FiveCert.Chamber.Replay.Gap15Run02Part0
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨2,0,0,-1,0,0⟩
private def f1 : F := ⟨0,-1,0,1,0,0⟩
private def f2 : F := ⟨-1,-1,0,1,0,0⟩
private def f3 : F := ⟨0,-1,-1,1,0,0⟩
private def f4 : F := ⟨1,0,0,0,0,0⟩
private def f5 : F := ⟨-1,0,0,1,0,0⟩
private def f6 : F := ⟨1,1,0,0,0,0⟩
private def f7 : F := ⟨0,0,1,0,0,0⟩
private def f8 : F := ⟨0,1,-1,0,0,0⟩
private def p9 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((3,8),f7),((6,7),f7)],7,f8⟩
private def d10 : Dual := (1,[(4,1)])
private def d11 : Dual := (1,[(7,1)])
private def d12 : Dual := (1,[(0,1),(3,1),(6,2)])
private def d13 : Dual := (1,[(0,1)])
private def d14 : Dual := (1,[(3,1),(6,1),(7,1)])
private def d15 : Dual := (1,[(3,1)])
private def v16 : List Dual := [d10,d11,d11,d12,d13,d14,d15,d10]
private def f17 : F := ⟨-1,0,1,1,0,0⟩
private def f18 : F := ⟨0,0,0,0,0,0⟩
private def p19 : Plan := ⟨[((0,9),f4),((1,8),f17),((3,6),f6),((4,5),f7)],5,f18⟩
private def d20 : Dual := (1,[(5,1),(7,1)])
private def d21 : Dual := (1,[(1,1),(3,1),(7,1)])
private def v22 : List Dual := [d20,d11,d12,d21]
private def p23 : Plan := ⟨[((0,9),f4),((1,8),f7),((2,7),f17),((3,6),f6)],6,f18⟩
private def v24 : List Dual := [d11,d20]
private def t0 : Tree := (.step p9 v16 (.step p19 v22 (.step p23 v24 (.endAt d13))))
private def f25 : F := ⟨-2,0,0,1,0,0⟩
private def f26 : F := ⟨-1,1,0,0,0,0⟩
private def f27 : F := ⟨-1,0,1,0,0,0⟩
private def r28 : List F := [f3,f2,f1,f0,f25,f5,f26,f27]
private def f29 : F := ⟨0,1,0,0,0,0⟩
private def f30 : F := ⟨1,0,0,1,0,0⟩
private def f31 : F := ⟨2,0,0,0,0,0⟩
private def r32 : List F := [f4,f5,f6,f7,f18,f18,f7,f29,f30,f31]
private def r33 : List F := [f18,f18,f30,f7,f6,f6,f7,f30,f18,f18]
private theorem s0 : Safe r28 r32 r33 3 := checks_sound t0 (by decide +kernel)
private def f34 : F := ⟨0,0,-1,1,0,0⟩
private def f35 : F := ⟨0,1,1,-1,0,0⟩
private def p36 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((3,8),f1),((3,7),f35)],6,f7⟩
private def d37 : Dual := (1,[(5,1)])
private def d38 : Dual := (1,[(2,1)])
private def d39 : Dual := (1,[(1,1)])
private def d40 : Dual := (1,[(1,1),(2,1),(4,1)])
private def v41 : List Dual := [d37,d38,d39,d13,d40,d10,d37]
private def f42 : F := ⟨0,0,0,1,0,0⟩
private def f43 : F := ⟨1,0,1,-1,0,0⟩
private def f44 : F := ⟨2,1,-1,0,0,0⟩
private def p45 : Plan := ⟨[((1,9),f42),((3,9),f43),((3,8),f5),((3,6),f44),((4,6),f27)],5,f7⟩
private def d46 : Dual := (1,[(6,1)])
private def d47 : Dual := (1,[(0,1),(4,1),(7,1)])
private def d48 : Dual := (1,[(1,1),(2,1)])
private def v49 : List Dual := [d46,d40,d37,d47,d48]
private def f50 : F := ⟨1,0,-1,1,0,0⟩
private def f51 : F := ⟨2,1,1,-2,0,0⟩
private def f52 : F := ⟨5,1,0,-3,0,0⟩
private def p53 : Plan := ⟨[((1,9),f42),((2,8),f27),((3,8),f50),((3,7),f51),((4,6),f5),((5,6),f5)],6,f52⟩
private def d54 : Dual := (1,[(1,1),(4,1)])
private def d55 : Dual := (1,[(4,3),(7,1)])
private def d56 : Dual := (1,[(2,1),(5,1)])
private def d57 : Dual := (1,[(4,2),(7,1)])
private def v58 : List Dual := [d46,d48,d13,d54,d37,d37,d55,d56,d57,d40,d13]
private def f59 : F := ⟨0,0,1,-1,0,0⟩
private def p60 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((3,8),f1),((3,7),f29),((3,6),f59)],6,f42⟩
private def v61 : List Dual := [d37,d38,d11,d13,d10,d37]
private def f62 : F := ⟨1,1,1,-2,0,0⟩
private def p63 : Plan := ⟨[((1,9),f42),((2,9),f4),((3,8),f5),((3,6),f62),((4,6),f42)],5,f42⟩
private def v64 : List Dual := [d46,d37,d47,d46]
private def f65 : F := ⟨-1,-1,-1,3,0,0⟩
private def f66 : F := ⟨-2,-1,-1,3,0,0⟩
private def f67 : F := ⟨2,1,1,-3,0,0⟩
private def p68 : Plan := ⟨[((1,9),f42),((2,8),f42),((2,7),f4),((3,7),f62),((4,7),f5),((5,6),f5)],6,f67⟩
private def d69 : Dual := (1,[(8,1)])
private def d70 : Dual := (1,[(2,1),(6,1),(9,1)])
private def d71 : Dual := (1,[(2,1),(6,2),(9,1)])
private def d72 : Dual := (1,[(0,1),(6,1)])
private def v73 : List Dual := [d69,d69,d70,d11,d11,d71,d72,d70]
private def d74 : Dual := (1,[(18,1)])
private def f75 : F := ⟨3,1,1,-4,0,0⟩
private def p76 : Plan := ⟨[((1,9),f42),((2,8),f42),((2,7),f4),((3,7),f62),((4,6),f5),((5,6),f5)],6,f75⟩
private def v77 : List Dual := [d69,d69,d70,d11,d11,d72,d39,d13]
private def d78 : Dual := (1,[(15,1)])
private def f79 : F := ⟨1,1,1,-3,0,0⟩
private def p80 : Plan := ⟨[((1,9),f42),((2,8),f42),((2,7),f4),((3,7),f42),((3,6),f79),((4,6),f5),((5,6),f5)],6,f0⟩
private def v81 : List Dual := [d11,d11,d11,d13,d46,d46,d37]
private def t1 : Tree := (.cut f34 (.step p36 v41 (.step p45 v49 (.step p53 v58 (.endAt d11)))) (.step p60 v61 (.step p63 v64 (.cut f65 (.cut f66 (.step p68 v73 (.endAt d74)) (.step p76 v77 (.endAt d78))) (.step p80 v81 (.endAt d78))))))
private def f82 : F := ⟨-1,1,1,-1,0,0⟩
private def r83 : List F := [f82,f2,f1,f0,f25,f5,f26,f27]
private theorem s1 : Safe r83 r32 r33 3 := checks_sound t1 (by decide +kernel)
private def r84 : List F := [f2,f1,f0,f25,f5,f26,f27]
private theorem s2 : Safe r84 r32 r33 3 := safeCut f3 s0 s1
private def f85 : F := ⟨-1,1,-1,0,0,0⟩
private def f86 : F := ⟨0,1,-2,0,0,0⟩
private def p87 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((3,7),f7),((6,7),f7)],7,f86⟩
private def d88 : Dual := (1,[(0,2),(3,1),(4,1)])
private def v89 : List Dual := [d37,d69,d69,d88,d15,d38,d10,d37]
private def d90 : Dual := (1,[(6,1),(8,1)])
private def d91 : Dual := (1,[(3,1),(4,1),(8,2)])
private def v92 : List Dual := [d90,d69,d88,d91]
private def v93 : List Dual := [d69,d90]
private def p94 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((3,7),f7)],6,f7⟩
private def v95 : List Dual := [d37,d69,d39,d13,d15,d38,d10,d37]
private def d96 : Dual := (1,[(0,1),(2,1)])
private def d97 : Dual := (1,[(0,1),(2,1),(5,1)])
private def v98 : List Dual := [d46,d96,d37,d39,d97]
private def f99 : F := ⟨3,1,0,-2,0,0⟩
private def p100 : Plan := ⟨[((1,9),f42),((2,8),f27),((3,8),f50),((3,7),f27),((3,6),f99),((4,6),f5),((5,6),f5)],6,f0⟩
private def d101 : Dual := (1,[(1,1),(3,1)])
private def d102 : Dual := (1,[(2,1),(4,1)])
private def v103 : List Dual := [d46,d97,d101,d97,d102,d37,d37,d10,d96,d101]
private def t3 : Tree := (.cut f85 (.step p87 v89 (.step p19 v92 (.step p23 v93 (.endAt d13)))) (.step p94 v95 (.step p45 v98 (.step p100 v103 (.endAt d78)))))
private def f104 : F := ⟨0,1,0,-1,0,0⟩
private def r105 : List F := [f8,f104,f1,f0,f25,f5,f26,f27]
private theorem s3 : Safe r105 r32 r33 3 := checks_sound t3 (by decide +kernel)
private def f106 : F := ⟨0,-1,1,0,0,0⟩
private def p107 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f6),((3,7),f29),((3,6),f106)],6,f29⟩
private def v108 : List Dual := [d10,d46,d13,d38,d39,d15,d10]
private def p109 : Plan := ⟨[((1,9),f42),((2,9),f4),((3,8),f5),((3,6),f43),((4,6),f29)],5,f29⟩
private def d110 : Dual := (2,[(0,1),(1,1),(3,1),(7,1)])
private def v111 : List Dual := [d37,d10,d110,d46,d38,d39,d39,d38]
private def f112 : F := ⟨-1,0,-1,2,0,0⟩
private def f113 : F := ⟨1,1,0,-1,0,0⟩
private def f114 : F := ⟨3,0,1,-3,0,0⟩
private def p115 : Plan := ⟨[((1,9),f42),((2,8),f42),((2,7),f113),((3,7),f43),((4,6),f5),((5,6),f5)],6,f114⟩
private def d116 : Dual := (2,[(1,1),(2,1),(4,1),(8,1)])
private def d117 : Dual := (1,[(1,1),(2,1),(4,2)])
private def v118 : List Dual := [d46,d46,d38,d116,d37,d37,d117,d13,d40,d38,d15]
private def f119 : F := ⟨1,0,1,-2,0,0⟩
private def p120 : Plan := ⟨[((1,9),f42),((2,8),f42),((2,7),f113),((3,7),f42),((3,6),f119),((4,6),f5),((5,6),f5)],6,f0⟩
private def v121 : List Dual := [d46,d46,d38,d46,d13,d37,d37,d10,d38,d15]
private def t4 : Tree := (.step p107 v108 (.step p109 v111 (.cut f112 (.step p115 v118 (.endAt d78)) (.step p120 v121 (.endAt d78)))))
private def f122 : F := ⟨-1,-1,1,0,0,0⟩
private def r123 : List F := [f122,f104,f1,f0,f25,f5,f26,f27]
private theorem s4 : Safe r123 r32 r33 3 := checks_sound t4 (by decide +kernel)
private def r124 : List F := [f104,f1,f0,f25,f5,f26,f27]
private theorem s5 : Safe r124 r32 r33 3 := safeCut f8 s3 s4
private def r125 : List F := [f1,f0,f25,f5,f26,f27]
private theorem s6 : Safe r125 r32 r33 3 := safeCut f2 s2 s5
private def f126 : F := ⟨-1,0,-1,1,0,0⟩
private def f127 : F := ⟨0,0,-2,1,0,0⟩
private def p128 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f30),((2,7),f104),((3,7),f7),((6,7),f7)],7,f127⟩
private def d129 : Dual := (1,[(0,2),(3,1)])
private def v130 : List Dual := [d10,d38,d11,d11,d129,d15,d10]
private def p131 : Plan := ⟨[((0,9),f4),((1,8),f17),((3,6),f30),((4,5),f35)],5,f18⟩
private def d132 : Dual := (2,[(2,1),(3,1),(6,1),(7,2)])
private def d133 : Dual := (1,[(3,1),(7,2)])
private def v134 : List Dual := [d20,d132,d129,d133]
private def p135 : Plan := ⟨[((0,9),f4),((1,8),f35),((2,7),f17),((3,6),f30)],6,f18⟩
private def v136 : List Dual := [d132,d20]
private def p137 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f30),((2,7),f104),((3,7),f7)],6,f7⟩
private def v138 : List Dual := [d10,d38,d11,d39,d13,d15,d10]
private def f139 : F := ⟨2,0,-1,1,0,0⟩
private def p140 : Plan := ⟨[((1,9),f42),((3,9),f43),((3,8),f5),((3,6),f139),((4,6),f27),((4,5),f104)],5,f7⟩
private def d141 : Dual := (1,[(0,1),(4,1)])
private def v142 : List Dual := [d37,d13,d10,d39,d141,d38]
private def f143 : F := ⟨1,-1,1,0,0,0⟩
private def f144 : F := ⟨-2,1,0,0,0,0⟩
private def f145 : F := ⟨4,-1,0,0,0,0⟩
private def f146 : F := ⟨1,1,0,-2,0,0⟩
private def p147 : Plan := ⟨[((0,9),f4),((1,9),f144),((2,8),f7),((3,8),f8),((3,7),f27),((3,6),f145),((4,6),f5),((5,6),f5)],6,f146⟩
private def d148 : Dual := (1,[(3,1),(5,1)])
private def d149 : Dual := (1,[(2,1),(3,1)])
private def d150 : Dual := (1,[(1,1),(5,1)])
private def d151 : Dual := (1,[(0,1),(2,1),(4,1)])
private def d152 : Dual := (1,[(3,1),(4,1)])
private def v153 : List Dual := [d148,d69,d149,d150,d151,d37,d37,d152,d13,d149]
private def f154 : F := ⟨3,0,-1,0,0,0⟩
private def f155 : F := ⟨2,0,1,-2,0,0⟩
private def p156 : Plan := ⟨[((0,9),f4),((1,9),f27),((1,8),f85),((2,8),f7),((3,8),f4),((3,7),f27),((3,6),f154),((4,6),f5),((5,6),f5)],6,f155⟩
private def v157 : List Dual := [d150,d13,d69,d150,d102,d37,d37,d54]
private def t7 : Tree := (.cut f126 (.step p128 v130 (.step p131 v134 (.step p135 v136 (.endAt d13)))) (.step p137 v138 (.step p140 v142 (.cut f143 (.step p147 v153 (.endAt d74)) (.step p156 v157 (.endAt d74))))))
private def f158 : F := ⟨-1,1,0,-1,0,0⟩
private def r159 : List F := [f34,f158,f0,f25,f5,f26,f27]
private theorem s7 : Safe r159 r32 r33 3 := checks_sound t7 (by decide +kernel)
private def p160 : Plan := ⟨[((0,9),f4),((1,9),f5),((2,8),f30),((2,7),f104),((3,7),f42),((3,6),f59)],6,f42⟩
private def v161 : List Dual := [d15,d39,d10,d13,d38,d15]
private def p162 : Plan := ⟨[((1,9),f42),((2,9),f4),((3,8),f5),((3,6),f43),((4,6),f42),((4,5),f104)],5,f42⟩
private def d163 : Dual := (2,[(0,1),(2,1),(6,1)])
private def v164 : List Dual := [d10,d15,d163,d10,d39]
private def f165 : F := ⟨1,-1,0,1,0,0⟩
private def f166 : F := ⟨-2,1,-1,1,0,0⟩
private def f167 : F := ⟨2,-1,0,1,0,0⟩
private def p168 : Plan := ⟨[((0,9),f4),((1,9),f144),((2,8),f29),((2,7),f167),((3,7),f43),((4,6),f5),((5,6),f5)],6,f114⟩
private def d169 : Dual := (2,[(2,1),(4,1),(8,1)])
private def d170 : Dual := (1,[(2,1),(4,2)])
private def v171 : List Dual := [d148,d11,d39,d169,d37,d37,d170,d13,d40,d39,d15]
private def f172 : F := ⟨2,-1,1,-1,0,0⟩
private def p173 : Plan := ⟨[((0,9),f4),((1,9),f144),((2,8),f29),((2,7),f167),((3,7),f26),((3,6),f172),((4,6),f5),((5,6),f5)],6,f146⟩
private def d174 : Dual := (2,[(3,1),(5,1),(7,1)])
private def v175 : List Dual := [d148,d11,d39,d174,d13,d37,d37,d152,d39,d15]
private def p176 : Plan := ⟨[((0,9),f4),((1,9),f5),((1,8),f158),((2,8),f30),((2,7),f4),((3,7),f43),((4,6),f5),((5,6),f5)],6,f114⟩
private def v177 : List Dual := [d37,d39,d169,d37,d37,d170,d13,d102]
private def p178 : Plan := ⟨[((0,9),f4),((1,9),f5),((1,8),f158),((2,8),f30),((2,7),f4),((3,7),f42),((3,6),f119),((4,6),f5),((5,6),f5)],6,f0⟩
private def v179 : List Dual := [d37,d39,d46,d13,d37,d37,d10]
private def t8 : Tree := (.step p160 v161 (.step p162 v164 (.cut f165 (.cut f166 (.step p168 v171 (.endAt d74)) (.step p173 v175 (.endAt d74))) (.cut f112 (.step p176 v177 (.endAt d74)) (.step p178 v179 (.endAt d74))))))
private def f180 : F := ⟨-1,0,1,-1,0,0⟩
private def r181 : List F := [f180,f158,f0,f25,f5,f26,f27]
private theorem s8 : Safe r181 r32 r33 3 := checks_sound t8 (by decide +kernel)
private def r182 : List F := [f158,f0,f25,f5,f26,f27]
private theorem s9 : Safe r182 r32 r33 3 := safeCut f34 s7 s8
private def r183 : List F := [f0,f25,f5,f26,f27]
private theorem s10 : Safe r183 r32 r33 3 := safeCut f1 s6 s9
private def f184 : F := ⟨2,-1,0,0,0,0⟩
private def f185 : F := ⟨1,-1,0,0,0,0⟩
private def f186 : F := ⟨2,-1,-1,0,0,0⟩
private def p187 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f25),((2,8),f6),((3,8),f7),((6,7),f7)],7,f8⟩
private def d188 : Dual := (1,[(0,1),(6,2)])
private def d189 : Dual := (1,[(6,1),(7,1)])
private def v190 : List Dual := [d15,d11,d11,d188,d13,d189]
private def f191 : F := ⟨1,0,1,0,0,0⟩
private def p192 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f25),((3,6),f6),((4,5),f7)],5,f18⟩
private def d193 : Dual := (1,[(1,1),(7,1)])
private def v194 : List Dual := [d15,d11,d188,d193]
private def p195 : Plan := ⟨[((0,9),f4),((1,8),f7),((2,7),f191),((3,6),f6),((4,5),f25)],5,f18⟩
private def v196 : List Dual := [d11,d15]
private def t11 : Tree := (.step p187 v190 (.step p192 v194 (.step p195 v196 (.endAt d13))))
private def f197 : F := ⟨-3,0,0,1,0,0⟩
private def r198 : List F := [f186,f185,f184,f197,f25,f5,f26,f27]
private theorem s11 : Safe r198 r32 r33 3 := checks_sound t11 (by decide +kernel)
private def f199 : F := ⟨2,0,-1,0,0,0⟩
private def f200 : F := ⟨-2,1,1,0,0,0⟩
private def p201 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f25),((2,8),f6),((3,8),f184),((3,7),f200)],6,f7⟩
private def v202 : List Dual := [d10,d38,d39,d13,d48]
private def f203 : F := ⟨3,1,0,-1,0,0⟩
private def p204 : Plan := ⟨[((1,9),f31),((2,9),f25),((3,8),f4),((3,7),f25),((3,6),f203),((4,6),f27)],5,f7⟩
private def d205 : Dual := (1,[(0,1),(1,1),(8,1)])
private def v206 : List Dual := [d37,d37,d205,d149,d150,d13,d13,d150]
private def f207 : F := ⟨-3,0,1,1,0,0⟩
private def f208 : F := ⟨-6,-1,1,2,0,0⟩
private def f209 : F := ⟨5,1,-1,-1,0,0⟩
private def p210 : Plan := ⟨[((1,9),f31),((2,8),f207),((3,7),f203),((4,7),f208),((4,6),f209)],5,f5⟩
private def d211 : Dual := (1,[(5,1),(9,1)])
private def d212 : Dual := (1,[(2,1),(3,2),(5,2)])
private def d213 : Dual := (1,[(0,1),(1,2),(8,1)])
private def d214 : Dual := (1,[(0,1),(1,2)])
private def d215 : Dual := (1,[(2,1),(3,1),(5,1)])
private def v216 : List Dual := [d211,d205,d212,d213,d11,d149,d39,d214,d215,d149,d39]
private def d217 : Dual := (2,[(2,1)])
private def f218 : F := ⟨2,0,1,-1,0,0⟩
private def f219 : F := ⟨4,1,0,-1,0,0⟩
private def p220 : Plan := ⟨[((1,9),f31),((2,9),f27),((2,8),f126),((3,7),f25),((3,6),f219),((4,6),f27)],5,f7⟩
private def d221 : Dual := (1,[(0,1),(2,1),(9,1)])
private def v222 : List Dual := [d152,d39,d46,d221,d152,d39,d13,d13,d39]
private def f223 : F := ⟨-2,0,2,0,0,0⟩
private def f224 : F := ⟨3,1,-1,0,0,0⟩
private def p225 : Plan := ⟨[((1,9),f31),((2,8),f223),((3,7),f224),((4,6),f25)],5,f25⟩
private def d226 : Dual := (1,[(3,1),(4,1),(10,1)])
private def d227 : Dual := (1,[(0,1),(2,2),(9,1)])
private def d228 : Dual := (1,[(1,1),(3,2),(4,3)])
private def d229 : Dual := (1,[(3,3),(4,4)])
private def d230 : Dual := (1,[(2,3),(9,1)])
private def d231 : Dual := (1,[(2,2)])
private def d232 : Dual := (1,[(3,2),(4,2)])
private def v233 : List Dual := [d226,d38,d46,d11,d227,d228,d229,d230,d231,d232,d152,d38]
private def f234 : F := ⟨-2,0,-1,1,0,0⟩
private def p235 : Plan := ⟨[((1,9),f31),((2,9),f27),((2,8),f4),((2,7),f234),((3,7),f7),((3,6),f44),((4,6),f27)],5,f7⟩
private def d236 : Dual := (1,[(10,1)])
private def d237 : Dual := (1,[(2,1),(9,1)])
private def v238 : List Dual := [d152,d13,d236,d237,d152]
private def f239 : F := ⟨-5,-1,1,1,0,0⟩
private def p240 : Plan := ⟨[((1,9),f31),((2,8),f223),((3,7),f224),((4,6),f224),((4,5),f239)],5,f224⟩
private def d241 : Dual := (1,[(0,1),(3,2),(4,3)])
private def v242 : List Dual := [d226,d38,d38,d241,d38,d229,d230,d231,d232,d152,d38]
private def t12 : Tree := (.step p201 v202 (.cut f43 (.step p204 v206 (.step p210 v216 (.endAt d217))) (.cut f218 (.step p220 v222 (.step p225 v233 (.endAt d217))) (.step p235 v238 (.step p240 v242 (.endAt d74))))))
private def f243 : F := ⟨-3,1,1,0,0,0⟩
private def r244 : List F := [f199,f243,f185,f184,f197,f25,f5,f26,f27]
private theorem s12 : Safe r244 r32 r33 3 := checks_sound t12 (by decide +kernel)
private def f245 : F := ⟨3,0,0,-1,0,0⟩
private def p246 : Plan := ⟨[((1,9),f31),((2,9),f4),((2,8),f25),((3,7),f25),((3,6),f35),((4,6),f31)],5,f31⟩
private def v247 : List Dual := [d37,d37,d205,d37,d13,d13,d37]
private def f248 : F := ⟨4,-1,-1,0,0,0⟩
private def p249 : Plan := ⟨[((1,9),f31),((2,8),f31),((2,7),f4),((3,7),f200),((4,6),f25),((5,6),f25)],6,f51⟩
private def d250 : Dual := (1,[(1,2),(2,1),(9,1)])
private def v251 : List Dual := [d15,d46,d46,d250,d13,d237]
private def f252 : F := ⟨-4,1,1,0,0,0⟩
private def f253 : F := ⟨6,0,0,-2,0,0⟩
private def p254 : Plan := ⟨[((1,9),f31),((2,8),f31),((2,7),f4),((3,7),f31),((3,6),f252),((4,6),f25),((5,6),f25)],6,f253⟩
private def d255 : Dual := (1,[(1,2)])
private def v256 : List Dual := [d13,d46,d46,d255]
private def t13 : Tree := (.step p246 v247 (.cut f248 (.step p249 v251 (.endAt d74)) (.step p254 v256 (.endAt d74))))
private def f257 : F := ⟨-3,0,1,0,0,0⟩
private def r258 : List F := [f245,f257,f243,f185,f184,f197,f25,f5,f26,f27]
private def f259 : F := ⟨-1,1,1,0,0,0⟩
private def f260 : F := ⟨3,0,0,0,0,0⟩
private def r261 : List F := [f18,f31,f5,f200,f31,f31,f259,f25,f4,f260]
private theorem s13 : Safe r258 r261 r33 2 := checks_sound t13 (by decide +kernel)
private def p262 : Plan := ⟨[((1,9),f31),((2,9),f4),((2,8),f4),((2,7),f197),((3,7),f4),((3,6),f243),((4,6),f31)],5,f31⟩
private def d263 : Dual := (1,[(1,1),(8,1)])
private def v264 : List Dual := [d13,d263]
private def p265 : Plan := ⟨[((1,9),f31),((2,8),f31),((2,7),f4),((3,7),f200),((4,6),f25)],5,f25⟩
private def d266 : Dual := (1,[(3,1),(10,1)])
private def v267 : List Dual := [d10,d11,d69,d13,d48,d39,d266]
private def p268 : Plan := ⟨[((1,9),f31),((2,8),f31),((2,7),f4),((3,7),f200),((4,6),f200),((4,5),f3)],5,f200⟩
private def d269 : Dual := (1,[(10,1),(11,1)])
private def v270 : List Dual := [d10,d10,d13,d269,d39,d266]
private def f271 : F := ⟨4,0,0,-1,0,0⟩
private def p272 : Plan := ⟨[((1,9),f31),((2,8),f31),((2,7),f4),((3,7),f31),((3,6),f252),((4,6),f25)],5,f25⟩
private def v273 : List Dual := [d39,d11,d69,d13,d38]
private def f274 : F := ⟨-4,0,0,1,0,0⟩
private def p275 : Plan := ⟨[((1,9),f31),((2,8),f31),((2,7),f4),((3,7),f31),((3,6),f252),((4,6),f31),((4,5),f274)],5,f31⟩
private def v276 : List Dual := [d39,d13]
private def t14 : Tree := (.step p262 v264 (.cut f248 (.cut f35 (.step p265 v267 (.endAt d217)) (.step p268 v270 (.endAt d74))) (.cut f271 (.step p272 v273 (.endAt d217)) (.step p275 v276 (.endAt d74)))))
private def r277 : List F := [f274,f257,f243,f185,f184,f197,f25,f5,f26,f27]
private theorem s14 : Safe r277 r261 r33 2 := checks_sound t14 (by decide +kernel)
private def r278 : List F := [f257,f243,f185,f184,f197,f25,f5,f26,f27]
private theorem s15 : Safe r278 r261 r33 2 := safeCut f245 s13 s14
private def f279 : F := ⟨-2,0,1,0,0,0⟩
private def p280 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f25),((2,8),f6),((3,8),f184),((3,7),f29),((3,6),f279)],6,f31⟩
private def v281 : List Dual := [d10,d38,d11,d13]
private theorem s16 : Safe r278 r32 r33 3 := safeMove p280 v281 (by decide +kernel) s15
private def r282 : List F := [f243,f185,f184,f197,f25,f5,f26,f27]
private theorem s17 : Safe r282 r32 r33 3 := safeCut f199 s12 s16
private def r283 : List F := [f185,f184,f197,f25,f5,f26,f27]
private theorem s18 : Safe r283 r32 r33 3 := safeCut f186 s11 s17
private def p284 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f25),((2,8),f6),((3,7),f7),((6,7),f7)],7,f86⟩
private def v285 : List Dual := [d10,d69,d69,d129,d15,d38]
private def d286 : Dual := (1,[(3,1),(8,2)])
private def v287 : List Dual := [d10,d69,d129,d286]
private def v288 : List Dual := [d69,d10]
private def t19 : Tree := (.step p284 v285 (.step p192 v287 (.step p195 v288 (.endAt d13))))
private def r289 : List F := [f85,f8,f144,f184,f197,f25,f5,f26,f27]
private theorem s19 : Safe r289 r32 r33 3 := checks_sound t19 (by decide +kernel)
private def p290 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f25),((2,8),f6),((3,7),f7)],6,f7⟩
private def v291 : List Dual := [d10,d69,d39,d13,d15,d38]
private def d292 : Dual := (1,[(2,1),(4,1),(5,1)])
private def v293 : List Dual := [d37,d37,d96,d101,d292,d13,d13,d292]
private def p294 : Plan := ⟨[((1,9),f31),((2,8),f207),((3,7),f203),((4,6),f5)],5,f5⟩
private def d295 : Dual := (1,[(0,2),(2,2),(4,1)])
private def d296 : Dual := (1,[(4,1),(5,2)])
private def d297 : Dual := (1,[(1,1),(5,2)])
private def d298 : Dual := (1,[(0,2),(2,3),(4,2)])
private def d299 : Dual := (1,[(0,1),(2,2),(4,2)])
private def d300 : Dual := (1,[(1,1),(3,1),(5,1)])
private def v301 : List Dual := [d211,d96,d46,d11,d295,d296,d297,d298,d299,d300,d101,d102]
private def d302 : Dual := (1,[(0,1),(3,1)])
private def v303 : List Dual := [d102,d39,d46,d302,d102,d39,d13,d13,d39]
private def f304 : F := ⟨5,1,-3,0,0,0⟩
private def p305 : Plan := ⟨[((1,9),f31),((2,8),f223),((3,7),f223),((3,6),f304),((4,6),f25)],5,f25⟩
private def d306 : Dual := (1,[(2,1),(4,1),(10,1)])
private def d307 : Dual := (1,[(3,3),(5,2)])
private def d308 : Dual := (1,[(3,2),(5,2)])
private def d309 : Dual := (1,[(2,2),(4,2)])
private def v310 : List Dual := [d306,d306,d307,d46,d11,d151,d300,d308,d309,d102,d148]
private def v311 : List Dual := [d102,d13,d236,d15,d102]
private def p312 : Plan := ⟨[((1,9),f31),((2,8),f223),((3,7),f223),((3,6),f304),((4,6),f223),((4,5),f127)],5,f223⟩
private def d313 : Dual := (1,[(0,1),(3,1),(5,1)])
private def d314 : Dual := (1,[(10,2)])
private def v315 : List Dual := [d306,d306,d307,d306,d313,d314,d308,d309,d102,d148]
private def t20 : Tree := (.step p290 v291 (.cut f43 (.step p204 v293 (.step p294 v301 (.endAt d217))) (.cut f218 (.step p220 v303 (.step p305 v310 (.endAt d217))) (.step p235 v311 (.step p312 v315 (.endAt d74))))))
private def r316 : List F := [f106,f8,f144,f184,f197,f25,f5,f26,f27]
private theorem s20 : Safe r316 r32 r33 3 := checks_sound t20 (by decide +kernel)
private def r317 : List F := [f8,f144,f184,f197,f25,f5,f26,f27]
private theorem s21 : Safe r317 r32 r33 3 := safeCut f85 s19 s20
private def p318 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f25),((2,8),f6),((3,7),f29),((3,6),f106)],6,f29⟩
private def v319 : List Dual := [d15,d46,d13,d38,d39]
private def p320 : Plan := ⟨[((1,9),f31),((2,9),f26),((2,8),f1),((3,7),f25),((3,6),f218),((4,6),f29)],5,f29⟩
private def d321 : Dual := (2,[(0,2),(1,1),(3,1),(8,1)])
private def v322 : List Dual := [d38,d152,d10,d321,d11,d152,d13,d13,d152]
private def f323 : F := ⟨-3,2,0,0,0,0⟩
private def p324 : Plan := ⟨[((1,9),f31),((2,8),f31),((2,7),f323),((3,7),f31),((3,6),f106),((4,6),f25),((5,6),f25)],6,f253⟩
private def d325 : Dual := (1,[(0,2),(3,2)])
private def v326 : List Dual := [d231,d39,d10,d10,d325,d38,d15]
private def p327 : Plan := ⟨[((1,9),f31),((2,9),f26),((2,8),f4),((2,7),f2),((3,7),f26),((3,6),f143),((4,6),f29)],5,f29⟩
private def d328 : Dual := (2,[(1,1),(3,1),(8,1)])
private def v329 : List Dual := [d38,d13,d38,d328,d11]
private def p330 : Plan := ⟨[((1,9),f31),((2,8),f31),((2,7),f323),((3,7),f31),((3,6),f106),((4,6),f25)],5,f25⟩
private def d331 : Dual := (1,[(3,2)])
private def v332 : List Dual := [d331,d38,d37,d46,d13,d101,d15,d10]
private def p333 : Plan := ⟨[((1,9),f31),((2,8),f31),((2,7),f323),((3,7),f31),((3,6),f106),((4,6),f31),((4,5),f274)],5,f31⟩
private def v334 : List Dual := [d331,d38,d13,d15,d10]
private def t22 : Tree := (.step p318 v319 (.cut f113 (.step p320 v322 (.step p324 v326 (.endAt d74))) (.step p327 v329 (.cut f271 (.step p330 v332 (.endAt d217)) (.step p333 v334 (.endAt d74))))))
private def r335 : List F := [f122,f144,f184,f197,f25,f5,f26,f27]
private theorem s22 : Safe r335 r32 r33 3 := checks_sound t22 (by decide +kernel)
private def r336 : List F := [f144,f184,f197,f25,f5,f26,f27]
private theorem s23 : Safe r336 r32 r33 3 := safeCut f8 s21 s22
private def r337 : List F := [f184,f197,f25,f5,f26,f27]
private theorem s24 : Safe r337 r32 r33 3 := safeCut f185 s18 s23
private def f338 : F := ⟨1,0,-1,0,0,0⟩
private def f339 : F := ⟨2,0,-2,0,0,0⟩
private def p340 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f25),((2,8),f260),((2,7),f144),((3,7),f7),((6,7),f7)],7,f339⟩
private def d341 : Dual := (1,[(0,2)])
private def v342 : List Dual := [d15,d38,d11,d11,d341]
private def p343 : Plan := ⟨[((0,9),f4),((1,8),f191),((2,7),f25),((3,6),f260),((4,5),f200)],5,f18⟩
private def d344 : Dual := (2,[(2,1),(6,1),(7,2)])
private def d345 : Dual := (1,[(7,2)])
private def v346 : List Dual := [d15,d344,d341,d345]
private def p347 : Plan := ⟨[((0,9),f4),((1,8),f200),((2,7),f191),((3,6),f260),((4,5),f25)],5,f18⟩
private def v348 : List Dual := [d344,d15]
private def t25 : Tree := (.step p340 v342 (.step p343 v346 (.step p347 v348 (.endAt d13))))
private def f349 : F := ⟨-3,1,0,0,0,0⟩
private def r350 : List F := [f338,f199,f349,f197,f25,f5,f26,f27]
private theorem s25 : Safe r350 r32 r33 3 := checks_sound t25 (by decide +kernel)
private def f351 : F := ⟨5,0,0,-1,0,0⟩
private def p352 : Plan := ⟨[((1,9),f31),((2,9),f25),((3,8),f4),((3,7),f25),((3,6),f351),((4,6),f25),((4,5),f82)],5,f5⟩
private def v353 : List Dual := [d10,d10,d96,d10,d302,d46,d13,d102]
private def f354 : F := ⟨-1,-1,-1,2,0,0⟩
private def f355 : F := ⟨-3,0,0,2,0,0⟩
private def p356 : Plan := ⟨[((0,9),f4),((1,9),f82),((2,8),f355),((3,7),f351),((4,6),f5)],5,f5⟩
private def d357 : Dual := (1,[(6,2)])
private def d358 : Dual := (1,[(1,2),(3,2)])
private def d359 : Dual := (1,[(5,2)])
private def d360 : Dual := (1,[(5,3)])
private def d361 : Dual := (1,[(1,3),(3,3)])
private def d362 : Dual := (1,[(1,3),(3,2),(4,1)])
private def d363 : Dual := (1,[(0,1),(5,1)])
private def d364 : Dual := (1,[(1,2),(3,1),(4,1)])
private def v365 : List Dual := [d54,d357,d101,d46,d11,d358,d359,d360,d361,d362,d363,d13,d364]
private def d366 : Dual := (3,[(16,1),(21,1),(24,1)])
private def p367 : Plan := ⟨[((0,9),f4),((1,9),f25),((1,8),f62),((2,8),f355),((3,7),f351),((4,6),f5)],5,f5⟩
private def v368 : List Dual := [d37,d13,d357,d101,d46,d11,d358,d359,d360,d361,d101,d37]
private def d369 : Dual := (3,[(0,1),(25,1)])
private def t26 : Tree := (.step p352 v353 (.cut f354 (.step p356 v365 (.endAt d366)) (.step p367 v368 (.endAt d369))))
private def r370 : List F := [f43,f279,f199,f349,f197,f25,f5,f26,f27]
private def f371 : F := ⟨4,0,0,0,0,0⟩
private def r372 : List F := [f18,f31,f25,f371,f243,f200,f260,f25,f4,f191]
private theorem s26 : Safe r370 r372 r33 2 := checks_sound t26 (by decide +kernel)
private def f373 : F := ⟨6,0,0,-1,0,0⟩
private def p374 : Plan := ⟨[((1,9),f31),((2,9),f27),((2,8),f126),((3,7),f25),((3,6),f373),((4,6),f197),((4,5),f35)],5,f25⟩
private def v375 : List Dual := [d38,d39,d37,d302,d48,d141,d46,d13,d39]
private def f376 : F := ⟨-3,-1,-1,2,0,0⟩
private def f377 : F := ⟨-4,0,1,1,0,0⟩
private def f378 : F := ⟨9,0,-2,-1,0,0⟩
private def p379 : Plan := ⟨[((0,9),f4),((1,9),f35),((2,8),f207),((3,7),f377),((3,6),f378),((4,6),f25)],5,f25⟩
private def d380 : Dual := (1,[(6,1),(10,1)])
private def d381 : Dual := (1,[(3,1),(6,1)])
private def d382 : Dual := (1,[(1,1),(4,3)])
private def d383 : Dual := (1,[(1,2),(4,2),(5,1)])
private def d384 : Dual := (1,[(1,2),(4,1),(5,1)])
private def v385 : List Dual := [d150,d380,d381,d382,d46,d11,d15,d10,d383,d302,d13,d384]
private def d386 : Dual := (3,[(16,1),(21,1),(25,1)])
private def f387 : F := ⟨3,1,1,-2,0,0⟩
private def p388 : Plan := ⟨[((0,9),f4),((1,9),f197),((1,8),f387),((2,8),f207),((3,7),f377),((3,6),f378),((4,6),f25)],5,f25⟩
private def v389 : List Dual := [d149,d13,d380,d381,d382,d46,d11,d15,d10,d10,d15]
private def d390 : Dual := (3,[(0,1),(22,1),(23,1)])
private def f391 : F := ⟨4,0,-1,0,0,0⟩
private def p392 : Plan := ⟨[((1,9),f31),((2,9),f27),((2,8),f4),((2,7),f234),((3,7),f7),((3,6),f391),((4,6),f27),((4,5),f144)],5,f7⟩
private def d393 : Dual := (1,[(9,1)])
private def v394 : List Dual := [d38,d13,d393,d15,d38,d10]
private def f395 : F := ⟨-1,0,2,0,0,0⟩
private def f396 : F := ⟨7,0,-3,0,0,0⟩
private def p397 : Plan := ⟨[((0,9),f4),((1,9),f144),((2,8),f395),((3,7),f223),((3,6),f396),((4,6),f223),((4,5),f127)],5,f223⟩
private def d398 : Dual := (1,[(4,3)])
private def d399 : Dual := (1,[(4,2),(5,1)])
private def d400 : Dual := (1,[(4,1),(5,1)])
private def v401 : List Dual := [d37,d314,d266,d398,d266,d54,d314,d399,d302,d13,d400]
private def p402 : Plan := ⟨[((0,9),f4),((1,9),f27),((1,8),f85),((2,8),f395),((3,7),f223),((3,6),f396),((4,6),f223),((4,5),f127)],5,f223⟩
private def v403 : List Dual := [d15,d13,d314,d266,d398,d266,d54,d314,d10,d15]
private def t27 : Tree := (.cut f218 (.step p374 v375 (.cut f376 (.step p379 v385 (.endAt d386)) (.step p388 v389 (.endAt d390)))) (.step p392 v394 (.cut f143 (.step p397 v401 (.endAt d74)) (.step p402 v403 (.endAt d74)))))
private def r404 : List F := [f234,f279,f199,f349,f197,f25,f5,f26,f27]
private theorem s27 : Safe r404 r372 r33 2 := checks_sound t27 (by decide +kernel)
private def r405 : List F := [f279,f199,f349,f197,f25,f5,f26,f27]
private theorem s28 : Safe r405 r372 r33 2 := safeCut f43 s26 s27
private def p406 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f25),((2,8),f260),((2,7),f144),((3,7),f7)],6,f7⟩
private def v407 : List Dual := [d15,d38,d11,d39,d13]
private theorem s29 : Safe r405 r32 r33 3 := safeMove p406 v407 (by decide +kernel) s28
private def r408 : List F := [f199,f349,f197,f25,f5,f26,f27]
private theorem s30 : Safe r408 r32 r33 3 := safeCut f338 s25 s29
private def p409 : Plan := ⟨[((1,9),f31),((2,9),f4),((2,8),f25),((3,7),f25),((3,6),f218),((4,6),f5),((4,5),f113)],5,f5⟩
private def d410 : Dual := (2,[(0,2),(1,1),(7,1)])
private def v411 : List Dual := [d15,d15,d410,d10,d96,d37,d13,d15]
private def f412 : F := ⟨-3,-1,0,2,0,0⟩
private def f413 : F := ⟨-2,-1,0,2,0,0⟩
private def f414 : F := ⟨2,1,0,-1,0,0⟩
private def f415 : F := ⟨-2,-1,1,1,0,0⟩
private def f416 : F := ⟨6,1,0,-3,0,0⟩
private def p417 : Plan := ⟨[((0,9),f4),((1,9),f113),((2,8),f203),((2,7),f413),((3,7),f414),((3,6),f415),((4,6),f25),((5,6),f25)],6,f416⟩
private def d418 : Dual := (2,[(1,2),(3,1),(7,1)])
private def d419 : Dual := (1,[(0,1),(1,1),(2,1)])
private def d420 : Dual := (1,[(1,3),(3,1)])
private def d421 : Dual := (1,[(1,2),(3,1)])
private def v422 : List Dual := [d101,d193,d13,d418,d419,d10,d10,d420,d13,d421]
private def p423 : Plan := ⟨[((0,9),f4),((1,9),f25),((1,8),f99),((2,8),f42),((2,7),f4),((3,7),f5),((3,6),f43),((4,6),f25),((5,6),f25)],6,f245⟩
private def v424 : List Dual := [d10,d13,d46,d37,d48,d10,d10,d39]
private def t31 : Tree := (.step p409 v411 (.cut f412 (.step p417 v422 (.endAt d46)) (.step p423 v424 (.endAt d46))))
private def r425 : List F := [f245,f257,f349,f197,f25,f5,f26,f27]
private def r426 : List F := [f18,f31,f5,f7,f29,f29,f191,f25,f4,f260]
private theorem s31 : Safe r425 r426 r33 2 := checks_sound t31 (by decide +kernel)
private def p427 : Plan := ⟨[((1,9),f31),((2,9),f4),((2,8),f4),((2,7),f197),((3,7),f4),((3,6),f27),((4,6),f31),((4,5),f144)],5,f31⟩
private def d428 : Dual := (2,[(1,1),(7,1)])
private def v429 : List Dual := [d13,d428,d38]
private def f430 : F := ⟨3,-1,0,0,0,0⟩
private def p431 : Plan := ⟨[((0,9),f4),((1,9),f144),((2,8),f29),((2,7),f145),((3,7),f26),((3,6),f143),((4,6),f25)],5,f25⟩
private def d432 : Dual := (2,[(4,1),(8,1)])
private def v433 : List Dual := [d10,d69,d39,d432,d101,d37,d46,d13,d48,d39,d10]
private def d434 : Dual := (3,[(16,1),(24,1)])
private def p435 : Plan := ⟨[((0,9),f4),((1,9),f144),((2,8),f29),((2,7),f145),((3,7),f26),((3,6),f143),((4,6),f26),((4,5),f2)],5,f26⟩
private def v436 : List Dual := [d10,d69,d39,d432,d101,d432,d13,d69,d39,d10]
private def p437 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f349),((2,8),f260),((2,7),f4),((3,7),f31),((3,6),f279),((4,6),f25)],5,f25⟩
private def v438 : List Dual := [d39,d15,d37,d46,d13,d38]
private def d439 : Dual := (3,[(16,1)])
private def p440 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f349),((2,8),f260),((2,7),f4),((3,7),f31),((3,6),f279),((4,6),f31),((4,5),f274)],5,f31⟩
private def v441 : List Dual := [d39,d15,d13]
private def t32 : Tree := (.step p427 v429 (.cut f430 (.cut f113 (.step p431 v433 (.endAt d434)) (.step p435 v436 (.endAt d46))) (.cut f271 (.step p437 v438 (.endAt d439)) (.step p440 v441 (.endAt d46)))))
private def r442 : List F := [f274,f257,f349,f197,f25,f5,f26,f27]
private theorem s32 : Safe r442 r426 r33 2 := checks_sound t32 (by decide +kernel)
private def r443 : List F := [f257,f349,f197,f25,f5,f26,f27]
private theorem s33 : Safe r443 r426 r33 2 := safeCut f245 s31 s32
private def p444 : Plan := ⟨[((0,9),f4),((1,9),f4),((1,8),f25),((2,8),f260),((2,7),f144),((3,7),f31),((3,6),f279)],6,f31⟩
private def v445 : List Dual := [d38,d39,d13]
private theorem s34 : Safe r443 r32 r33 3 := safeMove p444 v445 (by decide +kernel) s33
private def r446 : List F := [f349,f197,f25,f5,f26,f27]
private theorem s35 : Safe r446 r32 r33 3 := safeCut f199 s30 s34
private def r447 : List F := [f197,f25,f5,f26,f27]
private theorem s36 : Safe r447 r32 r33 3 := safeCut f184 s24 s35
private def r448 : List F := [f25,f5,f26,f27]
theorem closed : Safe r448 r32 r33 3 := safeCut f0 s10 s36
end FiveCert.Chamber.Replay.Gap15Run02Part0

namespace FiveCert.Chamber.Replay.Gap15Run02Part1
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨1,-1,0,1,0,0⟩
private def f1 : F := ⟨0,-1,0,1,0,0⟩
private def f2 : F := ⟨1,-1,-1,1,0,0⟩
private def f3 : F := ⟨1,0,0,0,0,0⟩
private def f4 : F := ⟨0,1,0,0,0,0⟩
private def f5 : F := ⟨0,0,1,0,0,0⟩
private def f6 : F := ⟨0,1,-1,0,0,0⟩
private def p7 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f4),((3,8),f5),((6,7),f5)],7,f6⟩
private def d8 : Dual := (1,[(5,1)])
private def d9 : Dual := (1,[(6,1)])
private def d10 : Dual := (1,[(0,1),(3,1),(5,2)])
private def d11 : Dual := (1,[(4,1)])
private def d12 : Dual := (1,[(3,1)])
private def d13 : Dual := (1,[(0,1)])
private def d14 : Dual := (1,[(3,1),(5,1),(6,1)])
private def v15 : List Dual := [d8,d9,d9,d10,d11,d12,d13,d14]
private def f16 : F := ⟨0,0,0,0,0,0⟩
private def p17 : Plan := ⟨[((0,9),f3),((1,8),f5),((2,7),f3),((3,6),f4),((4,5),f5)],5,f16⟩
private def d18 : Dual := (1,[(1,1),(3,1),(6,1)])
private def v19 : List Dual := [d9,d8,d9,d10,d18]
private def p20 : Plan := ⟨[((0,9),f3),((1,8),f5),((2,7),f5),((3,6),f4),((4,5),f3)],5,f16⟩
private def v21 : List Dual := [d9,d9,d8]
private def t0 : Tree := (.step p7 v15 (.step p17 v19 (.step p20 v21 (.endAt d13))))
private def f22 : F := ⟨1,0,0,-1,0,0⟩
private def f23 : F := ⟨-1,0,0,1,0,0⟩
private def f24 : F := ⟨-1,1,0,0,0,0⟩
private def f25 : F := ⟨-1,0,1,0,0,0⟩
private def r26 : List F := [f2,f1,f0,f22,f23,f24,f25]
private def f27 : F := ⟨1,1,0,0,0,0⟩
private def f28 : F := ⟨1,0,0,1,0,0⟩
private def f29 : F := ⟨2,0,0,0,0,0⟩
private def r30 : List F := [f3,f23,f27,f5,f16,f16,f5,f4,f28,f29]
private def r31 : List F := [f16,f16,f28,f5,f27,f27,f5,f28,f16,f16]
private theorem s0 : Safe r26 r30 r31 3 := checks_sound t0 (by decide +kernel)
private def f32 : F := ⟨1,0,-1,1,0,0⟩
private def f33 : F := ⟨-1,1,1,-1,0,0⟩
private def p34 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f4),((3,8),f0),((3,7),f33)],6,f5⟩
private def d35 : Dual := (1,[(2,1)])
private def d36 : Dual := (1,[(1,1)])
private def d37 : Dual := (1,[(1,1),(2,1),(4,1)])
private def v38 : List Dual := [d9,d35,d36,d8,d11,d13,d37]
private def f39 : F := ⟨2,1,-1,0,0,0⟩
private def p40 : Plan := ⟨[((1,9),f3),((2,9),f3),((3,9),f25),((3,7),f39),((4,6),f25)],5,f5⟩
private def d41 : Dual := (1,[(1,1),(2,1)])
private def d42 : Dual := (1,[(0,1),(4,1),(6,1)])
private def d43 : Dual := (1,[(1,1),(2,2),(4,1)])
private def v44 : List Dual := [d41,d42,d41,d42,d43,d43,d42]
private def f45 : F := ⟨-3,-1,2,0,0,0⟩
private def p46 : Plan := ⟨[((1,9),f3),((2,9),f25),((2,8),f3),((3,7),f25),((4,7),f39),((5,6),f39)],6,f45⟩
private def d47 : Dual := (1,[(1,2),(2,3),(4,1)])
private def v48 : List Dual := [d41,d41,d42,d42,d47,d43,d42]
private def d49 : Dual := (1,[(18,1)])
private def t1 : Tree := (.step p34 v38 (.step p40 v44 (.step p46 v48 (.endAt d49))))
private def f50 : F := ⟨-2,1,1,-1,0,0⟩
private def r51 : List F := [f32,f50,f1,f0,f22,f23,f24,f25]
private theorem s1 : Safe r51 r30 r31 3 := checks_sound t1 (by decide +kernel)
private def f52 : F := ⟨-1,0,1,-1,0,0⟩
private def p53 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f4),((3,8),f0),((3,7),f4),((3,6),f52)],6,f28⟩
private def v54 : List Dual := [d9,d35,d9,d13,d8,d11]
private def f55 : F := ⟨3,-1,-1,1,0,0⟩
private def p56 : Plan := ⟨[((1,9),f3),((2,9),f29),((3,7),f50),((4,6),f28)],5,f28⟩
private def d57 : Dual := (1,[(1,1),(7,1)])
private def d58 : Dual := (1,[(1,1),(5,1),(7,1)])
private def d59 : Dual := (1,[(0,1),(6,1)])
private def v60 : List Dual := [d57,d58,d59,d13,d57,d9,d8]
private def f61 : F := ⟨0,0,0,1,0,0⟩
private def f62 : F := ⟨5,-2,-2,3,0,0⟩
private def p63 : Plan := ⟨[((1,9),f3),((2,9),f61),((2,8),f3),((2,7),f29),((4,7),f50),((5,7),f50)],7,f62⟩
private def d64 : Dual := (1,[(0,2),(6,1)])
private def v65 : List Dual := [d9,d57,d57,d64]
private def f66 : F := ⟨-3,1,1,-1,0,0⟩
private def p67 : Plan := ⟨[((1,9),f3),((2,9),f29),((3,7),f3),((3,6),f66),((4,6),f28)],5,f28⟩
private def v68 : List Dual := [d13,d8,d9,d9,d8]
private def f69 : F := ⟨4,-1,-1,2,0,0⟩
private def f70 : F := ⟨3,-1,-1,2,0,0⟩
private def f71 : F := ⟨-4,1,1,-1,0,0⟩
private def p72 : Plan := ⟨[((1,9),f3),((2,9),f61),((2,8),f3),((2,7),f29),((3,7),f66),((4,7),f3),((5,6),f3)],6,f71⟩
private def d73 : Dual := (1,[(8,1)])
private def d74 : Dual := (1,[(2,1),(7,1)])
private def v75 : List Dual := [d73,d35,d35,d13,d74]
private def f76 : F := ⟨-5,1,1,-1,0,0⟩
private def p77 : Plan := ⟨[((1,9),f3),((2,9),f61),((2,8),f3),((2,7),f29),((3,7),f66),((4,6),f3),((5,6),f3)],6,f76⟩
private def d78 : Dual := (1,[(0,1),(8,1)])
private def v79 : List Dual := [d73,d35,d78,d36,d13]
private def d80 : Dual := (1,[(14,1)])
private def f81 : F := ⟨-4,1,1,-2,0,0⟩
private def p82 : Plan := ⟨[((1,9),f3),((2,9),f61),((2,8),f3),((2,7),f29),((3,7),f28),((3,6),f81),((4,6),f3),((5,6),f3)],6,f23⟩
private def d83 : Dual := (1,[(7,1)])
private def v84 : List Dual := [d83,d13,d83]
private def t2 : Tree := (.step p53 v54 (.cut f55 (.step p56 v60 (.step p63 v65 (.endAt d35))) (.step p67 v68 (.cut f69 (.cut f70 (.step p72 v75 (.endAt d8)) (.step p77 v79 (.endAt d80))) (.step p82 v84 (.endAt d80))))))
private def f85 : F := ⟨-2,0,1,-1,0,0⟩
private def r86 : List F := [f85,f50,f1,f0,f22,f23,f24,f25]
private theorem s2 : Safe r86 r30 r31 3 := checks_sound t2 (by decide +kernel)
private def r87 : List F := [f50,f1,f0,f22,f23,f24,f25]
private theorem s3 : Safe r87 r30 r31 3 := safeCut f32 s1 s2
private def r88 : List F := [f1,f0,f22,f23,f24,f25]
private theorem s4 : Safe r88 r30 r31 3 := safeCut f2 s0 s3
private def f89 : F := ⟨-1,1,-1,0,0,0⟩
private def f90 : F := ⟨0,1,-2,0,0,0⟩
private def p91 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f4),((3,7),f5),((6,7),f5)],7,f90⟩
private def d92 : Dual := (1,[(0,2),(3,1),(4,1)])
private def v93 : List Dual := [d9,d83,d83,d92,d8,d11,d12,d35]
private def d94 : Dual := (1,[(3,1),(4,1),(7,2)])
private def v95 : List Dual := [d83,d9,d83,d92,d94]
private def v96 : List Dual := [d83,d83,d9]
private def p97 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f4),((3,7),f5)],6,f5⟩
private def v98 : List Dual := [d9,d83,d8,d11,d36,d13,d12,d35]
private def f99 : F := ⟨1,1,-1,0,0,0⟩
private def p100 : Plan := ⟨[((1,9),f3),((2,9),f3),((3,9),f25),((3,7),f3),((3,6),f99),((4,6),f25)],5,f5⟩
private def d101 : Dual := (1,[(0,1),(2,1),(5,1)])
private def v102 : List Dual := [d101,d36,d101]
private def f103 : F := ⟨-2,1,0,0,0,0⟩
private def p104 : Plan := ⟨[((1,9),f3),((2,9),f25),((2,8),f3),((3,7),f4),((4,6),f3),((5,6),f3)],6,f103⟩
private def d105 : Dual := (1,[(2,1),(5,1)])
private def v106 : List Dual := [d101,d9,d105,d13,d36]
private def d107 : Dual := (1,[(9,1)])
private def t5 : Tree := (.cut f89 (.step p91 v93 (.step p17 v95 (.step p20 v96 (.endAt d13)))) (.step p97 v98 (.step p100 v102 (.step p104 v106 (.endAt d107)))))
private def f108 : F := ⟨-1,1,0,-1,0,0⟩
private def r109 : List F := [f6,f108,f0,f22,f23,f24,f25]
private theorem s5 : Safe r109 r30 r31 3 := checks_sound t5 (by decide +kernel)
private def f110 : F := ⟨0,-1,1,0,0,0⟩
private def p111 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f4),((3,7),f4),((3,6),f110)],6,f4⟩
private def v112 : List Dual := [d8,d8,d13,d11,d12,d35,d36]
private def f113 : F := ⟨-2,0,1,0,0,0⟩
private def p114 : Plan := ⟨[((1,9),f3),((2,9),f29),((3,7),f3),((3,6),f113),((4,6),f4)],5,f4⟩
private def d115 : Dual := (1,[(0,1),(1,1),(4,1)])
private def d116 : Dual := (1,[(2,1),(3,1)])
private def d117 : Dual := (1,[(1,1),(4,1)])
private def v118 : List Dual := [d115,d8,d116,d117,d117,d116]
private def f119 : F := ⟨-3,0,1,0,0,0⟩
private def p120 : Plan := ⟨[((1,9),f3),((2,9),f24),((2,8),f3),((2,7),f29),((3,7),f113),((4,7),f3),((5,6),f3)],6,f119⟩
private def d121 : Dual := (1,[(3,1),(6,1)])
private def d122 : Dual := (1,[(2,1),(3,1),(6,1)])
private def v123 : List Dual := [d121,d122,d122,d13,d35]
private def f124 : F := ⟨-4,0,1,0,0,0⟩
private def p125 : Plan := ⟨[((1,9),f3),((2,9),f24),((2,8),f3),((2,7),f29),((3,7),f113),((4,6),f3),((5,6),f3)],6,f124⟩
private def d126 : Dual := (1,[(0,1),(3,1),(6,1)])
private def v127 : List Dual := [d121,d122,d126,d36,d13]
private def f128 : F := ⟨-2,-1,1,0,0,0⟩
private def p129 : Plan := ⟨[((1,9),f3),((2,9),f24),((2,8),f3),((2,7),f29),((3,7),f4),((3,6),f128),((4,6),f3),((5,6),f3)],6,f103⟩
private def v130 : List Dual := [d105,d9,d13,d105]
private def t6 : Tree := (.step p111 v112 (.step p114 v118 (.cut f39 (.cut f99 (.step p120 v123 (.endAt d49)) (.step p125 v127 (.endAt d49))) (.step p129 v130 (.endAt d73)))))
private def f131 : F := ⟨-1,-1,1,0,0,0⟩
private def r132 : List F := [f131,f108,f0,f22,f23,f24,f25]
private theorem s6 : Safe r132 r30 r31 3 := checks_sound t6 (by decide +kernel)
private def r133 : List F := [f108,f0,f22,f23,f24,f25]
private theorem s7 : Safe r133 r30 r31 3 := safeCut f6 s5 s6
private def r134 : List F := [f0,f22,f23,f24,f25]
private theorem s8 : Safe r134 r30 r31 3 := safeCut f1 s4 s7
private def f135 : F := ⟨0,0,-1,1,0,0⟩
private def f136 : F := ⟨1,0,-2,1,0,0⟩
private def p137 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f28),((2,7),f108),((3,7),f5),((6,7),f5)],7,f136⟩
private def d138 : Dual := (1,[(0,2),(3,1)])
private def v139 : List Dual := [d35,d9,d9,d138,d11,d12]
private def p140 : Plan := ⟨[((0,9),f3),((1,8),f5),((2,7),f3),((3,6),f28),((4,5),f33)],5,f16⟩
private def d141 : Dual := (2,[(2,1),(3,1),(5,1),(6,2)])
private def d142 : Dual := (1,[(3,1),(6,2)])
private def v143 : List Dual := [d9,d141,d138,d142]
private def p144 : Plan := ⟨[((0,9),f3),((1,8),f33),((2,7),f5),((3,6),f28),((4,5),f3)],5,f16⟩
private def v145 : List Dual := [d141,d9]
private def p146 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f28),((2,7),f108),((3,7),f5)],6,f5⟩
private def v147 : List Dual := [d35,d9,d11,d12,d36,d13]
private def f148 : F := ⟨2,0,-1,1,0,0⟩
private def p149 : Plan := ⟨[((1,9),f3),((2,9),f3),((3,9),f25),((3,7),f3),((3,6),f148),((4,6),f25),((4,5),f108)],5,f5⟩
private def d150 : Dual := (1,[(0,1),(4,1)])
private def v151 : List Dual := [d150,d36,d150,d35]
private def f152 : F := ⟨-3,1,0,-1,0,0⟩
private def f153 : F := ⟨1,-1,1,1,0,0⟩
private def f154 : F := ⟨-2,1,0,-1,0,0⟩
private def f155 : F := ⟨1,0,1,0,0,0⟩
private def p156 : Plan := ⟨[((0,9),f3),((1,9),f154),((2,8),f155),((3,7),f28),((4,6),f3),((5,6),f3)],6,f23⟩
private def d157 : Dual := (1,[(1,1),(3,1),(5,1)])
private def v158 : List Dual := [d36,d9,d35,d12,d157,d13,d13,d157]
private def f159 : F := ⟨-1,1,-1,-1,0,0⟩
private def p160 : Plan := ⟨[((0,9),f3),((1,9),f25),((1,8),f159),((2,8),f155),((3,7),f28),((4,6),f3),((5,6),f3)],6,f23⟩
private def d161 : Dual := (1,[(2,1),(6,1)])
private def v162 : List Dual := [d161,d13,d9,d35,d12]
private def p163 : Plan := ⟨[((0,9),f3),((2,9),f25),((2,8),f29),((3,7),f28),((4,6),f3),((5,6),f3)],6,f23⟩
private def d164 : Dual := (1,[(1,1),(5,1)])
private def v165 : List Dual := [d164,d8,d12,d13,d36,d35,d12,d13]
private def t9 : Tree := (.cut f135 (.step p137 v139 (.step p140 v143 (.step p144 v145 (.endAt d13)))) (.step p146 v147 (.step p149 v151 (.cut f152 (.cut f153 (.step p156 v158 (.endAt d9)) (.step p160 v162 (.endAt d9))) (.step p163 v165 (.endAt d35))))))
private def r166 : List F := [f32,f154,f22,f23,f24,f25]
private theorem s9 : Safe r166 r30 r31 3 := checks_sound t9 (by decide +kernel)
private def f167 : F := ⟨-4,1,0,0,0,0⟩
private def f168 : F := ⟨4,-1,0,0,0,0⟩
private def f169 : F := ⟨-3,1,0,0,0,0⟩
private def f170 : F := ⟨6,-1,0,0,0,0⟩
private def p171 : Plan := ⟨[((0,9),f3),((1,9),f169),((2,8),f24),((2,7),f170),((3,7),f113),((4,7),f3),((5,6),f3)],6,f119⟩
private def d172 : Dual := (2,[(5,1),(7,1),(8,1)])
private def d173 : Dual := (1,[(4,1),(7,1)])
private def d174 : Dual := (1,[(2,1),(4,1),(7,1)])
private def v175 : List Dual := [d12,d172,d35,d173,d173,d13,d174,d35,d12]
private def p176 : Plan := ⟨[((0,9),f3),((1,9),f169),((2,8),f24),((2,7),f170),((3,7),f113),((4,6),f3),((5,6),f3)],6,f124⟩
private def d177 : Dual := (1,[(0,1),(3,1)])
private def v178 : List Dual := [d12,d172,d35,d173,d177,d36,d13,d35,d12]
private def p179 : Plan := ⟨[((0,9),f3),((1,9),f169),((2,8),f24),((2,7),f170),((3,7),f103),((3,6),f110),((4,6),f3),((5,6),f3)],6,f167⟩
private def d180 : Dual := (2,[(4,1),(6,1),(7,1)])
private def d181 : Dual := (1,[(4,1),(6,1)])
private def v182 : List Dual := [d35,d180,d36,d181,d13,d35,d36,d35]
private def t10 : Tree := (.cut f6 (.cut f89 (.step p171 v175 (.endAt d49)) (.step p176 v178 (.endAt d49))) (.step p179 v182 (.endAt d83)))
private def r183 : List F := [f168,f167,f85,f154,f22,f23,f24,f25]
private def f184 : F := ⟨5,0,0,0,0,0⟩
private def f185 : F := ⟨4,0,0,0,0,0⟩
private def r186 : List F := [f3,f169,f184,f113,f3,f3,f113,f185,f24,f29]
private theorem s10 : Safe r183 r186 r31 1 := checks_sound t10 (by decide +kernel)
private def f187 : F := ⟨4,0,-1,0,0,0⟩
private def f188 : F := ⟨3,0,-1,0,0,0⟩
private def f189 : F := ⟨3,0,0,0,0,0⟩
private def p190 : Plan := ⟨[((0,9),f3),((1,9),f3),((1,8),f167),((2,8),f189),((2,7),f29),((3,7),f113),((4,7),f3),((5,6),f3)],6,f119⟩
private def v191 : List Dual := [d35,d173,d173,d13,d173]
private def p192 : Plan := ⟨[((0,9),f3),((1,9),f3),((1,8),f167),((2,8),f189),((2,7),f29),((3,7),f113),((4,6),f3),((5,6),f3)],6,f124⟩
private def v193 : List Dual := [d35,d173,d13,d36,d13]
private def p194 : Plan := ⟨[((0,9),f3),((1,9),f3),((1,8),f167),((2,8),f189),((2,7),f29),((3,7),f29),((3,6),f124),((4,6),f3),((5,6),f3)],6,f16⟩
private def v195 : List Dual := [d36,d13]
private def t11 : Tree := (.cut f187 (.cut f188 (.step p190 v191 (.endAt d49)) (.step p192 v193 (.endAt d49))) (.step p194 v195 (.endAt d13)))
private def f196 : F := ⟨-5,1,0,0,0,0⟩
private def r197 : List F := [f196,f167,f85,f154,f22,f23,f24,f25]
private theorem s11 : Safe r197 r186 r31 1 := checks_sound t11 (by decide +kernel)
private def r198 : List F := [f167,f85,f154,f22,f23,f24,f25]
private theorem s12 : Safe r198 r186 r31 1 := safeCut f168 s10 s11
private def f199 : F := ⟨5,-1,0,0,0,0⟩
private def p200 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f24),((2,7),f199),((3,7),f113),((4,7),f3),((5,6),f3)],6,f119⟩
private def v201 : List Dual := [d180,d35,d121,d121,d181,d35,d13,d122]
private def p202 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f24),((2,7),f199),((3,7),f113),((4,6),f3),((5,6),f3)],6,f124⟩
private def v203 : List Dual := [d180,d35,d121,d42,d181,d35,d36,d13]
private def p204 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f24),((2,7),f199),((3,7),f24),((3,6),f131),((4,6),f3),((5,6),f3)],6,f169⟩
private def d205 : Dual := (2,[(3,1),(5,1),(6,1)])
private def d206 : Dual := (1,[(3,1),(5,1)])
private def v207 : List Dual := [d205,d36,d205,d13,d206,d206,d36]
private def t13 : Tree := (.cut f99 (.cut f6 (.step p200 v201 (.endAt d35)) (.step p202 v203 (.endAt d35))) (.step p204 v207 (.endAt d35)))
private def f208 : F := ⟨3,-1,0,0,0,0⟩
private def r209 : List F := [f208,f85,f154,f22,f23,f24,f25]
private theorem s13 : Safe r209 r186 r31 1 := checks_sound t13 (by decide +kernel)
private def r210 : List F := [f85,f154,f22,f23,f24,f25]
private theorem s14 : Safe r210 r186 r31 1 := safeCut f167 s12 s13
private def p211 : Plan := ⟨[((1,9),f3),((2,9),f29),((3,7),f3),((3,6),f113),((4,6),f29),((4,5),f103)],5,f29⟩
private def d212 : Dual := (1,[(1,1),(3,1)])
private def v213 : List Dual := [d177,d212,d12,d35]
private def f214 : F := ⟨2,0,0,1,0,0⟩
private def r215 : List F := [f16,f3,f29,f25,f4,f4,f5,f3,f16,f214]
private theorem s15 : Safe r210 r215 r31 2 := safeMove p211 v213 (by decide +kernel) s14
private def p216 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f28),((2,7),f108),((3,7),f28),((3,6),f52)],6,f28⟩
private def v217 : List Dual := [d36,d13,d12,d35]
private theorem s16 : Safe r210 r30 r31 3 := safeMove p216 v217 (by decide +kernel) s15
private def r218 : List F := [f154,f22,f23,f24,f25]
private theorem s17 : Safe r218 r30 r31 3 := safeCut f32 s9 s16
private def r219 : List F := [f22,f23,f24,f25]
theorem closed : Safe r219 r30 r31 3 := safeCut f0 s8 s17
end FiveCert.Chamber.Replay.Gap15Run02Part1

namespace FiveCert.Chamber.Replay.Gap15Run02Part2
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨1,-1,0,1,0,0⟩
private def f1 : F := ⟨-2,0,1,0,0,0⟩
private def f2 : F := ⟨1,1,-1,0,0,0⟩
private def f3 : F := ⟨2,0,0,1,0,0⟩
private def f4 : F := ⟨0,1,0,-1,0,0⟩
private def f5 : F := ⟨-1,0,1,0,0,0⟩
private def f6 : F := ⟨0,0,1,0,0,0⟩
private def p7 : Plan := ⟨[((2,9),f3),((2,8),f4),((3,7),f5)],6,f6⟩
private def d8 : Dual := (1,[(3,1),(4,1)])
private def d9 : Dual := (1,[(1,1)])
private def d10 : Dual := (1,[(0,1)])
private def d11 : Dual := (1,[(1,1),(2,1),(3,1)])
private def d12 : Dual := (1,[(2,1)])
private def v13 : List Dual := [d8,d9,d10,d11,d12,d8]
private def f14 : F := ⟨1,0,0,1,0,0⟩
private def f15 : F := ⟨-1,0,1,-1,0,0⟩
private def f16 : F := ⟨3,1,-1,0,0,0⟩
private def f17 : F := ⟨1,1,-1,-1,0,0⟩
private def p18 : Plan := ⟨[((2,9),f14),((3,9),f15),((3,7),f16),((5,6),f5)],6,f17⟩
private def d19 : Dual := (1,[(1,1),(3,1)])
private def d20 : Dual := (1,[(0,1),(3,1)])
private def d21 : Dual := (1,[(0,1),(2,1),(3,1)])
private def d22 : Dual := (1,[(1,1),(2,1)])
private def v23 : List Dual := [d19,d10,d9,d20,d9,d21,d22,d20]
private def f24 : F := ⟨1,0,0,0,0,0⟩
private def f25 : F := ⟨-1,0,1,-2,0,0⟩
private def f26 : F := ⟨0,0,0,0,0,0⟩
private def p27 : Plan := ⟨[((0,8),f24),((3,7),f14),((3,6),f25),((4,5),f16)],5,f26⟩
private def d28 : Dual := (1,[(1,1),(3,2)])
private def d29 : Dual := (1,[(3,1)])
private def v30 : List Dual := [d28,d10,d9,d21,d29,d29,d9,d21,d20,d22]
private def d31 : Dual := (1,[(18,1)])
private def f32 : F := ⟨0,1,0,0,0,0⟩
private def f33 : F := ⟨-1,-1,1,0,0,0⟩
private def f34 : F := ⟨1,1,0,0,0,0⟩
private def p35 : Plan := ⟨[((2,9),f3),((2,8),f4),((3,7),f32),((3,6),f33)],6,f34⟩
private def d36 : Dual := (1,[(4,1)])
private def v37 : List Dual := [d8,d36,d10,d12,d8]
private def f38 : F := ⟨3,0,-1,2,0,0⟩
private def f39 : F := ⟨-1,-2,1,-1,0,0⟩
private def p40 : Plan := ⟨[((2,9),f3),((3,7),f15),((4,6),f32),((5,6),f32)],6,f39⟩
private def d41 : Dual := (1,[(2,1),(4,1)])
private def d42 : Dual := (1,[(5,1)])
private def d43 : Dual := (1,[(1,1),(3,1),(4,2)])
private def d44 : Dual := (1,[(1,1),(4,2),(5,1)])
private def d45 : Dual := (1,[(4,1),(5,1)])
private def v46 : List Dual := [d41,d42,d42,d43,d10,d44,d45,d29]
private def f47 : F := ⟨1,1,0,1,0,0⟩
private def p48 : Plan := ⟨[((0,8),f24),((2,7),f47),((3,7),f24),((4,5),f15)],5,f26⟩
private def d49 : Dual := (1,[(0,1),(4,1),(5,2)])
private def v50 : List Dual := [d41,d42,d8,d42,d8,d43,d49]
private def f51 : F := ⟨-3,0,1,-2,0,0⟩
private def f52 : F := ⟨2,-2,0,1,0,0⟩
private def p53 : Plan := ⟨[((2,9),f3),((3,7),f3),((3,6),f51),((4,6),f32),((5,6),f32)],6,f52⟩
private def d54 : Dual := (1,[(3,2),(4,1)])
private def v55 : List Dual := [d10,d42,d42,d54,d45,d29]
private def p56 : Plan := ⟨[((0,8),f24),((2,7),f47),((3,7),f24),((3,6),f51),((4,5),f3)],5,f26⟩
private def d57 : Dual := (1,[(4,1),(5,2)])
private def v58 : List Dual := [d10,d42,d8,d42,d8,d54,d57]
private def t0 : Tree := (.cut f2 (.step p7 v13 (.step p18 v23 (.step p27 v30 (.endAt d31)))) (.step p35 v37 (.cut f38 (.step p40 v46 (.step p48 v50 (.endAt d31))) (.step p53 v55 (.step p56 v58 (.endAt d31))))))
private def f59 : F := ⟨0,0,0,-1,0,0⟩
private def f60 : F := ⟨-1,1,0,0,0,0⟩
private def r61 : List F := [f1,f0,f59,f60,f5]
private def f62 : F := ⟨2,1,0,0,0,0⟩
private def r63 : List F := [f26,f26,f62,f5,f26,f26,f6,f32,f24,f3]
private def r64 : List F := [f26,f26,f14,f6,f34,f34,f6,f14,f26,f26]
private theorem s0 : Safe r61 r63 r64 3 := checks_sound t0 (by decide +kernel)
private def f65 : F := ⟨0,1,-1,0,0,0⟩
private def p66 : Plan := ⟨[((2,9),f3),((2,8),f4),((6,7),f6)],7,f65⟩
private def d67 : Dual := (1,[(2,1),(3,1)])
private def v68 : List Dual := [d67,d36,d20,d36,d10,d9,d67]
private def p69 : Plan := ⟨[((0,8),f24),((2,7),f14),((3,7),f24),((3,6),f4)],6,f26⟩
private def d70 : Dual := (1,[(1,1),(2,1),(4,1)])
private def v71 : List Dual := [d67,d36,d10,d36,d10,d20,d70]
private def p72 : Plan := ⟨[((2,8),f24),((2,6),f24),((4,5),f3)],5,f26⟩
private def v73 : List Dual := [d67,d9,d67,d9]
private def t1 : Tree := (.step p66 v68 (.step p69 v71 (.step p72 v73 (.endAt d31))))
private def f74 : F := ⟨1,0,-1,0,0,0⟩
private def r75 : List F := [f74,f0,f59,f60,f5]
private theorem s1 : Safe r75 r63 r64 3 := checks_sound t1 (by decide +kernel)
private def r76 : List F := [f0,f59,f60,f5]
private theorem s2 : Safe r76 r63 r64 3 := safeCut f1 s0 s1
private def f77 : F := ⟨2,0,-1,1,0,0⟩
private def f78 : F := ⟨-1,1,0,-1,0,0⟩
private def p79 : Plan := ⟨[((2,9),f3),((2,8),f24),((2,7),f78),((3,7),f5)],6,f6⟩
private def v80 : List Dual := [d12,d9,d10,d19]
private def f81 : F := ⟨4,-1,-1,1,0,0⟩
private def f82 : F := ⟨4,0,-1,1,0,0⟩
private def f83 : F := ⟨-3,1,1,-1,0,0⟩
private def f84 : F := ⟨-2,1,1,-1,0,0⟩
private def p85 : Plan := ⟨[((2,9),f14),((3,9),f15),((3,7),f82),((4,6),f83)],5,f84⟩
private def d86 : Dual := (1,[(4,1),(5,1),(6,1)])
private def d87 : Dual := (1,[(1,1),(4,1)])
private def v88 : List Dual := [d41,d9,d67,d86,d10,d67,d12,d87]
private def f89 : F := ⟨3,-1,0,0,0,0⟩
private def f90 : F := ⟨-5,2,1,0,0,0⟩
private def f91 : F := ⟨9,-2,-2,1,0,0⟩
private def p92 : Plan := ⟨[((1,9),f24),((3,9),f83),((3,7),f89),((4,7),f90),((4,6),f91)],5,f82⟩
private def d93 : Dual := (1,[(0,1),(2,1),(4,1)])
private def d94 : Dual := (1,[(2,1),(3,2)])
private def d95 : Dual := (1,[(0,2),(4,1)])
private def d96 : Dual := (1,[(0,1),(4,1)])
private def d97 : Dual := (1,[(2,3),(3,2)])
private def d98 : Dual := (1,[(0,2),(1,1),(4,1)])
private def v99 : List Dual := [d67,d93,d94,d95,d9,d67,d96,d97,d98]
private def f100 : F := ⟨-4,1,1,-1,0,0⟩
private def f101 : F := ⟨2,0,0,0,0,0⟩
private def p102 : Plan := ⟨[((2,9),f14),((3,9),f15),((3,7),f82),((4,6),f24),((4,5),f100)],5,f101⟩
private def v103 : List Dual := [d41,d9,d10,d12,d87]
private def f104 : F := ⟨-6,1,1,-1,0,0⟩
private def f105 : F := ⟨6,-1,-1,1,0,0⟩
private def f106 : F := ⟨-5,1,1,-1,0,0⟩
private def f107 : F := ⟨-5,1,1,-2,0,0⟩
private def f108 : F := ⟨5,-1,0,1,0,0⟩
private def f109 : F := ⟨-3,1,0,0,0,0⟩
private def f110 : F := ⟨7,-1,-1,1,0,0⟩
private def p111 : Plan := ⟨[((0,9),f24),((1,9),f106),((2,8),f14),((3,8),f107),((3,7),f108),((4,7),f109),((4,6),f110)],5,f82⟩
private def d112 : Dual := (1,[(1,1),(6,1)])
private def d113 : Dual := (1,[(1,1),(4,1),(6,1)])
private def v114 : List Dual := [d9,d112,d96,d19,d10,d29,d113,d20,d10,d9]
private def d115 : Dual := (3,[(16,1),(21,1)])
private def f116 : F := ⟨1,0,0,-1,0,0⟩
private def f117 : F := ⟨3,0,-1,1,0,0⟩
private def p118 : Plan := ⟨[((0,9),f24),((1,9),f24),((1,8),f104),((2,8),f14),((3,8),f116),((3,7),f5),((4,7),f117),((4,6),f24)],5,f82⟩
private def d119 : Dual := (1,[(6,1)])
private def d120 : Dual := (1,[(4,1),(6,1)])
private def v121 : List Dual := [d10,d119,d36,d29,d29,d120,d29]
private def d122 : Dual := (3,[(16,1)])
private def f123 : F := ⟨4,-1,0,0,0,0⟩
private def f124 : F := ⟨-2,1,0,1,0,0⟩
private def f125 : F := ⟨6,-1,-1,0,0,0⟩
private def p126 : Plan := ⟨[((0,9),f24),((2,9),f14),((3,8),f100),((3,7),f123),((4,7),f124),((4,6),f125)],5,f82⟩
private def d127 : Dual := (1,[(0,1),(3,1),(5,1)])
private def d128 : Dual := (1,[(0,1),(5,1)])
private def d129 : Dual := (1,[(0,1),(2,1),(5,1)])
private def v130 : List Dual := [d9,d127,d22,d128,d12,d9,d10,d19,d129,d42]
private def d131 : Dual := (2,[(16,1)])
private def t3 : Tree := (.step p79 v80 (.cut f81 (.step p85 v88 (.step p92 v99 (.endAt d12))) (.step p102 v103 (.cut f104 (.cut f105 (.step p111 v114 (.endAt d115)) (.step p118 v121 (.endAt d122))) (.step p126 v130 (.endAt d131))))))
private def f132 : F := ⟨-2,1,0,-1,0,0⟩
private def r133 : List F := [f77,f1,f132,f59,f60,f5]
private theorem s3 : Safe r133 r63 r64 3 := checks_sound t3 (by decide +kernel)
private def f134 : F := ⟨-1,-1,1,-1,0,0⟩
private def p135 : Plan := ⟨[((2,9),f3),((3,7),f15),((4,6),f32)],5,f32⟩
private def d136 : Dual := (1,[(3,1),(5,1)])
private def d137 : Dual := (1,[(2,1),(5,1)])
private def v138 : List Dual := [d136,d119,d10,d87,d9,d137]
private def p139 : Plan := ⟨[((1,9),f24),((2,9),f60),((2,7),f14),((3,7),f24),((4,7),f15)],5,f15⟩
private def d140 : Dual := (1,[(5,1),(7,1)])
private def v141 : List Dual := [d36,d136,d140,d87,d10]
private def d142 : Dual := (2,[(5,1),(14,1)])
private def f143 : F := ⟨1,1,-1,1,0,0⟩
private def p144 : Plan := ⟨[((2,9),f3),((3,7),f15),((4,6),f15),((4,5),f143)],5,f15⟩
private def v145 : List Dual := [d136,d136,d10,d140,d9,d137]
private def f146 : F := ⟨-1,1,-1,1,0,0⟩
private def f147 : F := ⟨-2,-1,2,-2,0,0⟩
private def f148 : F := ⟨0,1,-1,1,0,0⟩
private def f149 : F := ⟨-1,-1,2,-1,0,0⟩
private def p150 : Plan := ⟨[((0,9),f24),((1,9),f148),((2,8),f143),((2,7),f149),((3,7),f24),((4,7),f15)],5,f15⟩
private def d151 : Dual := (1,[(7,1),(9,1)])
private def d152 : Dual := (1,[(1,1),(3,1),(7,1)])
private def v153 : List Dual := [d9,d12,d10,d140,d151,d152,d10,d10,d152]
private def d154 : Dual := (2,[(16,1),(21,1)])
private def f155 : F := ⟨-2,0,1,-1,0,0⟩
private def f156 : F := ⟨2,1,-2,2,0,0⟩
private def p157 : Plan := ⟨[((0,9),f24),((1,9),f155),((1,8),f156),((2,8),f15),((2,7),f14),((3,7),f24),((4,7),f15)],5,f15⟩
private def v158 : List Dual := [d36,d10,d140,d140,d151]
private def d159 : Dual := (2,[(16,1),(24,1)])
private def f160 : F := ⟨1,-1,1,0,0,0⟩
private def p161 : Plan := ⟨[((0,9),f24),((2,9),f155),((2,8),f143),((2,7),f160),((3,7),f24),((4,7),f15)],5,f15⟩
private def d162 : Dual := (1,[(6,1),(8,1)])
private def v163 : List Dual := [d29,d9,d10,d120,d162,d9,d10,d9,d10]
private def d164 : Dual := (1,[(16,1)])
private def t4 : Tree := (.cut f134 (.step p135 v138 (.step p139 v141 (.endAt d142))) (.step p144 v145 (.cut f146 (.cut f147 (.step p150 v153 (.endAt d154)) (.step p157 v158 (.endAt d159))) (.step p161 v163 (.endAt d164)))))
private def f165 : F := ⟨-3,0,1,-1,0,0⟩
private def r166 : List F := [f38,f165,f1,f132,f59,f60,f5]
private def r167 : List F := [f26,f26,f3,f15,f32,f32,f15,f3,f26,f3]
private theorem s4 : Safe r166 r167 r64 2 := checks_sound t4 (by decide +kernel)
private def f168 : F := ⟨2,-1,0,1,0,0⟩
private def p169 : Plan := ⟨[((2,9),f3),((3,7),f3),((3,6),f51),((4,6),f32)],5,f32⟩
private def v170 : List Dual := [d9,d119,d10,d36]
private def f171 : F := ⟨3,1,-1,2,0,0⟩
private def f172 : F := ⟨2,1,-1,2,0,0⟩
private def f173 : F := ⟨-2,0,1,-2,0,0⟩
private def p174 : Plan := ⟨[((1,9),f24),((2,9),f60),((2,7),f14),((3,7),f173),((4,7),f171),((4,6),f134)],5,f3⟩
private def d175 : Dual := (1,[(4,1),(7,1)])
private def v176 : List Dual := [d119,d175,d10,d67,d119,d12]
private def p177 : Plan := ⟨[((1,9),f24),((2,9),f60),((2,7),f14),((3,7),f173),((4,6),f3)],5,f3⟩
private def d178 : Dual := (1,[(0,1),(6,1)])
private def v179 : List Dual := [d119,d175,d178,d22,d9,d10]
private def f180 : F := ⟨-3,-1,1,-2,0,0⟩
private def p181 : Plan := ⟨[((1,9),f24),((2,9),f60),((2,7),f14),((3,7),f34),((3,6),f180),((4,6),f3)],5,f3⟩
private def v182 : List Dual := [d42,d10,d42,d9]
private def t5 : Tree := (.step p169 v170 (.cut f171 (.cut f172 (.step p174 v176 (.endAt d12)) (.step p177 v179 (.endAt d12))) (.step p181 v182 (.endAt d12))))
private def f183 : F := ⟨-4,0,1,-2,0,0⟩
private def r184 : List F := [f168,f183,f165,f1,f132,f59,f60,f5]
private theorem s5 : Safe r184 r167 r64 2 := checks_sound t5 (by decide +kernel)
private def f185 : F := ⟨-4,1,0,-1,0,0⟩
private def f186 : F := ⟨4,-1,0,2,0,0⟩
private def f187 : F := ⟨-3,1,0,-1,0,0⟩
private def f188 : F := ⟨5,-1,0,3,0,0⟩
private def p189 : Plan := ⟨[((0,9),f24),((1,9),f187),((2,8),f132),((2,7),f188),((3,7),f173),((4,7),f143),((4,6),f160)],5,f3⟩
private def d190 : Dual := (1,[(6,1),(9,1)])
private def d191 : Dual := (1,[(3,1),(9,1)])
private def v192 : List Dual := [d29,d36,d12,d190,d10,d137,d191,d12,d12,d191]
private def d193 : Dual := (3,[(16,1),(23,1)])
private def p194 : Plan := ⟨[((0,9),f24),((1,9),f187),((2,8),f132),((2,7),f188),((3,7),f173),((4,6),f3)],5,f3⟩
private def d195 : Dual := (1,[(0,1),(3,1),(9,1)])
private def v196 : List Dual := [d29,d36,d12,d190,d195,d22,d9,d10,d12,d191]
private def p197 : Plan := ⟨[((0,9),f24),((1,9),f187),((2,8),f132),((2,7),f188),((3,7),f78),((3,6),f134),((4,6),f3)],5,f3⟩
private def d198 : Dual := (1,[(7,1)])
private def d199 : Dual := (1,[(2,1),(8,1)])
private def v200 : List Dual := [d12,d29,d9,d198,d10,d199,d9,d9,d199]
private def d201 : Dual := (3,[(16,1),(22,1)])
private def t6 : Tree := (.cut f143 (.cut f148 (.step p189 v192 (.endAt d193)) (.step p194 v196 (.endAt d193))) (.step p197 v200 (.endAt d201)))
private def r202 : List F := [f186,f185,f187,f183,f165,f1,f132,f59,f60,f5]
private def f203 : F := ⟨3,0,0,2,0,0⟩
private def f204 : F := ⟨4,0,0,2,0,0⟩
private def r205 : List F := [f24,f187,f203,f173,f3,f3,f51,f204,f132,f3]
private theorem s6 : Safe r202 r205 r64 1 := checks_sound t6 (by decide +kernel)
private def f206 : F := ⟨5,0,-1,3,0,0⟩
private def f207 : F := ⟨4,0,-1,3,0,0⟩
private def f208 : F := ⟨-4,1,0,-2,0,0⟩
private def p209 : Plan := ⟨[((0,9),f24),((1,9),f14),((1,8),f208),((2,8),f3),((2,7),f14),((3,7),f173),((4,7),f206),((4,6),f51)],5,f3⟩
private def v210 : List Dual := [d12,d190,d10,d42]
private def d211 : Dual := (3,[(0,1)])
private def p212 : Plan := ⟨[((0,9),f24),((1,9),f14),((1,8),f208),((2,8),f3),((2,7),f14),((3,7),f173),((4,6),f3)],5,f3⟩
private def v213 : List Dual := [d12,d190,d10,d9,d9,d10]
private def f214 : F := ⟨3,0,0,1,0,0⟩
private def f215 : F := ⟨-5,0,1,-3,0,0⟩
private def p216 : Plan := ⟨[((0,9),f24),((1,9),f14),((1,8),f208),((2,8),f3),((2,7),f14),((3,7),f214),((3,6),f215),((4,6),f3)],5,f3⟩
private def v217 : List Dual := [d9,d10]
private def t7 : Tree := (.cut f206 (.cut f207 (.step p209 v210 (.endAt d211)) (.step p212 v213 (.endAt d211))) (.step p216 v217 (.endAt d211)))
private def f218 : F := ⟨-5,1,0,-2,0,0⟩
private def r219 : List F := [f218,f185,f187,f183,f165,f1,f132,f59,f60,f5]
private theorem s7 : Safe r219 r205 r64 1 := checks_sound t7 (by decide +kernel)
private def r220 : List F := [f185,f187,f183,f165,f1,f132,f59,f60,f5]
private theorem s8 : Safe r220 r205 r64 1 := safeCut f186 s6 s7
private def f221 : F := ⟨1,1,-1,2,0,0⟩
private def f222 : F := ⟨0,-1,1,-1,0,0⟩
private def p223 : Plan := ⟨[((0,9),f24),((2,9),f14),((2,8),f132),((2,7),f186),((3,7),f173),((4,7),f172),((4,6),f222)],5,f3⟩
private def d224 : Dual := (1,[(5,1),(8,1)])
private def v225 : List Dual := [d29,d12,d224,d10,d41,d29,d12,d29,d12]
private def p226 : Plan := ⟨[((0,9),f24),((2,9),f14),((2,8),f132),((2,7),f186),((3,7),f173),((4,6),f3)],5,f3⟩
private def v227 : List Dual := [d29,d12,d224,d29,d12,d20,d22,d9,d10]
private def f228 : F := ⟨-2,-1,1,-2,0,0⟩
private def p229 : Plan := ⟨[((0,9),f24),((2,9),f14),((2,8),f132),((2,7),f186),((3,7),f32),((3,6),f228),((4,6),f3)],5,f3⟩
private def d230 : Dual := (1,[(8,1)])
private def v231 : List Dual := [d12,d9,d230,d10,d12,d9,d12,d9]
private def t9 : Tree := (.cut f172 (.cut f221 (.step p223 v225 (.endAt d131)) (.step p226 v227 (.endAt d131))) (.step p229 v231 (.endAt d131)))
private def f232 : F := ⟨3,-1,0,1,0,0⟩
private def r233 : List F := [f232,f187,f183,f165,f1,f132,f59,f60,f5]
private theorem s9 : Safe r233 r205 r64 1 := checks_sound t9 (by decide +kernel)
private def r234 : List F := [f187,f183,f165,f1,f132,f59,f60,f5]
private theorem s10 : Safe r234 r205 r64 1 := safeCut f185 s8 s9
private def p235 : Plan := ⟨[((2,9),f3),((3,7),f3),((3,6),f51),((4,6),f3),((4,5),f132)],5,f3⟩
private theorem s11 : Safe r234 r167 r64 2 := safeMove p235 v217 (by decide +kernel) s10
private def r236 : List F := [f183,f165,f1,f132,f59,f60,f5]
private theorem s12 : Safe r236 r167 r64 2 := safeCut f168 s5 s11
private def r237 : List F := [f165,f1,f132,f59,f60,f5]
private theorem s13 : Safe r237 r167 r64 2 := safeCut f38 s4 s12
private def p238 : Plan := ⟨[((2,9),f3),((2,8),f24),((2,7),f78),((3,7),f14),((3,6),f155)],6,f3⟩
private def v239 : List Dual := [d12,d10]
private theorem s14 : Safe r237 r63 r64 3 := safeMove p238 v239 (by decide +kernel) s13
private def r240 : List F := [f1,f132,f59,f60,f5]
private theorem s15 : Safe r240 r63 r64 3 := safeCut f77 s3 s14
private def f241 : F := ⟨1,0,-1,1,0,0⟩
private def p242 : Plan := ⟨[((2,9),f3),((2,8),f24),((2,7),f78),((6,7),f6)],7,f241⟩
private def v243 : List Dual := [d9,d36,d10,d36,d10]
private def p244 : Plan := ⟨[((0,8),f24),((2,7),f14),((3,7),f24),((3,6),f24),((4,5),f78)],5,f26⟩
private def v245 : List Dual := [d9,d36,d10,d36,d10,d10,d41]
private def p246 : Plan := ⟨[((0,8),f24),((1,8),f132),((2,8),f24),((3,6),f24),((4,5),f3)],5,f26⟩
private def v247 : List Dual := [d10]
private def p248 : Plan := ⟨[((0,8),f24),((2,8),f24),((3,6),f24),((4,5),f3)],5,f26⟩
private def v249 : List Dual := [d12,d10,d12,d10]
private def t16 : Tree := (.step p242 v243 (.step p244 v245 (.cut f187 (.step p246 v247 (.endAt d31)) (.step p248 v249 (.endAt d31)))))
private def r250 : List F := [f74,f132,f59,f60,f5]
private theorem s16 : Safe r250 r63 r64 3 := checks_sound t16 (by decide +kernel)
private def r251 : List F := [f132,f59,f60,f5]
private theorem s17 : Safe r251 r63 r64 3 := safeCut f1 s15 s16
private def r252 : List F := [f59,f60,f5]
private theorem s18 : Safe r252 r63 r64 3 := safeCut f0 s2 s17
private def p253 : Plan := ⟨[((0,8),f24),((1,8),f32),((3,6),f6)],5,f3⟩
private def v254 : List Dual := [d9,d12,d10]
private def f255 : F := ⟨0,0,0,1,0,0⟩
private def r256 : List F := [f24,f32,f26,f6,f255,f3,f6,f26,f34,f26]
theorem closed : Safe r252 r256 r64 4 := safeMove p253 v254 (by decide +kernel) s18
end FiveCert.Chamber.Replay.Gap15Run02Part2

namespace FiveCert.Chamber.Replay.Gap15Run02Part3
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,0,0,1,0,0⟩
private def f1 : F := ⟨-2,0,0,1,0,0⟩
private def f2 : F := ⟨2,0,0,-1,0,0⟩
private def f3 : F := ⟨0,0,-1,1,0,0⟩
private def f4 : F := ⟨-1,0,-1,1,0,0⟩
private def f5 : F := ⟨1,0,0,0,0,0⟩
private def f6 : F := ⟨0,0,1,0,0,0⟩
private def f7 : F := ⟨0,0,-2,1,0,0⟩
private def p8 : Plan := ⟨[((0,9),f5),((1,9),f0),((2,8),f5),((3,8),f6),((6,8),f6)],8,f7⟩
private def d9 : Dual := (1,[(3,1)])
private def d10 : Dual := (1,[(6,1)])
private def d11 : Dual := (1,[(0,2),(2,1)])
private def d12 : Dual := (1,[(2,1)])
private def v13 : List Dual := [d9,d10,d10,d11,d12,d9]
private def f14 : F := ⟨1,0,-2,1,0,0⟩
private def f15 : F := ⟨1,0,2,-1,0,0⟩
private def f16 : F := ⟨0,0,0,0,0,0⟩
private def p17 : Plan := ⟨[((1,9),f14),((1,8),f0),((1,7),f15),((3,6),f5),((4,5),f6)],5,f16⟩
private def d18 : Dual := (1,[(2,1),(6,2)])
private def d19 : Dual := (1,[(0,1),(2,1)])
private def d20 : Dual := (1,[(0,1)])
private def d21 : Dual := (1,[(2,1),(6,1)])
private def v22 : List Dual := [d11,d9,d18,d10,d10,d19,d20,d21]
private def f23 : F := ⟨2,0,2,-1,0,0⟩
private def p24 : Plan := ⟨[((0,8),f5),((2,8),f3),((2,7),f6),((3,6),f23)],6,f16⟩
private def v25 : List Dual := [d20,d10,d21,d20,d21,d20,d21]
private def d26 : Dual := (1,[(15,1),(23,1)])
private def p27 : Plan := ⟨[((0,9),f5),((1,9),f0),((2,8),f5),((3,8),f6)],6,f6⟩
private def d28 : Dual := (1,[(1,1)])
private def v29 : List Dual := [d9,d10,d28,d20,d12,d9]
private def f30 : F := ⟨0,0,0,1,0,0⟩
private def f31 : F := ⟨1,0,1,-1,0,0⟩
private def p32 : Plan := ⟨[((1,9),f30),((3,9),f5),((4,8),f0),((4,6),f5),((4,5),f31)],5,f1⟩
private def d33 : Dual := (1,[(4,1)])
private def v34 : List Dual := [d33,d9,d20,d9,d20,d28]
private def f35 : F := ⟨-1,0,1,0,0,0⟩
private def p36 : Plan := ⟨[((0,8),f5),((1,8),f35),((2,8),f5),((2,7),f5),((3,6),f5),((4,5),f0)],5,f16⟩
private def d37 : Dual := (1,[(0,1),(3,1)])
private def v38 : List Dual := [d37,d9,d9,d12]
private def d39 : Dual := (1,[(18,1)])
private def t0 : Tree := (.cut f4 (.step p8 v13 (.step p17 v22 (.step p24 v25 (.endAt d26)))) (.step p27 v29 (.step p32 v34 (.step p36 v38 (.endAt d39)))))
private def f40 : F := ⟨0,-1,0,0,0,0⟩
private def r41 : List F := [f3,f2,f1,f0,f40,f35]
private def f42 : F := ⟨1,0,0,1,0,0⟩
private def f43 : F := ⟨2,0,0,0,0,0⟩
private def r44 : List F := [f5,f0,f5,f6,f16,f16,f6,f16,f42,f43]
private def f45 : F := ⟨1,1,0,0,0,0⟩
private def r46 : List F := [f16,f16,f42,f6,f45,f45,f6,f42,f16,f16]
private theorem s0 : Safe r41 r44 r46 3 := checks_sound t0 (by decide +kernel)
private def f47 : F := ⟨0,0,1,-1,0,0⟩
private def p48 : Plan := ⟨[((0,9),f5),((1,9),f0),((2,8),f5),((3,8),f30),((3,6),f47)],6,f30⟩
private def v49 : List Dual := [d12,d9,d20,d28,d12]
private def f50 : F := ⟨-1,0,-1,2,0,0⟩
private def p51 : Plan := ⟨[((1,9),f30),((2,9),f5),((3,8),f47),((4,6),f30)],5,f30⟩
private def d52 : Dual := (1,[(1,1),(2,1)])
private def v53 : List Dual := [d33,d28,d33,d52,d20,d20,d52]
private def f54 : F := ⟨0,0,-2,3,0,0⟩
private def p55 : Plan := ⟨[((1,9),f30),((2,8),f30),((2,7),f5),((4,7),f47),((5,7),f47)],7,f54⟩
private def v56 : List Dual := [d33,d33,d28,d28,d11]
private def d57 : Dual := (2,[(2,1),(23,1)])
private def f58 : F := ⟨1,0,1,-2,0,0⟩
private def p59 : Plan := ⟨[((1,9),f30),((2,9),f5),((3,8),f0),((3,6),f58),((4,6),f30)],5,f30⟩
private def v60 : List Dual := [d33,d9,d20,d33]
private def f61 : F := ⟨-1,0,-1,3,0,0⟩
private def f62 : F := ⟨-2,0,-1,3,0,0⟩
private def f63 : F := ⟨2,0,1,-3,0,0⟩
private def p64 : Plan := ⟨[((1,9),f30),((2,8),f30),((2,7),f5),((3,7),f58),((4,7),f0),((5,6),f0)],6,f63⟩
private def d65 : Dual := (1,[(5,1)])
private def d66 : Dual := (1,[(2,1),(4,1)])
private def d67 : Dual := (1,[(0,1),(4,1)])
private def v68 : List Dual := [d10,d10,d12,d65,d65,d66,d67,d12]
private def f69 : F := ⟨3,0,1,-4,0,0⟩
private def p70 : Plan := ⟨[((1,9),f30),((2,8),f30),((2,7),f5),((3,7),f58),((4,6),f0),((5,6),f0)],6,f69⟩
private def v71 : List Dual := [d10,d10,d12,d65,d65,d67,d28,d20]
private def d72 : Dual := (1,[(15,1)])
private def f73 : F := ⟨1,0,1,-3,0,0⟩
private def p74 : Plan := ⟨[((1,9),f30),((2,8),f30),((2,7),f5),((3,7),f30),((3,6),f73),((4,6),f0),((5,6),f0)],6,f2⟩
private def v75 : List Dual := [d65,d65,d65,d20,d33,d33,d9]
private def t1 : Tree := (.step p48 v49 (.cut f50 (.step p51 v53 (.step p55 v56 (.endAt d57))) (.step p59 v60 (.cut f61 (.cut f62 (.step p64 v68 (.endAt d39)) (.step p70 v71 (.endAt d72))) (.step p74 v75 (.endAt d72))))))
private def f76 : F := ⟨-1,0,1,-1,0,0⟩
private def r77 : List F := [f76,f2,f1,f0,f40,f35]
private theorem s1 : Safe r77 r44 r46 3 := checks_sound t1 (by decide +kernel)
private def r78 : List F := [f2,f1,f0,f40,f35]
private theorem s2 : Safe r78 r44 r46 3 := safeCut f3 s0 s1
private def f79 : F := ⟨2,0,-1,0,0,0⟩
private def f80 : F := ⟨1,0,-1,0,0,0⟩
private def f81 : F := ⟨2,0,-2,0,0,0⟩
private def p82 : Plan := ⟨[((0,9),f5),((1,9),f5),((1,8),f1),((2,8),f5),((3,8),f6),((6,8),f6)],8,f81⟩
private def d83 : Dual := (1,[(0,2)])
private def v84 : List Dual := [d12,d10,d10,d83]
private def f85 : F := ⟨3,0,-2,0,0,0⟩
private def f86 : F := ⟨-1,0,2,0,0,0⟩
private def f87 : F := ⟨-3,0,1,1,0,0⟩
private def p88 : Plan := ⟨[((1,9),f85),((1,8),f5),((1,7),f86),((2,7),f87),((3,6),f5),((4,5),f6)],5,f16⟩
private def d89 : Dual := (1,[(6,2)])
private def v90 : List Dual := [d83,d89,d21,d10,d83,d89]
private def f91 : F := ⟨0,0,2,0,0,0⟩
private def p92 : Plan := ⟨[((0,8),f5),((2,8),f79),((2,7),f6),((3,6),f91),((4,5),f87)],5,f16⟩
private def v93 : List Dual := [d20,d10,d10,d21,d20,d10,d20,d10]
private def t3 : Tree := (.step p82 v84 (.step p88 v90 (.step p92 v93 (.endAt d39))))
private def f94 : F := ⟨-3,0,0,1,0,0⟩
private def r95 : List F := [f80,f79,f94,f1,f0,f40,f35]
private theorem s3 : Safe r95 r44 r46 3 := checks_sound t3 (by decide +kernel)
private def p96 : Plan := ⟨[((0,9),f5),((1,9),f5),((1,8),f1),((2,8),f5),((3,8),f6)],6,f6⟩
private def v97 : List Dual := [d12,d10,d28,d20]
private def f98 : F := ⟨2,0,1,-1,0,0⟩
private def p99 : Plan := ⟨[((1,9),f43),((2,9),f1),((3,8),f5),((4,7),f1),((4,6),f5),((4,5),f98)],5,f94⟩
private def d100 : Dual := (1,[(2,1),(3,1)])
private def v101 : List Dual := [d9,d9,d20,d9,d20,d100]
private def p102 : Plan := ⟨[((0,8),f5),((1,8),f98),((2,8),f5),((2,7),f0),((3,6),f1),((4,5),f5)],5,f16⟩
private def v103 : List Dual := [d20,d33,d9,d9,d19]
private def f104 : F := ⟨3,0,1,-1,0,0⟩
private def f105 : F := ⟨-4,0,0,1,0,0⟩
private def p106 : Plan := ⟨[((1,9),f43),((2,9),f35),((2,8),f4),((3,7),f5),((4,7),f94),((4,6),f5),((4,5),f104)],5,f105⟩
private def v107 : List Dual := [d12,d28,d52,d20,d52,d20,d28]
private def f108 : F := ⟨-4,0,-1,2,0,0⟩
private def p109 : Plan := ⟨[((0,8),f5),((1,8),f104),((2,8),f5),((2,7),f6),((3,6),f108),((4,5),f5)],5,f16⟩
private def d110 : Dual := (1,[(8,1)])
private def d111 : Dual := (1,[(1,1),(4,1)])
private def v112 : List Dual := [d20,d110,d111,d52,d37]
private def f113 : F := ⟨-2,0,-1,1,0,0⟩
private def f114 : F := ⟨-2,0,1,0,0,0⟩
private def p115 : Plan := ⟨[((1,9),f43),((2,9),f35),((2,8),f5),((2,7),f113),((3,7),f5),((4,7),f35),((4,6),f5),((4,5),f5)],5,f114⟩
private def v116 : List Dual := [d12,d20,d12,d12]
private def p117 : Plan := ⟨[((0,8),f5),((1,8),f5),((2,8),f5),((2,7),f6),((3,6),f6),((4,5),f4)],5,f16⟩
private def v118 : List Dual := [d110,d110,d28,d12,d9]
private def t4 : Tree := (.step p96 v97 (.cut f31 (.step p99 v101 (.step p102 v103 (.endAt d39))) (.cut f98 (.step p106 v107 (.step p109 v112 (.endAt d39))) (.step p115 v116 (.step p117 v118 (.endAt d10))))))
private def r119 : List F := [f114,f79,f94,f1,f0,f40,f35]
private theorem s4 : Safe r119 r44 r46 3 := checks_sound t4 (by decide +kernel)
private def r120 : List F := [f79,f94,f1,f0,f40,f35]
private theorem s5 : Safe r120 r44 r46 3 := safeCut f80 s3 s4
private def f121 : F := ⟨3,0,0,-1,0,0⟩
private def p122 : Plan := ⟨[((1,9),f43),((2,9),f5),((2,8),f1),((3,7),f114),((4,6),f43)],5,f43⟩
private def d123 : Dual := (1,[(0,1),(1,1)])
private def v124 : List Dual := [d9,d12,d12,d123,d20,d52,d28,d9]
private def p125 : Plan := ⟨[((1,9),f43),((2,8),f43),((2,7),f5),((3,7),f1),((4,7),f114),((5,6),f114)],6,f3⟩
private def d126 : Dual := (1,[(0,1),(1,2)])
private def v127 : List Dual := [d9,d12,d12,d20,d126,d100]
private def p128 : Plan := ⟨[((1,9),f43),((2,9),f5),((2,8),f1),((3,7),f1),((3,6),f47),((4,6),f43)],5,f43⟩
private def v129 : List Dual := [d9,d9,d20,d9,d28,d28,d9]
private def f130 : F := ⟨4,0,-1,0,0,0⟩
private def f131 : F := ⟨2,0,1,-2,0,0⟩
private def p132 : Plan := ⟨[((1,9),f43),((2,8),f43),((2,7),f5),((3,7),f114),((4,6),f1),((5,6),f1)],6,f131⟩
private def v133 : List Dual := [d9,d33,d33,d52,d20,d111]
private def f134 : F := ⟨-4,0,1,0,0,0⟩
private def f135 : F := ⟨6,0,0,-2,0,0⟩
private def p136 : Plan := ⟨[((1,9),f43),((2,8),f43),((2,7),f5),((3,7),f43),((3,6),f134),((4,6),f1),((5,6),f1)],6,f135⟩
private def d137 : Dual := (1,[(2,2)])
private def v138 : List Dual := [d20,d33,d33,d137]
private def t6 : Tree := (.cut f3 (.step p122 v124 (.step p125 v127 (.endAt d39))) (.step p128 v129 (.cut f130 (.step p132 v133 (.endAt d39)) (.step p136 v138 (.endAt d39)))))
private def f139 : F := ⟨-3,0,1,0,0,0⟩
private def r140 : List F := [f121,f139,f94,f1,f0,f40,f35]
private def f141 : F := ⟨3,0,0,0,0,0⟩
private def r142 : List F := [f16,f43,f0,f114,f43,f43,f35,f1,f5,f141]
private theorem s6 : Safe r140 r142 r46 2 := checks_sound t6 (by decide +kernel)
private def f143 : F := ⟨3,0,-1,0,0,0⟩
private def p144 : Plan := ⟨[((1,9),f43),((2,9),f5),((2,8),f5),((2,7),f94),((3,7),f114),((4,6),f43)],5,f43⟩
private def v145 : List Dual := [d28,d12,d12,d20,d20,d12]
private def f146 : F := ⟨7,0,-1,-1,0,0⟩
private def f147 : F := ⟨-6,0,1,1,0,0⟩
private def f148 : F := ⟨-5,0,1,1,0,0⟩
private def p149 : Plan := ⟨[((1,9),f43),((2,8),f43),((2,7),f5),((3,7),f5),((4,7),f5),((4,6),f147)],5,f148⟩
private def d150 : Dual := (2,[(3,1),(4,2),(8,1)])
private def v151 : List Dual := [d100,d150,d20,d100]
private def d152 : Dual := (2,[(2,1)])
private def f153 : F := ⟨-7,0,1,1,0,0⟩
private def p154 : Plan := ⟨[((1,9),f43),((2,8),f43),((2,7),f5),((3,7),f5),((4,7),f5),((4,6),f5),((4,5),f153)],5,f43⟩
private def v155 : List Dual := [d20]
private def t7 : Tree := (.step p144 v145 (.cut f146 (.step p149 v151 (.endAt d152)) (.step p154 v155 (.endAt d39))))
private def r156 : List F := [f143,f105,f139,f94,f1,f0,f40,f35]
private theorem s7 : Safe r156 r142 r46 2 := checks_sound t7 (by decide +kernel)
private def p157 : Plan := ⟨[((1,9),f43),((2,9),f5),((2,8),f5),((2,7),f94),((3,7),f5),((3,6),f139),((4,6),f43)],5,f43⟩
private def v158 : List Dual := [d28,d20]
private def p159 : Plan := ⟨[((1,9),f43),((2,8),f43),((2,7),f5),((3,7),f114),((4,6),f1)],5,f1⟩
private def d160 : Dual := (1,[(1,1),(3,1)])
private def v161 : List Dual := [d33,d65,d10,d20,d160,d28,d12]
private def p162 : Plan := ⟨[((1,9),f43),((2,8),f43),((2,7),f5),((3,7),f114),((4,6),f114),((4,5),f3)],5,f114⟩
private def d163 : Dual := (2,[(4,1),(9,1)])
private def v164 : List Dual := [d33,d33,d20,d163,d28,d12]
private def f165 : F := ⟨4,0,0,-1,0,0⟩
private def p166 : Plan := ⟨[((1,9),f43),((2,8),f43),((2,7),f5),((3,7),f43),((3,6),f134),((4,6),f1)],5,f1⟩
private def v167 : List Dual := [d28,d65,d10,d20,d9]
private def p168 : Plan := ⟨[((1,9),f43),((2,8),f43),((2,7),f5),((3,7),f43),((3,6),f134),((4,6),f43),((4,5),f105)],5,f43⟩
private def t8 : Tree := (.step p157 v158 (.cut f130 (.cut f47 (.step p159 v161 (.endAt d152)) (.step p162 v164 (.endAt d39))) (.cut f165 (.step p166 v167 (.endAt d152)) (.step p168 v158 (.endAt d39)))))
private def r169 : List F := [f134,f105,f139,f94,f1,f0,f40,f35]
private theorem s8 : Safe r169 r142 r46 2 := checks_sound t8 (by decide +kernel)
private def r170 : List F := [f105,f139,f94,f1,f0,f40,f35]
private theorem s9 : Safe r170 r142 r46 2 := safeCut f143 s7 s8
private def r171 : List F := [f139,f94,f1,f0,f40,f35]
private theorem s10 : Safe r171 r142 r46 2 := safeCut f121 s6 s9
private def p172 : Plan := ⟨[((0,9),f5),((1,9),f5),((1,8),f1),((2,8),f5),((3,8),f43),((3,6),f114)],6,f43⟩
private theorem s11 : Safe r171 r44 r46 3 := safeMove p172 v158 (by decide +kernel) s10
private def r173 : List F := [f94,f1,f0,f40,f35]
private theorem s12 : Safe r173 r44 r46 3 := safeCut f79 s5 s11
private def r174 : List F := [f1,f0,f40,f35]
private theorem s13 : Safe r174 r44 r46 3 := safeCut f2 s2 s12
private def f175 : F := ⟨1,0,-1,1,0,0⟩
private def p176 : Plan := ⟨[((0,9),f5),((2,9),f5),((3,8),f6),((6,8),f6)],8,f14⟩
private def v177 : List Dual := [d65,d65,d11,d9,d12]
private def f178 : F := ⟨2,0,-2,1,0,0⟩
private def f179 : F := ⟨0,0,2,-1,0,0⟩
private def p180 : Plan := ⟨[((1,9),f178),((1,7),f179),((2,7),f6),((4,5),f6)],5,f16⟩
private def d181 : Dual := (1,[(2,1),(5,2)])
private def v182 : List Dual := [d11,d181,d65,d65,d11,d181]
private def p183 : Plan := ⟨[((0,8),f5),((2,8),f5),((3,6),f179),((4,5),f6)],5,f16⟩
private def d184 : Dual := (1,[(2,1),(5,1)])
private def v185 : List Dual := [d181,d65,d20,d184,d20,d184]
private def p186 : Plan := ⟨[((0,9),f5),((2,9),f5),((3,8),f6)],6,f6⟩
private def v187 : List Dual := [d65,d9,d12,d28,d20]
private def p188 : Plan := ⟨[((1,9),f5),((2,9),f5),((4,9),f35),((4,7),f5),((4,5),f5)],5,f114⟩
private def v189 : List Dual := [d37,d37]
private def p190 : Plan := ⟨[((0,8),f5),((2,8),f5),((2,7),f5),((3,6),f5),((4,5),f35)],5,f16⟩
private def v191 : List Dual := [d37,d37,d52]
private def t14 : Tree := (.cut f3 (.step p176 v177 (.step p180 v182 (.step p183 v185 (.endAt d39)))) (.step p186 v187 (.step p188 v189 (.step p190 v191 (.endAt d39)))))
private def f192 : F := ⟨1,0,0,-1,0,0⟩
private def r193 : List F := [f175,f192,f0,f40,f35]
private theorem s14 : Safe r193 r44 r46 3 := checks_sound t14 (by decide +kernel)
private def f194 : F := ⟨-3,0,1,-1,0,0⟩
private def f195 : F := ⟨3,0,-1,1,0,0⟩
private def f196 : F := ⟨-2,0,1,-1,0,0⟩
private def p197 : Plan := ⟨[((1,9),f5),((2,9),f43),((3,7),f196),((4,6),f42)],5,f42⟩
private def v198 : List Dual := [d28,d160,d67,d20,d28,d33,d9]
private def f199 : F := ⟨5,0,-2,3,0,0⟩
private def p200 : Plan := ⟨[((1,9),f5),((2,9),f30),((2,8),f5),((2,7),f43),((4,7),f196),((5,7),f196)],7,f199⟩
private def d201 : Dual := (1,[(0,2),(4,1)])
private def v202 : List Dual := [d33,d28,d28,d201]
private def p203 : Plan := ⟨[((1,9),f5),((2,9),f43),((3,7),f5),((3,6),f194),((4,6),f42)],5,f42⟩
private def v204 : List Dual := [d20,d9,d33,d33,d9]
private def f205 : F := ⟨4,0,-1,2,0,0⟩
private def f206 : F := ⟨3,0,-1,2,0,0⟩
private def f207 : F := ⟨-4,0,1,-1,0,0⟩
private def p208 : Plan := ⟨[((1,9),f5),((2,9),f30),((2,8),f5),((2,7),f43),((3,7),f194),((4,7),f5),((5,6),f5)],6,f207⟩
private def v209 : List Dual := [d10,d12,d12,d20,d184]
private def f210 : F := ⟨-5,0,1,-1,0,0⟩
private def p211 : Plan := ⟨[((1,9),f5),((2,9),f30),((2,8),f5),((2,7),f43),((3,7),f194),((4,6),f5),((5,6),f5)],6,f210⟩
private def d212 : Dual := (1,[(0,1),(6,1)])
private def v213 : List Dual := [d10,d12,d212,d28,d20]
private def d214 : Dual := (1,[(14,1)])
private def f215 : F := ⟨-4,0,1,-2,0,0⟩
private def p216 : Plan := ⟨[((1,9),f5),((2,9),f30),((2,8),f5),((2,7),f43),((3,7),f42),((3,6),f215),((4,6),f5),((5,6),f5)],6,f0⟩
private def v217 : List Dual := [d65,d20,d65]
private def t15 : Tree := (.cut f195 (.step p197 v198 (.step p200 v202 (.endAt d12))) (.step p203 v204 (.cut f205 (.cut f206 (.step p208 v209 (.endAt d65)) (.step p211 v213 (.endAt d214))) (.step p216 v217 (.endAt d214)))))
private def r218 : List F := [f194,f196,f192,f0,f40,f35]
private def f219 : F := ⟨2,0,0,1,0,0⟩
private def r220 : List F := [f16,f5,f43,f196,f42,f42,f76,f5,f16,f219]
private theorem s15 : Safe r218 r220 r46 2 := checks_sound t15 (by decide +kernel)
private def p221 : Plan := ⟨[((1,9),f5),((2,9),f43),((4,7),f5),((4,6),f30)],5,f42⟩
private def v222 : List Dual := [d9,d28,d20,d52,d37,d9,d12]
private def p223 : Plan := ⟨[((1,9),f5),((2,9),f30),((2,8),f5),((2,7),f5),((3,7),f5),((6,7),f5)],7,f0⟩
private def v224 : List Dual := [d9,d9]
private def t16 : Tree := (.step p221 v222 (.step p223 v224 (.endAt d65)))
private def f225 : F := ⟨2,0,-1,1,0,0⟩
private def r226 : List F := [f225,f196,f192,f0,f40,f35]
private theorem s16 : Safe r226 r220 r46 2 := checks_sound t16 (by decide +kernel)
private def r227 : List F := [f196,f192,f0,f40,f35]
private theorem s17 : Safe r227 r220 r46 2 := safeCut f194 s15 s16
private def p228 : Plan := ⟨[((0,9),f5),((2,9),f5),((3,8),f42),((3,6),f76)],6,f42⟩
private def v229 : List Dual := [d20,d12,d28]
private theorem s18 : Safe r227 r44 r46 3 := safeMove p228 v229 (by decide +kernel) s17
private def r230 : List F := [f192,f0,f40,f35]
private theorem s19 : Safe r230 r44 r46 3 := safeCut f175 s14 s18
private def r231 : List F := [f0,f40,f35]
private theorem s20 : Safe r231 r44 r46 3 := safeCut f1 s13 s19
private def p232 : Plan := ⟨[((0,8),f5),((3,6),f6),((4,5),f30)],5,f43⟩
private def v233 : List Dual := [d12,d20,d28,d28]
private def f234 : F := ⟨0,1,0,0,0,0⟩
private def r235 : List F := [f5,f234,f16,f6,f30,f219,f6,f16,f45,f16]
private theorem s21 : Safe r231 r235 r46 4 := safeMove p232 v233 (by decide +kernel) s20
private def p236 : Plan := ⟨[((2,9),f43),((3,8),f35)],6,f6⟩
private def v237 : List Dual := [d28,d20,d28,d12]
private def p238 : Plan := ⟨[((2,9),f5),((3,9),f5),((4,7),f6)],7,f79⟩
private def v239 : List Dual := [d33,d20,d28,d20,d28,d20]
private def f240 : F := ⟨1,0,1,0,0,0⟩
private def p241 : Plan := ⟨[((2,7),f5),((3,6),f240)],6,f16⟩
private def v242 : List Dual := [d20,d28]
private def d243 : Dual := (1,[(11,1)])
private def t22 : Tree := (.step p236 v237 (.step p238 v239 (.step p241 v242 (.endAt d243))))
private def f244 : F := ⟨0,0,0,-1,0,0⟩
private def r245 : List F := [f79,f114,f244,f40,f35]
private def r246 : List F := [f16,f16,f43,f35,f16,f16,f6,f16,f5,f219]
private theorem s22 : Safe r245 r246 r46 3 := checks_sound t22 (by decide +kernel)
private def p247 : Plan := ⟨[((2,9),f43),((3,8),f5),((3,6),f114)],6,f43⟩
private def v248 : List Dual := [d20,d12]
private def p249 : Plan := ⟨[((2,9),f43),((3,7),f114),((4,7),f5),((5,6),f5)],6,f139⟩
private def v250 : List Dual := [d12,d12,d20,d12]
private def p251 : Plan := ⟨[((0,8),f5),((2,7),f5),((3,7),f5),((3,6),f5),((4,5),f114)],5,f16⟩
private def v252 : List Dual := [d12,d12,d20]
private def p253 : Plan := ⟨[((2,9),f43),((3,7),f114),((4,6),f5),((5,6),f5)],6,f134⟩
private def v254 : List Dual := [d12,d20,d28,d20]
private def p255 : Plan := ⟨[((0,8),f5),((2,7),f43),((3,7),f5),((4,5),f114)],5,f16⟩
private def v256 : List Dual := [d12,d20,d28]
private def p257 : Plan := ⟨[((2,9),f43),((3,7),f43),((3,6),f134),((4,6),f5),((5,6),f5)],6,f16⟩
private def p258 : Plan := ⟨[((0,8),f5),((2,7),f43),((3,7),f5),((3,6),f134),((4,5),f43)],5,f16⟩
private def d259 : Dual := (1,[(16,1)])
private def t23 : Tree := (.step p247 v248 (.cut f130 (.cut f143 (.step p249 v250 (.step p251 v252 (.endAt d39))) (.step p253 v254 (.step p255 v256 (.endAt d39)))) (.step p257 v155 (.step p258 v155 (.endAt d259)))))
private def r260 : List F := [f139,f114,f244,f40,f35]
private theorem s23 : Safe r260 r246 r46 3 := checks_sound t23 (by decide +kernel)
private def r261 : List F := [f114,f244,f40,f35]
private theorem s24 : Safe r261 r246 r46 3 := safeCut f79 s22 s23
private def p262 : Plan := ⟨[((2,9),f43),((6,8),f6)],8,f80⟩
private def v263 : List Dual := [d9,d20,d9,d20,d28]
private def p264 : Plan := ⟨[((1,7),f5),((2,7),f6),((3,7),f5)],7,f16⟩
private def v265 : List Dual := [d9,d20,d9]
private def p266 : Plan := ⟨[((3,6),f5),((4,5),f240)],5,f16⟩
private def v267 : List Dual := []
private def t25 : Tree := (.step p262 v263 (.step p264 v265 (.step p266 v267 (.endAt d39))))
private def r268 : List F := [f80,f244,f40,f35]
private theorem s25 : Safe r268 r246 r46 3 := checks_sound t25 (by decide +kernel)
private def r269 : List F := [f244,f40,f35]
private theorem s26 : Safe r269 r246 r46 3 := safeCut f114 s24 s25
private def p270 : Plan := ⟨[((0,8),f5),((3,6),f6)],5,f219⟩
private def v271 : List Dual := [d12,d28,d20,d28]
private theorem s27 : Safe r269 r235 r46 4 := safeMove p270 v271 (by decide +kernel) s26
private def r272 : List F := [f40,f35]
theorem closed : Safe r272 r235 r46 4 := safeCut f0 s21 s27
end FiveCert.Chamber.Replay.Gap15Run02Part3

namespace FiveCert.Chamber.Replay.Gap15Run02
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,1,0,0,0,0⟩
private def f1 : F := ⟨-1,0,0,1,0,0⟩
private def f2 : F := ⟨-2,0,0,1,0,0⟩
private def f3 : F := ⟨-1,0,1,0,0,0⟩
private def r4 : List F := [f1,f0,f3]
private def f5 : F := ⟨1,0,0,0,0,0⟩
private def f6 : F := ⟨1,1,0,0,0,0⟩
private def f7 : F := ⟨0,0,1,0,0,0⟩
private def f8 : F := ⟨0,0,0,0,0,0⟩
private def f9 : F := ⟨0,1,0,0,0,0⟩
private def f10 : F := ⟨1,0,0,1,0,0⟩
private def f11 : F := ⟨2,0,0,0,0,0⟩
private def r12 : List F := [f5,f1,f6,f7,f8,f8,f7,f9,f10,f11]
private def r13 : List F := [f8,f8,f10,f7,f6,f6,f7,f10,f8,f8]
private theorem s0 : Safe r4 r12 r13 3 := safeCut f2 FiveCert.Chamber.Replay.Gap15Run02Part0.closed FiveCert.Chamber.Replay.Gap15Run02Part1.closed
private def f14 : F := ⟨0,0,0,1,0,0⟩
private def p15 : Plan := ⟨[((0,8),f5),((1,8),f9),((3,6),f7),((4,5),f14)],5,f11⟩
private def d16 : Dual := (1,[(1,1)])
private def d17 : Dual := (1,[(2,1)])
private def d18 : Dual := (1,[(0,1)])
private def v19 : List Dual := [d16,d17,d18]
private def f20 : F := ⟨2,0,0,1,0,0⟩
private def r21 : List F := [f5,f9,f8,f7,f14,f20,f7,f8,f6,f8]
private theorem s1 : Safe r4 r21 r13 4 := safeMove p15 v19 (by decide +kernel) s0
private def r22 : List F := [f0,f3]
private theorem s2 : Safe r22 r21 r13 4 := safeCut f1 s1 FiveCert.Chamber.Replay.Gap15Run02Part2.closed
private def r23 : List F := [f3]
theorem closed : Safe r23 r21 r13 4 := safeCut f0 s2 FiveCert.Chamber.Replay.Gap15Run02Part3.closed
end FiveCert.Chamber.Replay.Gap15Run02

namespace FiveCert.Chamber.Replay.Gap15Run07
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,1,0,0,0,0⟩
private def f1 : F := ⟨-1,0,1,0,0,0⟩
private def f2 : F := ⟨-1,0,0,1,0,0⟩
private def f3 : F := ⟨1,0,0,-1,0,0⟩
private def f4 : F := ⟨1,-1,0,1,0,0⟩
private def f5 : F := ⟨0,-1,0,1,0,0⟩
private def f6 : F := ⟨1,-1,-1,1,0,0⟩
private def f7 : F := ⟨1,0,0,0,0,0⟩
private def f8 : F := ⟨0,0,0,1,0,0⟩
private def f9 : F := ⟨1,1,0,0,0,0⟩
private def f10 : F := ⟨0,0,1,0,0,0⟩
private def p11 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f9),((3,8),f10),((4,7),f7),((5,6),f7)],6,f1⟩
private def d12 : Dual := (1,[(4,1)])
private def d13 : Dual := (1,[(5,1)])
private def d14 : Dual := (1,[(6,1)])
private def d15 : Dual := (1,[(1,1),(3,1)])
private def d16 : Dual := (1,[(0,1)])
private def d17 : Dual := (1,[(3,1),(5,1),(6,1)])
private def d18 : Dual := (1,[(3,1)])
private def v19 : List Dual := [d12,d13,d13,d14,d15,d16,d17,d18,d12]
private def f20 : F := ⟨1,0,0,1,0,0⟩
private def f21 : F := ⟨2,1,0,0,0,0⟩
private def f22 : F := ⟨0,0,0,0,0,0⟩
private def p23 : Plan := ⟨[((0,9),f7),((1,8),f20),((3,6),f21),((4,5),f10)],5,f22⟩
private def d24 : Dual := (1,[(0,1),(3,1),(6,1)])
private def v25 : List Dual := [d13,d13,d24]
private def p26 : Plan := ⟨[((0,9),f7),((1,8),f10),((2,7),f20),((3,6),f21)],6,f22⟩
private def v27 : List Dual := [d13]
private def f28 : F := ⟨1,0,-1,1,0,0⟩
private def f29 : F := ⟨-1,1,1,-1,0,0⟩
private def f30 : F := ⟨-2,0,1,0,0,0⟩
private def p31 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f9),((3,8),f4),((3,7),f29),((4,6),f7),((5,6),f7)],6,f30⟩
private def d32 : Dual := (1,[(2,1)])
private def d33 : Dual := (1,[(1,1)])
private def d34 : Dual := (1,[(1,1),(2,1)])
private def d35 : Dual := (1,[(1,1),(2,1),(4,1)])
private def v36 : List Dual := [d13,d32,d33,d34,d16,d35,d12,d13]
private def p37 : Plan := ⟨[((0,9),f7),((1,8),f20),((2,7),f7),((3,6),f9),((4,5),f10)],5,f22⟩
private def d38 : Dual := (1,[(0,1),(4,1)])
private def v39 : List Dual := [d14,d34,d38]
private def p40 : Plan := ⟨[((0,9),f7),((1,8),f10),((2,7),f20),((3,6),f9),((4,5),f7)],5,f22⟩
private def v41 : List Dual := [d14]
private def f42 : F := ⟨0,1,0,0,0,0⟩
private def f43 : F := ⟨-1,0,1,-1,0,0⟩
private def p44 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f9),((3,8),f4),((3,7),f42),((3,6),f43),((4,6),f7),((5,6),f7)],6,f2⟩
private def d45 : Dual := (1,[(7,1)])
private def v46 : List Dual := [d13,d32,d45,d16,d13,d12,d13]
private def f47 : F := ⟨0,1,1,-1,0,0⟩
private def p48 : Plan := ⟨[((0,9),f7),((1,8),f20),((2,7),f7),((3,6),f47),((4,5),f20)],5,f22⟩
private def d49 : Dual := (1,[(4,1),(6,1),(7,1)])
private def v50 : List Dual := [d49,d13,d12]
private def p51 : Plan := ⟨[((0,9),f7),((1,8),f20),((2,7),f20),((3,6),f47),((4,5),f7)],5,f22⟩
private def v52 : List Dual := [d49]
private def t0 : Tree := (.cut f6 (.step p11 v19 (.step p23 v25 (.step p26 v27 (.endAt d16)))) (.cut f28 (.step p31 v36 (.step p37 v39 (.step p40 v41 (.endAt d16)))) (.step p44 v46 (.step p48 v50 (.step p51 v52 (.endAt d16))))))
private def r53 : List F := [f5,f4,f3,f2,f1,f0]
private def f54 : F := ⟨2,0,0,1,0,0⟩
private def f55 : F := ⟨2,0,0,0,0,0⟩
private def r56 : List F := [f7,f8,f9,f10,f7,f7,f10,f42,f54,f55]
private def f57 : F := ⟨2,0,1,0,0,0⟩
private def r58 : List F := [f22,f22,f20,f57,f9,f21,f10,f54,f22,f22]
private theorem s0 : Safe r53 r56 r58 3 := checks_sound t0 (by decide +kernel)
private def f59 : F := ⟨0,1,-1,0,0,0⟩
private def f60 : F := ⟨-1,1,-1,0,0,0⟩
private def p61 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f9),((3,7),f10),((4,7),f7),((5,6),f7)],6,f1⟩
private def d62 : Dual := (1,[(3,1),(4,1),(6,1)])
private def v63 : List Dual := [d13,d14,d14,d16,d62,d18,d32,d12,d13]
private def d64 : Dual := (1,[(0,1),(3,1),(4,1)])
private def v65 : List Dual := [d14,d14,d64]
private def p66 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f9),((3,7),f10),((4,6),f7),((5,6),f7)],6,f30⟩
private def d67 : Dual := (1,[(0,1),(2,1),(5,1)])
private def v68 : List Dual := [d13,d14,d67,d33,d16,d18,d32,d12,d13]
private def d69 : Dual := (1,[(1,1),(3,1),(4,1)])
private def v70 : List Dual := [d14,d67,d69]
private def f71 : F := ⟨0,-1,1,0,0,0⟩
private def f72 : F := ⟨-2,1,0,0,0,0⟩
private def p73 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f9),((3,7),f42),((3,6),f71),((4,6),f7),((5,6),f7)],6,f72⟩
private def d74 : Dual := (1,[(1,1),(4,1)])
private def v75 : List Dual := [d12,d14,d16,d74,d32,d33,d18,d12]
private def f76 : F := ⟨1,0,1,0,0,0⟩
private def p77 : Plan := ⟨[((0,9),f7),((1,8),f20),((2,7),f7),((3,6),f76),((4,5),f42)],5,f22⟩
private def d78 : Dual := (1,[(2,1),(3,1)])
private def v79 : List Dual := [d14,d74,d78]
private def p80 : Plan := ⟨[((0,9),f7),((1,8),f42),((2,7),f20),((3,6),f76),((4,5),f7)],5,f22⟩
private def t1 : Tree := (.cut f59 (.cut f60 (.step p61 v63 (.step p23 v65 (.step p26 v41 (.endAt d16)))) (.step p66 v68 (.step p37 v70 (.step p40 v41 (.endAt d16))))) (.step p73 v75 (.step p77 v79 (.step p80 v41 (.endAt d16)))))
private def f81 : F := ⟨-1,1,0,-1,0,0⟩
private def r82 : List F := [f81,f4,f3,f2,f1,f0]
private theorem s1 : Safe r82 r56 r58 3 := checks_sound t1 (by decide +kernel)
private def r83 : List F := [f4,f3,f2,f1,f0]
private theorem s2 : Safe r83 r56 r58 3 := safeCut f5 s0 s1
private def f84 : F := ⟨0,0,-1,1,0,0⟩
private def p85 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f54),((2,7),f81),((3,7),f10),((4,7),f7),((5,6),f7)],6,f1⟩
private def d86 : Dual := (1,[(3,1),(5,1)])
private def v87 : List Dual := [d12,d32,d13,d13,d16,d86,d18,d12]
private def f88 : F := ⟨3,0,0,1,0,0⟩
private def p89 : Plan := ⟨[((0,9),f7),((1,8),f20),((3,6),f88),((4,5),f29)],5,f22⟩
private def d90 : Dual := (2,[(2,1),(3,1),(5,2),(6,1)])
private def d91 : Dual := (1,[(0,1),(3,1)])
private def v92 : List Dual := [d90,d13,d91]
private def p93 : Plan := ⟨[((0,9),f7),((1,8),f29),((2,7),f20),((3,6),f88)],6,f22⟩
private def v94 : List Dual := [d90]
private def p95 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f54),((2,7),f81),((3,7),f10),((4,6),f7),((5,6),f7)],6,f30⟩
private def v96 : List Dual := [d12,d32,d13,d38,d33,d16,d18,d12]
private def p97 : Plan := ⟨[((0,9),f7),((1,8),f20),((2,7),f7),((3,6),f54),((4,5),f29)],5,f22⟩
private def v98 : List Dual := [d90,d38,d15]
private def p99 : Plan := ⟨[((0,9),f7),((1,8),f29),((2,7),f20),((3,6),f54),((4,5),f7)],5,f22⟩
private def p100 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f54),((2,7),f81),((3,7),f20),((3,6),f43),((4,6),f7),((5,6),f7)],6,f2⟩
private def v101 : List Dual := [d18,d33,d16,d18,d32,d18]
private def v102 : List Dual := [d13,d18,d32]
private def t3 : Tree := (.cut f28 (.cut f84 (.step p85 v87 (.step p89 v92 (.step p93 v94 (.endAt d16)))) (.step p95 v96 (.step p97 v98 (.step p99 v94 (.endAt d16))))) (.step p100 v101 (.step p77 v102 (.step p80 v27 (.endAt d16)))))
private def f103 : F := ⟨-2,1,0,-1,0,0⟩
private def r104 : List F := [f103,f3,f2,f1,f0]
private theorem s3 : Safe r104 r56 r58 3 := checks_sound t3 (by decide +kernel)
private def r105 : List F := [f3,f2,f1,f0]
private theorem s4 : Safe r105 r56 r58 3 := safeCut f4 s2 s3
private def f106 : F := ⟨2,-1,0,0,0,0⟩
private def f107 : F := ⟨1,-1,0,0,0,0⟩
private def f108 : F := ⟨2,-1,-1,0,0,0⟩
private def p109 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f9),((3,8),f10),((4,7),f7),((5,6),f7)],6,f1⟩
private def d110 : Dual := (1,[(5,1),(6,1)])
private def v111 : List Dual := [d18,d13,d13,d14,d33,d16,d110]
private def p112 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f2),((3,6),f21),((4,5),f10)],5,f22⟩
private def d113 : Dual := (1,[(0,1),(6,1)])
private def v114 : List Dual := [d18,d13,d13,d113]
private def p115 : Plan := ⟨[((0,9),f7),((1,8),f10),((2,7),f55),((3,6),f21),((4,5),f2)],5,f22⟩
private def v116 : List Dual := [d13,d18]
private def f117 : F := ⟨2,0,-1,0,0,0⟩
private def f118 : F := ⟨-2,1,1,0,0,0⟩
private def p119 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f9),((3,8),f106),((3,7),f118),((4,6),f7),((5,6),f7)],6,f30⟩
private def v120 : List Dual := [d12,d32,d33,d34,d16,d34]
private def p121 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f8),((3,6),f9),((4,5),f10)],5,f22⟩
private def v122 : List Dual := [d13,d14,d34,d16]
private def p123 : Plan := ⟨[((0,9),f7),((1,8),f10),((2,7),f55),((3,6),f9),((4,5),f8)],5,f22⟩
private def v124 : List Dual := [d14,d13]
private def p125 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f9),((3,8),f106),((3,7),f42),((3,6),f30),((4,6),f7),((5,6),f7)],6,f22⟩
private def v126 : List Dual := [d12,d32,d45,d16]
private def f127 : F := ⟨-1,1,1,0,0,0⟩
private def p128 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f8),((3,6),f127),((4,5),f55)],5,f22⟩
private def d129 : Dual := (1,[(6,1),(7,1)])
private def v130 : List Dual := [d13,d129]
private def p131 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f55),((3,6),f127),((4,5),f8)],5,f22⟩
private def v132 : List Dual := [d129,d13]
private def t5 : Tree := (.cut f108 (.step p109 v111 (.step p112 v114 (.step p115 v116 (.endAt d16)))) (.cut f117 (.step p119 v120 (.step p121 v122 (.step p123 v124 (.endAt d16)))) (.step p125 v126 (.step p128 v130 (.step p131 v132 (.endAt d16))))))
private def f133 : F := ⟨-2,0,0,1,0,0⟩
private def r134 : List F := [f107,f106,f133,f2,f1,f0]
private theorem s5 : Safe r134 r56 r58 3 := checks_sound t5 (by decide +kernel)
private def p135 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f9),((3,7),f10),((4,7),f7),((5,6),f7)],6,f1⟩
private def d136 : Dual := (1,[(3,1),(6,1)])
private def v137 : List Dual := [d12,d14,d14,d16,d136,d18,d32]
private def v138 : List Dual := [d12,d14,d14,d91]
private def v139 : List Dual := [d14,d12]
private def p140 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f9),((3,7),f10),((4,6),f7),((5,6),f7)],6,f30⟩
private def d141 : Dual := (1,[(0,1),(2,1)])
private def v142 : List Dual := [d12,d14,d141,d33,d16,d18,d32]
private def v143 : List Dual := [d13,d14,d141,d15]
private def p144 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f9),((3,7),f42),((3,6),f71),((4,6),f7),((5,6),f7)],6,f72⟩
private def v145 : List Dual := [d18,d14,d16,d33,d32,d33]
private def p146 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f8),((3,6),f76),((4,5),f42)],5,f22⟩
private def v147 : List Dual := [d12,d14,d33,d32]
private def p148 : Plan := ⟨[((0,9),f7),((1,8),f42),((2,7),f55),((3,6),f76),((4,5),f8)],5,f22⟩
private def t6 : Tree := (.cut f59 (.cut f60 (.step p135 v137 (.step p112 v138 (.step p115 v139 (.endAt d16)))) (.step p140 v142 (.step p121 v143 (.step p123 v124 (.endAt d16))))) (.step p144 v145 (.step p146 v147 (.step p148 v139 (.endAt d16)))))
private def r149 : List F := [f72,f106,f133,f2,f1,f0]
private theorem s6 : Safe r149 r56 r58 3 := checks_sound t6 (by decide +kernel)
private def r150 : List F := [f106,f133,f2,f1,f0]
private theorem s7 : Safe r150 r56 r58 3 := safeCut f107 s5 s6
private def f151 : F := ⟨1,0,-1,0,0,0⟩
private def f152 : F := ⟨3,0,0,0,0,0⟩
private def p153 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f152),((2,7),f72),((3,7),f10),((4,7),f7),((5,6),f7)],6,f1⟩
private def v154 : List Dual := [d18,d32,d13,d13,d16,d13]
private def f155 : F := ⟨4,0,0,0,0,0⟩
private def p156 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f2),((3,6),f155),((4,5),f118)],5,f22⟩
private def d157 : Dual := (2,[(2,1),(5,2),(6,1)])
private def v158 : List Dual := [d18,d157,d13,d16]
private def p159 : Plan := ⟨[((0,9),f7),((1,8),f118),((2,7),f55),((3,6),f155),((4,5),f2)],5,f22⟩
private def v160 : List Dual := [d157,d18]
private def p161 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f152),((2,7),f72),((3,7),f10),((4,6),f7),((5,6),f7)],6,f30⟩
private def v162 : List Dual := [d18,d32,d13,d16,d33,d16]
private def p163 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f8),((3,6),f152),((4,5),f118)],5,f22⟩
private def v164 : List Dual := [d12,d157,d16,d33]
private def p165 : Plan := ⟨[((0,9),f7),((1,8),f118),((2,7),f55),((3,6),f152),((4,5),f8)],5,f22⟩
private def v166 : List Dual := [d157,d12]
private def p167 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f152),((2,7),f72),((3,7),f55),((3,6),f30),((4,6),f7),((5,6),f7)],6,f22⟩
private def v168 : List Dual := [d32,d33,d16]
private def v169 : List Dual := [d18,d13]
private def t8 : Tree := (.cut f117 (.cut f151 (.step p153 v154 (.step p156 v158 (.step p159 v160 (.endAt d16)))) (.step p161 v162 (.step p163 v164 (.step p165 v166 (.endAt d16))))) (.step p167 v168 (.step p146 v169 (.step p148 v116 (.endAt d16)))))
private def f170 : F := ⟨-3,1,0,0,0,0⟩
private def r171 : List F := [f170,f133,f2,f1,f0]
private theorem s8 : Safe r171 r56 r58 3 := checks_sound t8 (by decide +kernel)
private def r172 : List F := [f133,f2,f1,f0]
private theorem s9 : Safe r172 r56 r58 3 := safeCut f106 s7 s8
private def r173 : List F := [f2,f1,f0]
private theorem s10 : Safe r173 r56 r58 3 := safeCut f3 s4 s9
private def f174 : F := ⟨2,-1,0,1,0,0⟩
private def f175 : F := ⟨2,-1,-1,1,0,0⟩
private def p176 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f42),((3,8),f10),((4,7),f7),((5,6),f7)],6,f1⟩
private def d177 : Dual := (1,[(3,1),(4,1),(5,1)])
private def v178 : List Dual := [d13,d12,d12,d18,d13,d15,d16,d177]
private def p179 : Plan := ⟨[((0,9),f7),((1,8),f7),((2,7),f7),((3,6),f9),((4,5),f10)],5,f22⟩
private def d180 : Dual := (1,[(0,1),(3,1),(5,1)])
private def v181 : List Dual := [d12,d12,d180]
private def p182 : Plan := ⟨[((0,9),f7),((1,8),f10),((2,7),f7),((3,6),f9),((4,5),f7)],5,f22⟩
private def v183 : List Dual := [d12]
private def f184 : F := ⟨2,0,-1,1,0,0⟩
private def f185 : F := ⟨-2,1,1,-1,0,0⟩
private def p186 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f42),((3,8),f174),((3,7),f185),((4,6),f7),((5,6),f7)],6,f30⟩
private def v187 : List Dual := [d14,d32,d33,d34,d12,d16,d35]
private def p188 : Plan := ⟨[((0,9),f7),((1,8),f7),((2,7),f55),((3,6),f42),((4,5),f10)],5,f22⟩
private def v189 : List Dual := [d14,d13,d34,d38]
private def p190 : Plan := ⟨[((0,9),f7),((1,8),f10),((2,7),f7),((3,6),f42),((4,5),f55)],5,f22⟩
private def v191 : List Dual := [d13,d14]
private def f192 : F := ⟨-2,0,1,-1,0,0⟩
private def p193 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f42),((3,8),f174),((3,7),f42),((3,6),f192),((4,6),f7),((5,6),f7)],6,f8⟩
private def v194 : List Dual := [d14,d32,d14,d16,d12]
private def p195 : Plan := ⟨[((0,9),f7),((1,8),f7),((2,7),f55),((3,6),f185),((4,5),f54)],5,f22⟩
private def v196 : List Dual := [d33,d12]
private def p197 : Plan := ⟨[((0,9),f7),((1,8),f54),((2,7),f7),((3,6),f185),((4,5),f55)],5,f22⟩
private def v198 : List Dual := [d33]
private def t11 : Tree := (.cut f175 (.step p176 v178 (.step p179 v181 (.step p182 v183 (.endAt d16)))) (.cut f184 (.step p186 v187 (.step p188 v189 (.step p190 v191 (.endAt d16)))) (.step p193 v194 (.step p195 v196 (.step p197 v198 (.endAt d16))))))
private def f199 : F := ⟨0,0,0,-1,0,0⟩
private def r200 : List F := [f4,f174,f199,f1,f0]
private theorem s11 : Safe r200 r56 r58 3 := checks_sound t11 (by decide +kernel)
private def p201 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f42),((3,7),f10),((4,7),f7),((5,6),f7)],6,f1⟩
private def v202 : List Dual := [d14,d13,d13,d12,d16,d177,d18,d32]
private def v203 : List Dual := [d13,d13,d64]
private def p204 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f42),((3,7),f10),((4,6),f7),((5,6),f7)],6,f30⟩
private def v205 : List Dual := [d14,d13,d141,d12,d33,d16,d18,d32]
private def v206 : List Dual := [d14,d13,d141,d69]
private def p207 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f42),((3,7),f42),((3,6),f71),((4,6),f7),((5,6),f7)],6,f72⟩
private def v208 : List Dual := [d13,d13,d16,d33,d18,d32,d33]
private def p209 : Plan := ⟨[((0,9),f7),((1,8),f7),((2,7),f55),((3,6),f10),((4,5),f42)],5,f22⟩
private def v210 : List Dual := [d12,d13,d33,d78]
private def p211 : Plan := ⟨[((0,9),f7),((1,8),f42),((2,7),f7),((3,6),f10),((4,5),f55)],5,f22⟩
private def v212 : List Dual := [d13,d12]
private def t12 : Tree := (.cut f59 (.cut f60 (.step p201 v202 (.step p179 v203 (.step p182 v27 (.endAt d16)))) (.step p204 v205 (.step p188 v206 (.step p190 v191 (.endAt d16))))) (.step p207 v208 (.step p209 v210 (.step p211 v212 (.endAt d16)))))
private def r213 : List F := [f103,f174,f199,f1,f0]
private theorem s12 : Safe r213 r56 r58 3 := checks_sound t12 (by decide +kernel)
private def r214 : List F := [f174,f199,f1,f0]
private theorem s13 : Safe r214 r56 r58 3 := safeCut f4 s11 s12
private def p215 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f54),((2,7),f103),((3,7),f10),((4,7),f7),((5,6),f7)],6,f1⟩
private def d216 : Dual := (1,[(3,1),(4,1)])
private def v217 : List Dual := [d32,d12,d12,d18,d16,d216]
private def p218 : Plan := ⟨[((0,9),f7),((1,8),f7),((2,7),f7),((3,6),f88),((4,5),f185)],5,f22⟩
private def d219 : Dual := (2,[(2,1),(3,1),(4,2),(5,1)])
private def v220 : List Dual := [d219,d12,d91]
private def p221 : Plan := ⟨[((0,9),f7),((1,8),f185),((2,7),f7),((3,6),f88),((4,5),f7)],5,f22⟩
private def v222 : List Dual := [d219]
private def p223 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f54),((2,7),f103),((3,7),f10),((4,6),f7),((5,6),f7)],6,f30⟩
private def v224 : List Dual := [d32,d12,d16,d18,d33,d16]
private def p225 : Plan := ⟨[((0,9),f7),((1,8),f7),((2,7),f55),((3,6),f54),((4,5),f185)],5,f22⟩
private def v226 : List Dual := [d219,d16,d15]
private def p227 : Plan := ⟨[((0,9),f7),((1,8),f185),((2,7),f7),((3,6),f54),((4,5),f55)],5,f22⟩
private def p228 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f54),((2,7),f103),((3,7),f54),((3,6),f192),((4,6),f7),((5,6),f7)],6,f8⟩
private def v229 : List Dual := [d33,d16,d32]
private def v230 : List Dual := [d18,d12,d32]
private def v231 : List Dual := [d12,d18]
private def t14 : Tree := (.cut f184 (.cut f28 (.step p215 v217 (.step p218 v220 (.step p221 v222 (.endAt d16)))) (.step p223 v224 (.step p225 v226 (.step p227 v222 (.endAt d16))))) (.step p228 v229 (.step p209 v230 (.step p211 v231 (.endAt d16)))))
private def f232 : F := ⟨-3,1,0,-1,0,0⟩
private def r233 : List F := [f232,f199,f1,f0]
private theorem s14 : Safe r233 r56 r58 3 := checks_sound t14 (by decide +kernel)
private def r234 : List F := [f199,f1,f0]
private theorem s15 : Safe r234 r56 r58 3 := safeCut f174 s13 s14
private def r235 : List F := [f1,f0]
private theorem s16 : Safe r235 r56 r58 3 := safeCut f2 s10 s15
private def p236 : Plan := ⟨[((0,8),f7),((1,8),f42),((2,7),f7),((3,6),f10),((4,5),f20)],5,f55⟩
private def v237 : List Dual := [d33,d16]
private def r238 : List F := [f7,f42,f7,f10,f20,f88,f10,f7,f9,f22]
private theorem s17 : Safe r235 r238 r58 4 := safeMove p236 v237 (by decide +kernel) s16
private def p239 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f9),((4,8),f7),((5,7),f7)],7,f0⟩
private def d240 : Dual := (1,[(2,1),(5,1)])
private def v241 : List Dual := [d18,d13,d16,d240,d32,d18]
private def p242 : Plan := ⟨[((1,9),f42),((1,8),f8),((1,7),f106),((3,6),f9),((4,5),f7)],5,f22⟩
private def v243 : List Dual := [d13,d18,d141,d13,d141]
private def p244 : Plan := ⟨[((0,8),f7),((2,8),f42),((2,7),f4),((3,6),f152)],6,f22⟩
private def v245 : List Dual := [d13,d16,d13,d141,d13,d141]
private def d246 : Dual := (1,[(12,1),(24,1),(25,1)])
private def p247 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f9),((4,7),f7),((5,7),f7)],7,f72⟩
private def v248 : List Dual := [d18,d91,d33,d16,d32,d18]
private def f249 : F := ⟨3,-1,0,0,0,0⟩
private def p250 : Plan := ⟨[((1,9),f0),((1,8),f8),((1,7),f249),((3,6),f21)],6,f22⟩
private def v251 : List Dual := [d91,d18,d34,d91,d34]
private def p252 : Plan := ⟨[((2,8),f0),((2,7),f8),((2,6),f249),((3,6),f155)],6,f72⟩
private def v253 : List Dual := [d91,d18,d34,d91,d91,d34]
private def d254 : Dual := (1,[(15,1),(23,1)])
private def t18 : Tree := (.cut f5 (.step p239 v241 (.step p242 v243 (.step p244 v245 (.endAt d246)))) (.step p247 v248 (.step p250 v251 (.step p252 v253 (.endAt d254)))))
private def f255 : F := ⟨0,0,-1,0,0,0⟩
private def r256 : List F := [f4,f3,f2,f255,f0]
private def r257 : List F := [f7,f8,f9,f22,f7,f7,f22,f42,f54,f55]
private theorem s18 : Safe r256 r257 r58 3 := checks_sound t18 (by decide +kernel)
private def p258 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f54),((2,7),f81),((4,7),f7),((5,7),f7)],7,f2⟩
private def v259 : List Dual := [d32,d16,d32,d33,d32]
private def f260 : F := ⟨2,0,0,-1,0,0⟩
private def p261 : Plan := ⟨[((1,9),f8),((1,8),f8),((1,7),f260),((3,6),f88),((4,5),f81)],5,f22⟩
private def v262 : List Dual := [d32,d32,d33,d16,d32,d33]
private def f263 : F := ⟨-4,1,0,0,0,0⟩
private def f264 : F := ⟨5,0,0,0,0,0⟩
private def p265 : Plan := ⟨[((0,8),f7),((1,8),f170),((2,8),f7),((2,7),f8),((3,6),f264)],6,f22⟩
private def v266 : List Dual := [d16,d18]
private def d267 : Dual := (1,[(14,1),(20,1),(22,1)])
private def f268 : F := ⟨3,-1,0,1,0,0⟩
private def p269 : Plan := ⟨[((0,8),f7),((2,8),f72),((2,7),f268),((3,6),f264)],6,f22⟩
private def v270 : List Dual := [d15,d91,d15,d16,d15,d16]
private def d271 : Dual := (3,[(12,1),(14,1),(21,1),(24,1)])
private def t19 : Tree := (.step p258 v259 (.step p261 v262 (.cut f263 (.step p265 v266 (.endAt d267)) (.step p269 v270 (.endAt d271)))))
private def r272 : List F := [f103,f3,f2,f255,f0]
private theorem s19 : Safe r272 r257 r58 3 := checks_sound t19 (by decide +kernel)
private def r273 : List F := [f3,f2,f255,f0]
private theorem s20 : Safe r273 r257 r58 3 := safeCut f4 s18 s19
private def p274 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f9),((4,8),f7),((5,7),f7)],7,f0⟩
private def v275 : List Dual := [d32,d13,d16,d13]
private def p276 : Plan := ⟨[((1,9),f42),((1,8),f7),((1,7),f106),((2,7),f2),((3,6),f9),((4,5),f7)],5,f22⟩
private def v277 : List Dual := [d13,d16,d32,d13,d16]
private def p278 : Plan := ⟨[((0,8),f7),((2,8),f42),((2,7),f106),((3,6),f152),((4,5),f2)],5,f22⟩
private def v279 : List Dual := [d13,d16,d32,d13,d16,d13,d16]
private def d280 : Dual := (1,[(18,1)])
private def p281 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f9),((4,7),f7),((5,7),f7)],7,f72⟩
private def v282 : List Dual := [d32,d16,d33,d16]
private def p283 : Plan := ⟨[((1,9),f0),((1,8),f7),((1,7),f249),((2,7),f2),((3,6),f21)],6,f22⟩
private def v284 : List Dual := [d16,d33,d32,d16,d33]
private def p285 : Plan := ⟨[((2,8),f0),((2,7),f7),((2,6),f249),((3,6),f155),((4,5),f2)],5,f22⟩
private def v286 : List Dual := [d16,d33,d32,d16,d33,d16,d33]
private def t21 : Tree := (.cut f107 (.step p274 v275 (.step p276 v277 (.step p278 v279 (.endAt d280)))) (.step p281 v282 (.step p283 v284 (.step p285 v286 (.endAt d280)))))
private def r287 : List F := [f106,f133,f2,f255,f0]
private theorem s21 : Safe r287 r257 r58 3 := checks_sound t21 (by decide +kernel)
private def p288 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f152),((2,7),f72),((4,7),f7),((5,7),f7)],7,f22⟩
private def p289 : Plan := ⟨[((1,9),f7),((1,8),f7),((1,7),f7),((2,7),f2),((3,6),f155),((4,5),f72)],5,f22⟩
private def p290 : Plan := ⟨[((0,8),f7),((1,8),f170),((2,8),f7),((2,7),f7),((3,6),f264),((4,5),f2)],5,f22⟩
private def v291 : List Dual := [d16,d32]
private def f292 : F := ⟨4,-1,0,0,0,0⟩
private def p293 : Plan := ⟨[((0,8),f7),((2,8),f72),((2,7),f292),((3,6),f264),((4,5),f2)],5,f22⟩
private def v294 : List Dual := [d33,d16,d32,d33,d16,d33,d16]
private def t22 : Tree := (.step p288 v237 (.step p289 v237 (.cut f263 (.step p290 v291 (.endAt d280)) (.step p293 v294 (.endAt d280)))))
private def r295 : List F := [f170,f133,f2,f255,f0]
private theorem s22 : Safe r295 r257 r58 3 := checks_sound t22 (by decide +kernel)
private def r296 : List F := [f133,f2,f255,f0]
private theorem s23 : Safe r296 r257 r58 3 := safeCut f106 s21 s22
private def r297 : List F := [f2,f255,f0]
private theorem s24 : Safe r297 r257 r58 3 := safeCut f3 s20 s23
private def p298 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f42),((4,8),f7),((5,7),f7)],7,f0⟩
private def d299 : Dual := (1,[(2,1),(4,1)])
private def v300 : List Dual := [d12,d12,d32,d16,d299]
private def p301 : Plan := ⟨[((1,9),f42),((1,7),f106),((2,7),f7),((3,6),f42),((4,5),f7)],5,f22⟩
private def v302 : List Dual := [d12,d141,d12,d12,d141]
private def p303 : Plan := ⟨[((0,8),f7),((2,8),f7),((3,6),f55),((4,5),f7)],5,f22⟩
private def v304 : List Dual := [d12,d141,d12,d141]
private def p305 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f42),((4,7),f7),((5,7),f7)],7,f72⟩
private def v306 : List Dual := [d12,d16,d32,d33,d16]
private def p307 : Plan := ⟨[((1,9),f0),((1,7),f249),((2,7),f7),((3,6),f9)],6,f22⟩
private def v308 : List Dual := [d16,d34,d16,d34]
private def p309 : Plan := ⟨[((2,8),f0),((2,6),f249),((3,6),f152),((4,5),f7)],5,f22⟩
private def v310 : List Dual := [d16,d34,d16,d34,d16,d34]
private def t25 : Tree := (.cut f4 (.step p298 v300 (.step p301 v302 (.step p303 v304 (.endAt d280)))) (.step p305 v306 (.step p307 v308 (.step p309 v310 (.endAt d32)))))
private def r311 : List F := [f174,f199,f255,f0]
private theorem s25 : Safe r311 r257 r58 3 := checks_sound t25 (by decide +kernel)
private def p312 : Plan := ⟨[((0,9),f7),((2,9),f7),((2,8),f54),((2,7),f103),((4,7),f7),((5,7),f7)],7,f8⟩
private def v313 : List Dual := [d16,d33]
private def p314 : Plan := ⟨[((1,9),f20),((1,7),f3),((2,7),f7),((3,6),f88),((4,5),f103)],5,f22⟩
private def v315 : List Dual := [d33,d16,d33]
private def p316 : Plan := ⟨[((0,8),f7),((1,8),f170),((2,8),f7),((3,6),f155),((4,5),f7)],5,f22⟩
private def v317 : List Dual := [d16]
private def p318 : Plan := ⟨[((0,8),f7),((2,8),f7),((3,6),f155),((4,5),f7)],5,f22⟩
private def v319 : List Dual := [d33,d16,d33,d16]
private def t26 : Tree := (.step p312 v313 (.step p314 v315 (.cut f263 (.step p316 v317 (.endAt d280)) (.step p318 v319 (.endAt d280)))))
private def r320 : List F := [f232,f199,f255,f0]
private theorem s26 : Safe r320 r257 r58 3 := checks_sound t26 (by decide +kernel)
private def r321 : List F := [f199,f255,f0]
private theorem s27 : Safe r321 r257 r58 3 := safeCut f174 s25 s26
private def r322 : List F := [f255,f0]
private theorem s28 : Safe r322 r257 r58 3 := safeCut f2 s24 s27
private def p323 : Plan := ⟨[((0,8),f7),((1,8),f42),((2,7),f7),((4,5),f20)],5,f55⟩
private def v324 : List Dual := [d33,d16,d16]
private theorem s29 : Safe r322 r238 r58 4 := safeMove p323 v324 (by decide +kernel) s28
private def r325 : List F := [f0]
private theorem s30 : Safe r325 r238 r58 4 := safeCut f1 s17 s29
private def p326 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f7),((3,8),f10),((4,8),f7),((5,6),f7)],6,f1⟩
private def v327 : List Dual := [d18,d12,d12,d16,d299,d32,d18]
private def p328 : Plan := ⟨[((0,9),f7),((1,8),f20),((3,6),f7),((4,5),f76)],5,f22⟩
private def v329 : List Dual := [d12,d141]
private def p330 : Plan := ⟨[((0,9),f7),((1,8),f76),((2,7),f20),((3,6),f7)],6,f22⟩
private def v331 : List Dual := []
private def p332 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f7),((3,8),f10),((4,6),f7),((5,6),f7)],6,f30⟩
private def v333 : List Dual := [d18,d12,d91,d33,d16,d32,d18]
private def p334 : Plan := ⟨[((0,9),f7),((1,8),f20),((2,7),f7),((3,6),f7),((4,5),f10)],5,f22⟩
private def v335 : List Dual := [d12,d91,d34]
private def p336 : Plan := ⟨[((0,9),f7),((1,8),f10),((2,7),f20),((3,6),f7),((4,5),f7)],5,f22⟩
private def p337 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f7),((3,8),f20),((3,6),f43),((4,6),f7),((5,6),f7)],6,f2⟩
private def f338 : F := ⟨0,0,1,-1,0,0⟩
private def p339 : Plan := ⟨[((0,9),f7),((1,8),f20),((2,7),f7),((3,6),f338),((4,5),f20)],5,f22⟩
private def d340 : Dual := (2,[(0,1),(1,1),(3,1)])
private def v341 : List Dual := [d340,d32,d33]
private def p342 : Plan := ⟨[((0,9),f7),((1,8),f20),((2,7),f20),((3,6),f338),((4,5),f7)],5,f22⟩
private def v343 : List Dual := [d340]
private def t31 : Tree := (.cut f28 (.cut f84 (.step p326 v327 (.step p328 v329 (.step p330 v331 (.endAt d16)))) (.step p332 v333 (.step p334 v335 (.step p336 v183 (.endAt d16))))) (.step p337 v259 (.step p339 v341 (.step p342 v343 (.endAt d16)))))
private def f344 : F := ⟨0,-1,0,0,0,0⟩
private def r345 : List F := [f3,f2,f1,f344]
private def r346 : List F := [f7,f8,f7,f10,f7,f7,f10,f22,f54,f55]
private theorem s31 : Safe r345 r346 r58 3 := checks_sound t31 (by decide +kernel)
private def p347 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f7),((3,8),f10),((4,8),f7),((5,6),f7)],6,f1⟩
private def v348 : List Dual := [d32,d12,d12,d16,d12]
private def p349 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f2),((3,6),f7),((4,5),f76)],5,f22⟩
private def v350 : List Dual := [d32,d12,d16]
private def p351 : Plan := ⟨[((0,9),f7),((1,8),f76),((2,7),f55),((3,6),f7),((4,5),f2)],5,f22⟩
private def v352 : List Dual := [d32]
private def p353 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f7),((3,8),f10),((4,6),f7),((5,6),f7)],6,f30⟩
private def v354 : List Dual := [d32,d12,d16,d33,d16]
private def p355 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f8),((3,6),f7),((4,5),f10)],5,f22⟩
private def v356 : List Dual := [d18,d12,d16,d33]
private def p357 : Plan := ⟨[((0,9),f7),((1,8),f10),((2,7),f55),((3,6),f7),((4,5),f8)],5,f22⟩
private def p358 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f7),((3,8),f55),((3,6),f30),((4,6),f7),((5,6),f7)],6,f22⟩
private def p359 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f8),((3,6),f1),((4,5),f55)],5,f22⟩
private def d360 : Dual := (2,[(0,1),(3,1)])
private def v361 : List Dual := [d32,d360]
private def p362 : Plan := ⟨[((0,9),f7),((1,8),f55),((2,7),f55),((3,6),f1),((4,5),f8)],5,f22⟩
private def v363 : List Dual := [d360,d32]
private def t32 : Tree := (.cut f117 (.cut f151 (.step p347 v348 (.step p349 v350 (.step p351 v352 (.endAt d16)))) (.step p353 v354 (.step p355 v356 (.step p357 v231 (.endAt d16))))) (.step p358 v237 (.step p359 v361 (.step p362 v363 (.endAt d16)))))
private def r364 : List F := [f133,f2,f1,f344]
private theorem s32 : Safe r364 r346 r58 3 := checks_sound t32 (by decide +kernel)
private def r365 : List F := [f2,f1,f344]
private theorem s33 : Safe r365 r346 r58 3 := safeCut f3 s31 s32
private def p366 : Plan := ⟨[((0,9),f7),((2,9),f7),((3,8),f10),((4,8),f7),((5,6),f7)],6,f1⟩
private def v367 : List Dual := [d18,d18,d32,d16,d78]
private def p368 : Plan := ⟨[((0,9),f7),((1,8),f7),((2,7),f7),((4,5),f76)],5,f22⟩
private def v369 : List Dual := [d18,d141]
private def p370 : Plan := ⟨[((0,9),f7),((1,8),f76),((2,7),f7),((4,5),f7)],5,f22⟩
private def p371 : Plan := ⟨[((0,9),f7),((2,9),f7),((3,8),f10),((4,6),f7),((5,6),f7)],6,f30⟩
private def v372 : List Dual := [d18,d16,d32,d33,d16]
private def p373 : Plan := ⟨[((0,9),f7),((1,8),f7),((2,7),f55),((4,5),f10)],5,f22⟩
private def v374 : List Dual := [d18,d16,d34]
private def p375 : Plan := ⟨[((0,9),f7),((1,8),f10),((2,7),f7),((4,5),f55)],5,f22⟩
private def v376 : List Dual := [d18]
private def p377 : Plan := ⟨[((0,9),f7),((2,9),f7),((3,8),f54),((3,6),f192),((4,6),f7),((5,6),f7)],6,f8⟩
private def p378 : Plan := ⟨[((0,9),f7),((1,8),f7),((2,7),f55),((3,6),f192),((4,5),f54)],5,f22⟩
private def p379 : Plan := ⟨[((0,9),f7),((1,8),f54),((2,7),f7),((3,6),f192),((4,5),f55)],5,f22⟩
private def t34 : Tree := (.cut f184 (.cut f28 (.step p366 v367 (.step p368 v369 (.step p370 v331 (.endAt d16)))) (.step p371 v372 (.step p373 v374 (.step p375 v376 (.endAt d16))))) (.step p377 v313 (.step p378 v313 (.step p379 v317 (.endAt d16)))))
private def r380 : List F := [f199,f1,f344]
private theorem s34 : Safe r380 r346 r58 3 := checks_sound t34 (by decide +kernel)
private def r381 : List F := [f1,f344]
private theorem s35 : Safe r381 r346 r58 3 := safeCut f2 s33 s34
private def p382 : Plan := ⟨[((0,8),f7),((2,7),f7),((3,6),f10),((4,5),f20)],5,f55⟩
private def v383 : List Dual := [d16,d33,d33]
private theorem s36 : Safe r381 r238 r58 4 := safeMove p382 v383 (by decide +kernel) s35
private def p384 : Plan := ⟨[((0,8),f7),((2,7),f7),((4,5),f20)],5,f55⟩
private def v385 : List Dual := [d33,d16,d16,d33]
private def p386 : Plan := ⟨[((0,9),f7),((1,9),f8),((2,8),f7),((4,8),f7),((5,8),f7)],8,f2⟩
private def v387 : List Dual := [d33,d33,d16,d33]
private def p388 : Plan := ⟨[((1,9),f8),((1,8),f7),((2,6),f7),((3,6),f7),((4,5),f7)],5,f22⟩
private def v389 : List Dual := [d33,d33,d16]
private def p390 : Plan := ⟨[((0,8),f7),((2,8),f8),((2,7),f260),((3,6),f7),((4,5),f7)],5,f22⟩
private def v391 : List Dual := [d33,d16,d33,d16,d33,d16]
private def p392 : Plan := ⟨[((0,9),f7),((1,9),f7),((1,8),f2),((2,8),f7),((4,8),f7),((5,8),f7)],8,f22⟩
private def p393 : Plan := ⟨[((1,9),f7),((1,8),f7),((2,7),f2),((2,6),f7),((3,6),f7),((4,5),f7)],5,f22⟩
private def p394 : Plan := ⟨[((0,8),f7),((2,8),f7),((2,7),f7),((3,6),f7),((4,5),f8)],5,f22⟩
private def p395 : Plan := ⟨[((0,9),f7),((2,9),f7),((4,8),f7),((5,8),f7)],8,f8⟩
private def p396 : Plan := ⟨[((1,9),f7),((2,7),f7),((2,6),f7),((4,5),f7)],5,f22⟩
private def p397 : Plan := ⟨[((0,8),f7),((2,8),f7),((4,5),f55)],5,f22⟩
private def d398 : Dual := (1,[(16,1)])
private def t37 : Tree := (.step p384 v385 (.cut f2 (.cut f3 (.step p386 v387 (.step p388 v389 (.step p390 v391 (.endAt d280)))) (.step p392 v317 (.step p393 v317 (.step p394 v198 (.endAt d280))))) (.step p395 v317 (.step p396 v317 (.step p397 v331 (.endAt d398))))))
private def r399 : List F := [f255,f344]
private theorem s37 : Safe r399 r238 r58 4 := checks_sound t37 (by decide +kernel)
private def r400 : List F := [f344]
private theorem s38 : Safe r400 r238 r58 4 := safeCut f1 s36 s37
private def r401 : List F := []
theorem closed : Safe r401 r238 r58 4 := safeCut f0 s30 s38
end FiveCert.Chamber.Replay.Gap15Run07

namespace FiveCert.Chamber.Replay.Gap15Run13
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨0,0,-1,0,0,0⟩
private def f1 : F := ⟨-1,1,0,0,0,0⟩
private def f2 : F := ⟨1,0,0,0,0,0⟩
private def f3 : F := ⟨0,1,0,0,0,0⟩
private def f4 : F := ⟨1,0,1,0,0,0⟩
private def p5 : Plan := ⟨[((0,9),f2),((1,8),f3),((2,8),f2),((5,7),f2)],5,f4⟩
private def d6 : Dual := (1,[(0,1)])
private def d7 : Dual := (1,[(1,1)])
private def v8 : List Dual := [d6,d7,d7]
private def f9 : F := ⟨2,0,0,0,0,0⟩
private def p10 : Plan := ⟨[((1,9),f9),((2,7),f3),((3,7),f2)],6,f2⟩
private def v11 : List Dual := [d6,d7]
private def p12 : Plan := ⟨[((1,9),f2),((2,8),f2),((3,8),f2),((4,5),f3)],5,f2⟩
private def v13 : List Dual := [d6]
private def f14 : F := ⟨-2,1,0,0,0,0⟩
private def p15 : Plan := ⟨[((0,9),f2),((1,8),f1),((2,8),f2),((3,8),f2),((4,6),f2)],5,f2⟩
private def d16 : Dual := (2,[(16,1)])
private def p17 : Plan := ⟨[((0,9),f2),((2,8),f2),((3,8),f2),((4,6),f2)],5,f2⟩
private def v18 : List Dual := [d7,d6,d7,d6]
private def p19 : Plan := ⟨[((0,9),f2),((2,8),f2),((5,7),f2)],5,f4⟩
private def v20 : List Dual := [d6,d7,d6,d7]
private def p21 : Plan := ⟨[((1,9),f9),((3,7),f2)],6,f2⟩
private def v22 : List Dual := [d7]
private def p23 : Plan := ⟨[((1,9),f2),((2,8),f2),((3,8),f2)],5,f2⟩
private def v24 : List Dual := []
private def p25 : Plan := ⟨[((2,9),f2),((3,8),f2),((4,6),f2)],4,f2⟩
private def d26 : Dual := (1,[(7,1)])
private def t0 : Tree := (.cut f1 (.step p5 v8 (.step p10 v11 (.step p12 v13 (.cut f14 (.step p15 v13 (.endAt d16)) (.step p17 v18 (.endAt d16)))))) (.step p19 v20 (.step p21 v22 (.step p23 v24 (.step p25 v24 (.endAt d26))))))
private def f27 : F := ⟨1,0,-1,0,0,0⟩
private def r28 : List F := [f0,f27]
private def f29 : F := ⟨0,0,0,0,0,0⟩
private def f30 : F := ⟨0,0,1,0,0,0⟩
private def f31 : F := ⟨2,0,1,0,0,0⟩
private def f32 : F := ⟨1,1,0,0,0,0⟩
private def r33 : List F := [f2,f3,f2,f29,f30,f31,f29,f2,f32,f27]
private def f34 : F := ⟨4,1,0,0,0,0⟩
private def r35 : List F := [f29,f29,f29,f29,f34,f32,f2,f29,f29,f4]
private theorem s0 : Safe r28 r33 r35 4 := checks_sound t0 (by decide +kernel)
private def f36 : F := ⟨1,-1,1,0,0,0⟩
private def f37 : F := ⟨0,-1,1,0,0,0⟩
private def p38 : Plan := ⟨[((0,9),f2),((2,9),f2),((2,8),f3),((4,8),f2),((5,7),f2)],7,f1⟩
private def d39 : Dual := (1,[(2,1)])
private def d40 : Dual := (1,[(3,1)])
private def d41 : Dual := (1,[(4,1)])
private def d42 : Dual := (1,[(2,1),(4,1)])
private def v43 : List Dual := [d39,d39,d40,d41,d6,d42]
private def f44 : F := ⟨2,-1,0,0,0,0⟩
private def p45 : Plan := ⟨[((1,9),f3),((1,7),f44),((2,7),f2),((3,6),f3),((4,5),f2)],5,f29⟩
private def d46 : Dual := (1,[(0,1),(4,1)])
private def v47 : List Dual := [d39,d46,d39,d39,d46]
private def p48 : Plan := ⟨[((0,8),f2),((2,8),f2),((3,6),f9),((4,5),f2)],5,f29⟩
private def v49 : List Dual := [d39,d46,d39,d46]
private def d50 : Dual := (1,[(14,1)])
private def p51 : Plan := ⟨[((0,9),f2),((2,9),f2),((2,8),f3),((4,7),f2),((5,7),f2)],7,f14⟩
private def d52 : Dual := (1,[(0,1),(3,1)])
private def v53 : List Dual := [d39,d52,d40,d41,d7,d6]
private def f54 : F := ⟨3,-1,0,0,0,0⟩
private def p55 : Plan := ⟨[((1,9),f1),((1,7),f54),((2,7),f2),((3,6),f32)],6,f29⟩
private def d56 : Dual := (1,[(1,1),(4,1)])
private def v57 : List Dual := [d52,d56,d52,d56]
private def f58 : F := ⟨3,0,0,0,0,0⟩
private def p59 : Plan := ⟨[((2,8),f1),((2,6),f54),((3,6),f58),((4,5),f2)],5,f29⟩
private def v60 : List Dual := [d52,d56,d52,d56,d52,d56]
private def t1 : Tree := (.cut f37 (.step p38 v43 (.step p45 v47 (.step p48 v49 (.endAt d50)))) (.step p51 v53 (.step p55 v57 (.step p59 v60 (.endAt d39)))))
private def f61 : F := ⟨-1,0,1,0,0,0⟩
private def r62 : List F := [f36,f1,f61,f27]
private def r63 : List F := [f2,f61,f32,f29,f2,f2,f29,f3,f4,f9]
private theorem s1 : Safe r62 r63 r35 3 := checks_sound t1 (by decide +kernel)
private def f64 : F := ⟨-1,1,-1,0,0,0⟩
private def p65 : Plan := ⟨[((0,9),f2),((2,9),f2),((2,8),f4),((2,7),f64),((4,7),f2),((5,7),f2)],7,f61⟩
private def v66 : List Dual := [d6,d39,d39,d40]
private def f67 : F := ⟨2,0,-1,0,0,0⟩
private def p68 : Plan := ⟨[((1,9),f30),((1,7),f67),((2,7),f2),((3,6),f31),((4,5),f64)],5,f29⟩
private def v69 : List Dual := [d39,d40,d6,d39,d40]
private def f70 : F := ⟨-4,1,0,0,0,0⟩
private def f71 : F := ⟨-3,1,0,0,0,0⟩
private def f72 : F := ⟨4,0,0,0,0,0⟩
private def p73 : Plan := ⟨[((0,8),f2),((1,8),f71),((2,8),f2),((3,6),f72),((4,5),f2)],5,f29⟩
private def d74 : Dual := (1,[(18,1)])
private def p75 : Plan := ⟨[((0,8),f2),((2,8),f2),((3,6),f72),((4,5),f2)],5,f29⟩
private def d76 : Dual := (1,[(1,1),(3,1)])
private def v77 : List Dual := [d76,d6,d76,d6]
private def t2 : Tree := (.step p65 v66 (.step p68 v69 (.cut f70 (.step p73 v13 (.endAt d74)) (.step p75 v77 (.endAt d50)))))
private def f78 : F := ⟨-2,1,-1,0,0,0⟩
private def r79 : List F := [f78,f1,f61,f27]
private theorem s2 : Safe r79 r63 r35 3 := checks_sound t2 (by decide +kernel)
private def r80 : List F := [f1,f61,f27]
private theorem s3 : Safe r80 r63 r35 3 := safeCut f36 s1 s2
private def p81 : Plan := ⟨[((0,8),f2),((1,8),f3),((2,7),f2),((4,5),f30)],5,f9⟩
private def v82 : List Dual := [d6,d7,d39,d7]
private theorem s4 : Safe r80 r33 r35 4 := safeMove p81 v82 (by decide +kernel) s3
private def p83 : Plan := ⟨[((0,8),f2),((2,7),f2),((4,5),f30)],5,f9⟩
private def v84 : List Dual := [d7,d6,d6,d39,d7]
private def p85 : Plan := ⟨[((0,9),f2),((2,9),f2),((4,8),f2),((5,8),f2)],8,f61⟩
private def v86 : List Dual := [d7,d7,d39]
private def p87 : Plan := ⟨[((1,9),f2),((2,7),f2),((2,6),f2),((4,5),f2)],5,f29⟩
private def v88 : List Dual := [d7,d39]
private def p89 : Plan := ⟨[((0,8),f2),((2,8),f2),((4,5),f9)],5,f29⟩
private def d90 : Dual := (1,[(12,1)])
private def t5 : Tree := (.step p83 v84 (.step p85 v86 (.step p87 v88 (.step p89 v24 (.endAt d90)))))
private def f91 : F := ⟨0,-1,0,0,0,0⟩
private def r92 : List F := [f91,f61,f27]
private theorem s5 : Safe r92 r33 r35 4 := checks_sound t5 (by decide +kernel)
private def r93 : List F := [f61,f27]
private theorem s6 : Safe r93 r33 r35 4 := safeCut f1 s4 s5
private def r94 : List F := [f27]
theorem closed : Safe r94 r33 r35 4 := safeCut f0 s0 s6
end FiveCert.Chamber.Replay.Gap15Run13

namespace FiveCert.Chamber.Replay.Gap15Run14Part0
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-2,-1,1,0,0,0⟩
private def f1 : F := ⟨-3,-1,1,0,0,0⟩
private def f2 : F := ⟨4,0,-1,0,0,0⟩
private def f3 : F := ⟨1,0,0,0,0,0⟩
private def f4 : F := ⟨1,1,0,0,0,0⟩
private def f5 : F := ⟨-1,-1,1,0,0,0⟩
private def f6 : F := ⟨0,1,0,0,0,0⟩
private def f7 : F := ⟨-3,0,1,0,0,0⟩
private def p8 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f3),((3,9),f3),((4,9),f5),((4,8),f6),((5,8),f3),((5,7),f3),((5,6),f7)],6,f2⟩
private def d9 : Dual := (1,[(2,1)])
private def d10 : Dual := (1,[(5,1)])
private def d11 : Dual := (1,[(1,1),(5,1)])
private def d12 : Dual := (1,[(0,1)])
private def v13 : List Dual := [d9,d10,d11,d12]
private def f14 : F := ⟨-2,1,1,0,0,0⟩
private def f15 : F := ⟨2,0,0,0,0,0⟩
private def f16 : F := ⟨-1,0,1,0,0,0⟩
private def f17 : F := ⟨0,0,0,0,0,0⟩
private def p18 : Plan := ⟨[((0,9),f3),((1,8),f14),((2,7),f15),((3,6),f15),((4,5),f16)],5,f17⟩
private def d19 : Dual := (1,[(4,1),(5,1)])
private def d20 : Dual := (1,[(4,1)])
private def v21 : List Dual := [d19,d20,d12,d11]
private def p22 : Plan := ⟨[((0,9),f3),((1,8),f16),((2,7),f14),((3,6),f15),((4,5),f15)],5,f17⟩
private def v23 : List Dual := [d20,d19]
private def d24 : Dual := (1,[(6,1)])
private def t0 : Tree := (.step p8 v13 (.step p18 v21 (.step p22 v23 (.endAt d24))))
private def f25 : F := ⟨-2,0,1,0,0,0⟩
private def f26 : F := ⟨-1,1,0,0,0,0⟩
private def r27 : List F := [f2,f1,f0,f5,f25,f26,f16]
private def f28 : F := ⟨3,0,1,0,0,0⟩
private def r29 : List F := [f3,f4,f3,f3,f16,f16,f3,f3,f4,f28]
private def f30 : F := ⟨4,1,1,0,0,0⟩
private def f31 : F := ⟨1,1,1,0,0,0⟩
private def f32 : F := ⟨2,0,1,0,0,0⟩
private def r33 : List F := [f17,f17,f17,f17,f30,f31,f3,f17,f17,f32]
private theorem s0 : Safe r27 r29 r33 3 := checks_sound t0 (by decide +kernel)
private def f34 : F := ⟨-6,-1,1,0,0,0⟩
private def f35 : F := ⟨-7,-1,1,0,0,0⟩
private def f36 : F := ⟨-8,-1,1,0,0,0⟩
private def f37 : F := ⟨-9,-1,1,0,0,0⟩
private def f38 : F := ⟨-10,-1,1,0,0,0⟩
private def f39 : F := ⟨-11,-1,1,0,0,0⟩
private def f40 : F := ⟨-13,-1,1,0,0,0⟩
private def f41 : F := ⟨-14,-1,1,0,0,0⟩
private def f42 : F := ⟨-17,-1,1,0,0,0⟩
private def f43 : F := ⟨-18,-1,1,0,0,0⟩
private def f44 : F := ⟨5,1,0,0,0,0⟩
private def f45 : F := ⟨4,0,0,0,0,0⟩
private def f46 : F := ⟨-12,0,1,0,0,0⟩
private def p47 : Plan := ⟨[((0,9),f3),((1,9),f44),((2,9),f45),((3,9),f45),((4,9),f42),((4,8),f44),((4,7),f45),((5,6),f45)],5,f46⟩
private def d48 : Dual := (1,[(4,1),(15,1)])
private def v49 : List Dual := [d12,d48]
private def d50 : Dual := (1,[(18,1)])
private def p51 : Plan := ⟨[((0,9),f3),((1,9),f44),((2,9),f45),((3,9),f45),((4,8),f44),((4,7),f40),((5,6),f45)],5,f46⟩
private def d52 : Dual := (1,[(1,1)])
private def v53 : List Dual := [d9,d48,d12,d52,d52,d12]
private def f54 : F := ⟨17,1,-1,0,0,0⟩
private def p55 : Plan := ⟨[((0,9),f3),((1,9),f44),((2,9),f45),((3,9),f40),((3,8),f54),((4,8),f46),((4,7),f45),((5,6),f45)],5,f46⟩
private def d56 : Dual := (2,[(2,1),(3,1),(14,2)])
private def d57 : Dual := (1,[(3,1),(14,1)])
private def v58 : List Dual := [d52,d12,d56,d57]
private def p59 : Plan := ⟨[((0,9),f3),((1,9),f44),((2,9),f45),((3,8),f45),((4,8),f4),((4,7),f37),((5,6),f45)],5,f46⟩
private def d60 : Dual := (1,[(3,1)])
private def d61 : Dual := (1,[(2,1),(13,1)])
private def v62 : List Dual := [d60,d61,d12,d52,d52,d12]
private def t1 : Tree := (.cut f41 (.cut f42 (.cut f43 (.step p47 v49 (.endAt d50)) (.step p51 v53 (.endAt d50))) (.step p55 v58 (.endAt d50))) (.step p59 v62 (.endAt d50)))
private def f63 : F := ⟨-5,0,1,0,0,0⟩
private def r64 : List F := [f40,f39,f38,f37,f36,f35,f34,f63,f1,f0,f5,f25,f26,f16]
private def f65 : F := ⟨-8,0,1,0,0,0⟩
private def r66 : List F := [f3,f44,f45,f45,f65,f65,f45,f45,f44,f7]
private theorem s1 : Safe r64 r66 r33 1 := checks_sound t1 (by decide +kernel)
private def f67 : F := ⟨-13,0,1,0,0,0⟩
private def f68 : F := ⟨13,1,-1,0,0,0⟩
private def p69 : Plan := ⟨[((0,9),f3),((1,9),f44),((2,9),f37),((2,8),f68),((3,8),f45),((4,8),f46),((4,7),f45),((5,6),f45)],5,f46⟩
private def v70 : List Dual := [d60,d52,d12,d61]
private def f71 : F := ⟨12,0,-1,0,0,0⟩
private def p72 : Plan := ⟨[((0,9),f3),((1,9),f44),((2,9),f37),((2,8),f68),((3,8),f45),((4,7),f65),((5,6),f65)],6,f71⟩
private def d73 : Dual := (1,[(5,1),(13,1)])
private def v74 : List Dual := [d60,d52,d73,d73,d12,d12,d61,d61,d12]
private def t2 : Tree := (.cut f67 (.step p69 v70 (.endAt d50)) (.step p72 v74 (.endAt d50)))
private def f75 : F := ⟨12,1,-1,0,0,0⟩
private def r76 : List F := [f75,f39,f38,f37,f36,f35,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s2 : Safe r76 r66 r33 1 := checks_sound t2 (by decide +kernel)
private def r77 : List F := [f39,f38,f37,f36,f35,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s3 : Safe r77 r66 r33 1 := safeCut f40 s1 s2
private def f78 : F := ⟨2,1,0,0,0,0⟩
private def f79 : F := ⟨3,0,0,0,0,0⟩
private def f80 : F := ⟨-4,0,1,0,0,0⟩
private def p81 : Plan := ⟨[((0,9),f3),((1,9),f78),((2,9),f15),((3,9),f15),((4,9),f38),((4,8),f78),((4,7),f15),((4,6),f15),((4,5),f79)],5,f80⟩
private def d82 : Dual := (1,[(7,1),(11,1)])
private def v83 : List Dual := [d12,d82]
private def r84 : List F := [f3,f78,f15,f15,f16,f16,f15,f15,f78,f7]
private theorem s4 : Safe r77 r84 r33 2 := safeMove p81 v83 (by decide +kernel) s3
private def f85 : F := ⟨6,1,0,0,0,0⟩
private def p86 : Plan := ⟨[((0,9),f3),((1,9),f78),((2,9),f15),((3,9),f15),((4,8),f78),((4,7),f15),((4,6),f15),((4,5),f35)],5,f85⟩
private def v87 : List Dual := [d60,d52,d12]
private def f88 : F := ⟨-2,1,0,0,0,0⟩
private def f89 : F := ⟨-3,1,0,0,0,0⟩
private def f90 : F := ⟨11,1,-1,0,0,0⟩
private def p91 : Plan := ⟨[((0,9),f3),((1,9),f63),((2,9),f90),((2,8),f35),((3,8),f45),((4,8),f88),((4,7),f45),((5,6),f45)],5,f88⟩
private def d92 : Dual := (2,[(7,1),(8,1),(13,1)])
private def v93 : List Dual := [d92,d9,d10,d12,d52]
private def f94 : F := ⟨2,-1,0,0,0,0⟩
private def p95 : Plan := ⟨[((0,9),f3),((1,9),f63),((2,9),f90),((2,8),f35),((3,8),f45),((4,7),f78),((5,6),f78)],6,f94⟩
private def v96 : List Dual := [d92,d9,d10,d12,d12,d52,d52,d12]
private def p97 : Plan := ⟨[((0,9),f3),((1,9),f63),((2,9),f90),((2,8),f35),((3,8),f78),((3,7),f94),((4,7),f78),((5,6),f78)],6,f94⟩
private def d98 : Dual := (2,[(6,1),(7,1),(12,1)])
private def v99 : List Dual := [d98,d52,d20,d12,d12]
private def t5 : Tree := (.step p86 v87 (.cut f88 (.cut f89 (.step p91 v93 (.endAt d50)) (.step p95 v96 (.endAt d50))) (.step p97 v99 (.endAt d50))))
private def f100 : F := ⟨10,1,-1,0,0,0⟩
private def r101 : List F := [f100,f38,f37,f36,f35,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s5 : Safe r101 r84 r33 2 := checks_sound t5 (by decide +kernel)
private def r102 : List F := [f38,f37,f36,f35,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s6 : Safe r102 r84 r33 2 := safeCut f39 s4 s5
private def p103 : Plan := ⟨[((0,9),f3),((1,9),f78),((2,9),f15),((3,9),f36),((3,8),f100),((4,8),f65),((4,7),f15),((4,6),f15),((4,5),f79)],5,f80⟩
private def d104 : Dual := (1,[(2,1),(10,1)])
private def d105 : Dual := (1,[(6,1),(10,1)])
private def v106 : List Dual := [d52,d12,d104,d105]
private def f107 : F := ⟨7,2,-1,0,0,0⟩
private def f108 : F := ⟨6,2,-1,0,0,0⟩
private def f109 : F := ⟨-5,-1,1,0,0,0⟩
private def f110 : F := ⟨8,2,-1,0,0,0⟩
private def p111 : Plan := ⟨[((0,9),f3),((1,9),f44),((2,8),f45),((3,8),f34),((4,8),f107),((4,7),f109),((5,6),f34)],5,f110⟩
private def d112 : Dual := (1,[(2,1),(12,1)])
private def v113 : List Dual := [d10,d12,d24,d10,d112,d9,d60,d60,d9]
private def p114 : Plan := ⟨[((0,9),f3),((1,9),f44),((2,8),f45),((3,8),f34),((4,7),f78),((5,6),f34)],5,f110⟩
private def d115 : Dual := (1,[(0,1),(2,1)])
private def d116 : Dual := (1,[(1,1),(3,1)])
private def v117 : List Dual := [d10,d10,d112,d115,d116,d52,d12,d60,d9]
private def f118 : F := ⟨-7,-2,1,0,0,0⟩
private def f119 : F := ⟨-8,-2,1,0,0,0⟩
private def p120 : Plan := ⟨[((0,9),f3),((1,9),f44),((2,8),f45),((3,8),f4),((3,7),f118),((4,7),f78),((5,6),f78)],6,f119⟩
private def v121 : List Dual := [d12,d12,d52,d9,d9,d52]
private def t7 : Tree := (.step p103 v106 (.cut f107 (.cut f108 (.step p111 v113 (.endAt d50)) (.step p114 v117 (.endAt d50))) (.step p120 v121 (.endAt d50))))
private def f122 : F := ⟨9,1,-1,0,0,0⟩
private def r123 : List F := [f122,f37,f36,f35,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s7 : Safe r123 r84 r33 2 := checks_sound t7 (by decide +kernel)
private def r124 : List F := [f37,f36,f35,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s8 : Safe r124 r84 r33 2 := safeCut f38 s6 s7
private def f125 : F := ⟨4,1,0,0,0,0⟩
private def p126 : Plan := ⟨[((0,9),f3),((1,9),f78),((2,9),f15),((3,8),f15),((4,8),f6),((4,7),f15),((4,6),f15),((4,5),f109)],5,f125⟩
private def d127 : Dual := (1,[(9,1)])
private def v128 : List Dual := [d127,d60,d52,d12]
private def p129 : Plan := ⟨[((0,9),f3),((1,9),f125),((1,8),f35),((2,8),f45),((3,8),f15),((4,8),f88),((4,7),f45),((5,6),f15)],5,f6⟩
private def v130 : List Dual := [d60,d12]
private def p131 : Plan := ⟨[((0,9),f3),((1,9),f125),((1,8),f35),((2,8),f45),((3,8),f15),((4,7),f78),((5,6),f15)],5,f6⟩
private def v132 : List Dual := [d60,d12,d52,d52,d12]
private def p133 : Plan := ⟨[((0,9),f3),((1,9),f125),((1,8),f35),((2,8),f45),((3,8),f6),((3,7),f94),((4,7),f78),((5,6),f15)],5,f6⟩
private def d134 : Dual := (1,[(10,1)])
private def v135 : List Dual := [d9,d134,d12]
private def t9 : Tree := (.step p126 v128 (.cut f88 (.cut f89 (.step p129 v130 (.endAt d50)) (.step p131 v132 (.endAt d50))) (.step p133 v135 (.endAt d50))))
private def f136 : F := ⟨8,1,-1,0,0,0⟩
private def r137 : List F := [f136,f36,f35,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s9 : Safe r137 r84 r33 2 := checks_sound t9 (by decide +kernel)
private def r138 : List F := [f36,f35,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s10 : Safe r138 r84 r33 2 := safeCut f37 s8 s9
private def f139 : F := ⟨-9,0,1,0,0,0⟩
private def p140 : Plan := ⟨[((0,9),f3),((1,9),f78),((2,9),f34),((2,8),f136),((3,8),f15),((4,8),f65),((4,7),f15),((4,6),f15),((4,5),f79)],5,f80⟩
private def d141 : Dual := (1,[(5,1),(9,1)])
private def v142 : List Dual := [d9,d52,d12,d141]
private def f143 : F := ⟨-10,0,1,0,0,0⟩
private def f144 : F := ⟨-11,0,1,0,0,0⟩
private def f145 : F := ⟨-4,-1,1,0,0,0⟩
private def p146 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f122),((2,8),f145),((3,8),f100),((4,8),f143),((4,7),f145),((4,6),f136),((5,6),f15)],5,f65⟩
private def d147 : Dual := (3,[(5,2),(7,1)])
private def d148 : Dual := (1,[(4,1),(11,1)])
private def v149 : List Dual := [d24,d60,d147,d60,d12,d147,d60,d148]
private def f150 : F := ⟨-18,0,2,0,0,0⟩
private def p151 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f122),((2,8),f145),((3,8),f100),((4,7),f145),((4,6),f88),((5,6),f71)],5,f150⟩
private def d152 : Dual := (1,[(2,2)])
private def v153 : List Dual := [d24,d60,d147,d60,d147,d116,d12,d152,d52,d12]
private def f154 : F := ⟨10,0,-1,0,0,0⟩
private def f155 : F := ⟨-14,-1,2,0,0,0⟩
private def p156 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f122),((2,8),f145),((3,8),f6),((3,7),f154),((4,7),f155),((4,6),f136),((5,6),f15)],5,f65⟩
private def d157 : Dual := (3,[(4,2),(6,1)])
private def d158 : Dual := (1,[(3,2),(10,1)])
private def d159 : Dual := (1,[(3,1),(10,1)])
private def v160 : List Dual := [d10,d9,d157,d134,d12,d158,d9,d159]
private def p161 : Plan := ⟨[((0,9),f3),((1,9),f78),((2,9),f34),((2,8),f136),((3,8),f15),((4,7),f15),((4,6),f15),((4,5),f63)],5,f45⟩
private def d162 : Dual := (2,[(3,1),(4,1),(9,1)])
private def d163 : Dual := (1,[(2,1),(9,1)])
private def v164 : List Dual := [d9,d52,d162,d163,d12]
private def f165 : F := ⟨-7,1,1,0,0,0⟩
private def p166 : Plan := ⟨[((0,9),f3),((1,9),f45),((1,8),f165),((2,8),f145),((3,8),f136),((3,7),f15),((4,7),f34),((4,6),f136),((5,6),f15)],6,f17⟩
private def d167 : Dual := (1,[(3,1),(9,2)])
private def d168 : Dual := (3,[(3,2),(5,1)])
private def v169 : List Dual := [d167,d168,d52,d9,d52]
private def t11 : Tree := (.cut f139 (.step p140 v142 (.cut f143 (.cut f144 (.step p146 v149 (.endAt d50)) (.step p151 v153 (.endAt d50))) (.step p156 v160 (.endAt d50)))) (.step p161 v164 (.step p166 v169 (.endAt d50))))
private def f170 : F := ⟨7,1,-1,0,0,0⟩
private def r171 : List F := [f170,f35,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s11 : Safe r171 r84 r33 2 := checks_sound t11 (by decide +kernel)
private def r172 : List F := [f35,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s12 : Safe r172 r84 r33 2 := safeCut f36 s10 s11
private def p173 : Plan := ⟨[((0,9),f3),((1,9),f78),((2,8),f15),((3,8),f15),((4,8),f88),((4,7),f15),((4,6),f15),((4,5),f1)],5,f78⟩
private def d174 : Dual := (3,[(3,1),(5,2)])
private def v175 : List Dual := [d12,d174,d60,d9]
private def f176 : F := ⟨-4,1,0,0,0,0⟩
private def f177 : F := ⟨-5,1,0,0,0,0⟩
private def p178 : Plan := ⟨[((0,9),f3),((1,9),f78),((1,8),f1),((2,8),f15),((3,8),f45),((4,8),f176),((4,7),f15),((4,6),f15),((5,6),f15)],5,f88⟩
private def d179 : Dual := (3,[(5,1),(7,2)])
private def v180 : List Dual := [d179,d12,d60]
private def f181 : F := ⟨6,-1,0,0,0,0⟩
private def f182 : F := ⟨-6,2,0,0,0,0⟩
private def p183 : Plan := ⟨[((0,9),f3),((1,9),f78),((1,8),f1),((2,8),f15),((3,8),f45),((4,7),f15),((4,6),f88),((5,6),f181)],5,f182⟩
private def v184 : List Dual := [d179,d9,d12,d152,d52,d12]
private def f185 : F := ⟨4,-1,0,0,0,0⟩
private def p186 : Plan := ⟨[((0,9),f3),((1,9),f78),((1,8),f1),((2,8),f15),((3,8),f6),((3,7),f185),((4,7),f88),((4,6),f15),((5,6),f15)],5,f88⟩
private def d187 : Dual := (3,[(4,1),(6,2)])
private def v188 : List Dual := [d187,d134,d12,d52,d9]
private def p189 : Plan := ⟨[((0,9),f3),((1,9),f78),((2,8),f15),((3,8),f15),((4,7),f15),((4,6),f15),((4,5),f63)],5,f45⟩
private def v190 : List Dual := [d162,d52,d12,d60,d9]
private def p191 : Plan := ⟨[((0,9),f3),((1,9),f45),((1,8),f165),((2,8),f15),((3,8),f15),((3,7),f15),((4,6),f15),((5,6),f15)],6,f17⟩
private def v192 : List Dual := [d167]
private def t13 : Tree := (.cut f89 (.step p173 v175 (.cut f176 (.cut f177 (.step p178 v180 (.endAt d50)) (.step p183 v184 (.endAt d50))) (.step p186 v188 (.endAt d50)))) (.step p189 v190 (.step p191 v192 (.endAt d24))))
private def f193 : F := ⟨6,1,-1,0,0,0⟩
private def r194 : List F := [f88,f193,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s13 : Safe r194 r84 r33 2 := checks_sound t13 (by decide +kernel)
private def p195 : Plan := ⟨[((0,9),f3),((1,9),f78),((2,8),f15),((3,8),f6),((3,7),f94),((4,7),f6),((4,6),f15),((4,5),f1)],5,f78⟩
private def d196 : Dual := (1,[(8,1)])
private def d197 : Dual := (3,[(2,1),(4,2)])
private def v198 : List Dual := [d196,d12,d196,d197,d9,d52]
private def p199 : Plan := ⟨[((0,9),f3),((1,9),f78),((1,8),f1),((2,8),f15),((3,8),f6),((3,7),f15),((4,6),f15),((5,6),f6)],5,f94⟩
private def v200 : List Dual := [d197,d196,d196,d12]
private def t14 : Tree := (.step p195 v198 (.step p199 v200 (.endAt d24)))
private def f201 : F := ⟨1,-1,0,0,0,0⟩
private def r202 : List F := [f201,f193,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s14 : Safe r202 r84 r33 2 := checks_sound t14 (by decide +kernel)
private def r203 : List F := [f193,f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s15 : Safe r203 r84 r33 2 := safeCut f88 s13 s14
private def r204 : List F := [f34,f63,f1,f0,f5,f25,f26,f16]
private theorem s16 : Safe r204 r84 r33 2 := safeCut f35 s12 s15
private def f205 : F := ⟨-6,0,1,0,0,0⟩
private def f206 : F := ⟨-7,0,1,0,0,0⟩
private def p207 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f193),((2,8),f15),((3,8),f15),((4,8),f65),((4,7),f15),((4,6),f15),((4,5),f79)],5,f80⟩
private def v208 : List Dual := [d10,d20,d12,d105]
private def f209 : F := ⟨-13,-1,2,0,0,0⟩
private def f210 : F := ⟨-16,-1,2,0,0,0⟩
private def f211 : F := ⟨-17,-1,2,0,0,0⟩
private def p212 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f79),((2,8),f136),((3,8),f45),((4,8),f210),((4,7),f136),((4,6),f15),((5,6),f15)],5,f65⟩
private def d213 : Dual := (1,[(7,1)])
private def v214 : List Dual := [d196,d213,d12,d213,d20]
private def f215 : F := ⟨18,1,-2,0,0,0⟩
private def f216 : F := ⟨-24,-1,3,0,0,0⟩
private def p217 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f79),((2,8),f136),((3,8),f45),((4,7),f136),((4,6),f155),((5,6),f215)],5,f216⟩
private def d218 : Dual := (3,[(1,2),(2,1)])
private def d219 : Dual := (3,[(1,2),(2,1),(3,3)])
private def v220 : List Dual := [d196,d213,d213,d218,d12,d219,d52,d12]
private def f221 : F := ⟨-12,-1,2,0,0,0⟩
private def f222 : F := ⟨16,1,-2,0,0,0⟩
private def p223 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f79),((2,8),f136),((3,8),f221),((3,7),f222),((4,7),f65),((4,6),f15),((5,6),f15)],5,f65⟩
private def v224 : List Dual := [d213,d24,d52,d12,d9,d60]
private def f225 : F := ⟨4,1,-1,0,0,0⟩
private def f226 : F := ⟨-10,-1,2,0,0,0⟩
private def f227 : F := ⟨14,1,-2,0,0,0⟩
private def f228 : F := ⟨-20,-1,3,0,0,0⟩
private def p229 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f79),((2,8),f136),((3,7),f45),((4,7),f225),((4,6),f226),((5,6),f227)],5,f228⟩
private def d230 : Dual := (1,[(0,1),(1,1)])
private def d231 : Dual := (1,[(2,1),(7,1)])
private def d232 : Dual := (1,[(1,1),(2,1),(7,1)])
private def d233 : Dual := (1,[(1,1),(7,1)])
private def v234 : List Dual := [d24,d10,d230,d231,d12,d232,d233,d12]
private def t17 : Tree := (.step p207 v208 (.cut f209 (.cut f210 (.cut f211 (.step p212 v214 (.endAt d50)) (.step p217 v220 (.endAt d50))) (.step p223 v224 (.endAt d50))) (.step p229 v234 (.endAt d50))))
private def f235 : F := ⟨5,1,-1,0,0,0⟩
private def r236 : List F := [f139,f65,f206,f205,f235,f63,f1,f0,f5,f25,f26,f16]
private theorem s17 : Safe r236 r84 r33 2 := checks_sound t17 (by decide +kernel)
private def p237 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f193),((2,8),f15),((3,8),f15),((4,7),f15),((4,6),f15),((4,5),f63)],5,f45⟩
private def v238 : List Dual := [d10,d20,d60,d52,d12]
private def f239 : F := ⟨-13,0,2,0,0,0⟩
private def p240 : Plan := ⟨[((0,9),f3),((1,9),f45),((1,8),f239),((2,8),f136),((3,8),f145),((3,7),f136),((4,6),f15),((5,6),f15)],6,f17⟩
private def d241 : Dual := (1,[(4,2)])
private def v242 : List Dual := [d241,d24,d12,d24]
private def p243 : Plan := ⟨[((0,9),f3),((1,9),f45),((1,8),f239),((2,8),f136),((3,7),f45),((4,6),f15),((5,6),f15)],6,f17⟩
private def v244 : List Dual := [d241,d24,d12,d52,d52,d12]
private def p245 : Plan := ⟨[((0,9),f3),((1,9),f45),((1,8),f239),((2,8),f45),((2,7),f225),((3,7),f45),((4,6),f15),((5,6),f15)],6,f17⟩
private def d246 : Dual := (1,[(3,2)])
private def v247 : List Dual := [d246,d12]
private def t18 : Tree := (.step p237 v238 (.cut f145 (.cut f109 (.step p240 v242 (.endAt d50)) (.step p243 v244 (.endAt d50))) (.step p245 v247 (.endAt d50))))
private def f248 : F := ⟨8,0,-1,0,0,0⟩
private def r249 : List F := [f248,f65,f206,f205,f235,f63,f1,f0,f5,f25,f26,f16]
private theorem s18 : Safe r249 r84 r33 2 := checks_sound t18 (by decide +kernel)
private def r250 : List F := [f65,f206,f205,f235,f63,f1,f0,f5,f25,f26,f16]
private theorem s19 : Safe r250 r84 r33 2 := safeCut f139 s17 s18
private def p251 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f193),((2,8),f15),((3,8),f205),((3,7),f248),((4,7),f205),((4,6),f15),((4,5),f79)],5,f80⟩
private def v252 : List Dual := [d20,d60,d52,d12,d52,d141]
private def p253 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f79),((2,8),f136),((3,7),f80),((4,6),f15),((5,6),f205)],5,f248⟩
private def d254 : Dual := (1,[(1,1),(4,1)])
private def v255 : List Dual := [d10,d20,d10,d9,d52,d254,d12,d12,d254]
private def f256 : F := ⟨12,1,-2,0,0,0⟩
private def p257 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f79),((2,8),f80),((2,7),f256),((3,7),f80),((4,6),f15),((5,6),f205)],5,f248⟩
private def v258 : List Dual := [d10,d10,d12,d10,d9,d52]
private def t20 : Tree := (.step p251 v252 (.cut f221 (.step p253 v255 (.endAt d50)) (.step p257 v258 (.endAt d50))))
private def f259 : F := ⟨7,0,-1,0,0,0⟩
private def r260 : List F := [f259,f206,f205,f235,f63,f1,f0,f5,f25,f26,f16]
private theorem s20 : Safe r260 r84 r33 2 := checks_sound t20 (by decide +kernel)
private def r261 : List F := [f206,f205,f235,f63,f1,f0,f5,f25,f26,f16]
private theorem s21 : Safe r261 r84 r33 2 := safeCut f65 s19 s20
private def p262 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f193),((2,8),f15),((3,7),f15),((4,6),f15),((4,5),f7)],5,f15⟩
private def d263 : Dual := (1,[(4,1),(8,1)])
private def v264 : List Dual := [d60,d9,d263,d52,d12]
private def f265 : F := ⟨-9,0,2,0,0,0⟩
private def p266 : Plan := ⟨[((0,9),f3),((1,9),f15),((1,8),f265),((2,8),f15),((2,7),f193),((3,7),f15),((4,6),f15)],5,f15⟩
private def v267 : List Dual := [d246,d9]
private def d268 : Dual := (4,[(16,1)])
private def t22 : Tree := (.step p262 v264 (.step p266 v267 (.endAt d268)))
private def f269 : F := ⟨6,0,-1,0,0,0⟩
private def r270 : List F := [f269,f205,f235,f63,f1,f0,f5,f25,f26,f16]
private theorem s22 : Safe r270 r84 r33 2 := checks_sound t22 (by decide +kernel)
private def r271 : List F := [f205,f235,f63,f1,f0,f5,f25,f26,f16]
private theorem s23 : Safe r271 r84 r33 2 := safeCut f206 s21 s22
private def p272 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f193),((2,8),f80),((2,7),f269),((3,7),f80),((3,6),f269),((4,6),f80),((4,5),f79)],5,f80⟩
private def d273 : Dual := (1,[(3,1),(7,1)])
private def v274 : List Dual := [d9,d52,d9,d12,d9,d12,d9,d273]
private def p275 : Plan := ⟨[((0,9),f3),((1,9),f80),((1,8),f79),((2,8),f80),((2,7),f193),((3,7),f80),((3,6),f269),((4,6),f80),((4,5),f269)],5,f80⟩
private def v276 : List Dual := [d9,d9,d52,d9,d12,d9,d12,d273]
private def t24 : Tree := (.step p272 v274 (.step p275 v276 (.endAt d24)))
private def f277 : F := ⟨5,0,-1,0,0,0⟩
private def r278 : List F := [f277,f235,f63,f1,f0,f5,f25,f26,f16]
private theorem s24 : Safe r278 r84 r33 2 := checks_sound t24 (by decide +kernel)
private def r279 : List F := [f235,f63,f1,f0,f5,f25,f26,f16]
private theorem s25 : Safe r279 r84 r33 2 := safeCut f205 s23 s24
private def r280 : List F := [f63,f1,f0,f5,f25,f26,f16]
private theorem s26 : Safe r280 r84 r33 2 := safeCut f34 s16 s25
private def p281 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f3),((3,9),f3),((4,9),f5),((4,8),f6),((5,8),f3),((5,7),f3),((5,6),f3)],5,f80⟩
private def v282 : List Dual := [d9,d10,d11]
private theorem s27 : Safe r280 r29 r33 3 := safeMove p281 v282 (by decide +kernel) s26
private def r283 : List F := [f1,f0,f5,f25,f26,f16]
private theorem s28 : Safe r283 r29 r33 3 := safeCut f2 s0 s27
private def p284 : Plan := ⟨[((0,9),f3),((1,9),f6),((2,9),f3),((4,9),f0),((4,8),f4),((4,7),f3),((4,5),f3)],5,f32⟩
private def v285 : List Dual := [d20,d12]
private def f286 : F := ⟨1,0,1,0,0,0⟩
private def f287 : F := ⟨0,0,1,0,0,0⟩
private def r288 : List F := [f3,f6,f3,f17,f286,f28,f17,f3,f4,f287]
private theorem s29 : Safe r283 r288 r33 4 := safeMove p284 v285 (by decide +kernel) s28
private def f289 : F := ⟨3,1,-1,0,0,0⟩
private def p290 : Plan := ⟨[((0,9),f3),((1,9),f16),((2,9),f3),((3,9),f3),((4,9),f289),((4,8),f25),((5,8),f3),((5,7),f6)],6,f3⟩
private def d291 : Dual := (1,[(2,1),(5,1)])
private def v292 : List Dual := [d20,d52,d291,d10,d12,d10]
private def p293 : Plan := ⟨[((1,9),f15),((1,8),f16),((2,7),f6),((3,7),f3),((3,6),f3),((4,6),f3),((4,5),f6)],5,f3⟩
private def v294 : List Dual := [d20,d10,d10]
private def p295 : Plan := ⟨[((0,9),f3),((1,8),f6),((2,8),f15),((2,7),f16),((3,7),f3),((4,6),f3),((4,5),f6)],5,f3⟩
private def v296 : List Dual := [d10,d20,d10]
private def t30 : Tree := (.step p290 v292 (.step p293 v294 (.step p295 v296 (.endAt d24))))
private def f297 : F := ⟨2,1,-1,0,0,0⟩
private def r298 : List F := [f201,f297,f0,f5,f25,f26,f16]
private def r299 : List F := [f3,f16,f3,f3,f4,f4,f3,f3,f16,f44]
private theorem s30 : Safe r298 r299 r33 3 := checks_sound t30 (by decide +kernel)
private def p300 : Plan := ⟨[((0,9),f3),((1,9),f16),((2,9),f3),((3,9),f3),((4,9),f289),((4,8),f25),((5,8),f3),((5,7),f3),((5,6),f26)],6,f94⟩
private def d301 : Dual := (1,[(3,1),(6,1)])
private def v302 : List Dual := [d10,d9,d301,d52,d12]
private def p303 : Plan := ⟨[((0,9),f3),((1,8),f14),((2,7),f15),((3,6),f15),((4,5),f4)],5,f17⟩
private def d304 : Dual := (1,[(5,1),(6,1)])
private def v305 : List Dual := [d304,d12,d52]
private def p306 : Plan := ⟨[((0,9),f3),((1,8),f4),((2,7),f14),((3,6),f15),((4,5),f15)],5,f17⟩
private def v307 : List Dual := [d304]
private def t31 : Tree := (.step p300 v302 (.step p303 v305 (.step p306 v307 (.endAt d24))))
private def r308 : List F := [f94,f88,f297,f0,f5,f25,f26,f16]
private theorem s31 : Safe r308 r299 r33 3 := checks_sound t31 (by decide +kernel)
private def f309 : F := ⟨-6,1,0,0,0,0⟩
private def f310 : F := ⟨-7,1,0,0,0,0⟩
private def f311 : F := ⟨2,-1,1,0,0,0⟩
private def p312 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f311),((2,8),f15),((3,8),f15),((4,8),f309),((4,7),f15),((4,6),f15),((4,5),f79)],5,f88⟩
private def v313 : List Dual := [d20,d196,d12,d10]
private def f314 : F := ⟨-6,2,-1,0,0,0⟩
private def f315 : F := ⟨-7,2,-1,0,0,0⟩
private def f316 : F := ⟨-10,2,-1,0,0,0⟩
private def f317 : F := ⟨-11,2,-1,0,0,0⟩
private def f318 : F := ⟨4,-1,1,0,0,0⟩
private def p319 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f79),((2,8),f318),((3,8),f45),((4,8),f316),((4,7),f318),((4,6),f15),((5,6),f15)],5,f309⟩
private def d320 : Dual := (1,[(12,1)])
private def v321 : List Dual := [d196,d320,d12,d320,d10]
private def f322 : F := ⟨-8,2,-1,0,0,0⟩
private def f323 : F := ⟨12,-2,1,0,0,0⟩
private def f324 : F := ⟨-16,3,-1,0,0,0⟩
private def p325 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f79),((2,8),f318),((3,8),f45),((4,7),f318),((4,6),f322),((5,6),f323)],5,f324⟩
private def d326 : Dual := (1,[(2,2),(11,1)])
private def v327 : List Dual := [d196,d320,d320,d218,d12,d326,d52,d12]
private def f328 : F := ⟨10,-2,1,0,0,0⟩
private def p329 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f79),((2,8),f318),((3,8),f314),((3,7),f328),((4,7),f309),((4,6),f15),((5,6),f15)],5,f309⟩
private def d330 : Dual := (1,[(11,1)])
private def v331 : List Dual := [d213,d330,d52,d12,d60,d20]
private def f332 : F := ⟨0,-1,1,0,0,0⟩
private def f333 : F := ⟨-4,2,-1,0,0,0⟩
private def f334 : F := ⟨8,-2,1,0,0,0⟩
private def f335 : F := ⟨-12,3,-1,0,0,0⟩
private def p336 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f79),((2,8),f318),((3,7),f45),((4,7),f332),((4,6),f333),((5,6),f334)],5,f335⟩
private def d337 : Dual := (1,[(2,1),(8,1)])
private def d338 : Dual := (1,[(2,2),(8,1)])
private def v339 : List Dual := [d24,d134,d134,d337,d12,d338,d52,d12]
private def f340 : F := ⟨6,-2,1,0,0,0⟩
private def p341 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f79),((2,8),f88),((2,7),f340),((3,7),f45),((4,7),f309),((4,6),f15),((5,6),f15)],5,f309⟩
private def v342 : List Dual := [d10,d10,d12,d52,d9]
private def t32 : Tree := (.step p312 v313 (.cut f314 (.cut f315 (.cut f316 (.cut f317 (.step p319 v321 (.endAt d50)) (.step p325 v327 (.endAt d50))) (.step p329 v331 (.endAt d50))) (.step p336 v339 (.endAt d50))) (.step p341 v342 (.endAt d50))))
private def r343 : List F := [f310,f309,f177,f176,f89,f88,f297,f0,f5,f25,f26,f16]
private def r344 : List F := [f3,f287,f15,f15,f4,f4,f15,f15,f287,f26]
private theorem s32 : Safe r343 r344 r33 2 := checks_sound t32 (by decide +kernel)
private def p345 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f311),((2,8),f15),((3,8),f15),((4,7),f15),((4,6),f15),((4,5),f89)],5,f45⟩
private def v346 : List Dual := [d20,d196,d60,d52,d12]
private def f347 : F := ⟨-9,2,0,0,0,0⟩
private def p348 : Plan := ⟨[((0,9),f3),((1,9),f45),((1,8),f347),((2,8),f45),((2,7),f332),((3,7),f45),((4,6),f15),((5,6),f15)],6,f17⟩
private def v349 : List Dual := [d152,d196]
private def t33 : Tree := (.step p345 v346 (.step p348 v349 (.endAt d50)))
private def r350 : List F := [f181,f309,f177,f176,f89,f88,f297,f0,f5,f25,f26,f16]
private theorem s33 : Safe r350 r344 r33 2 := checks_sound t33 (by decide +kernel)
private def r351 : List F := [f309,f177,f176,f89,f88,f297,f0,f5,f25,f26,f16]
private theorem s34 : Safe r351 r344 r33 2 := safeCut f310 s32 s33
private def p352 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f311),((2,8),f15),((3,8),f176),((3,7),f181),((4,7),f176),((4,6),f15),((4,5),f79)],5,f88⟩
private def v353 : List Dual := [d60,d213,d52,d12,d52,d20]
private def p354 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f79),((2,8),f88),((2,7),f340),((3,7),f88),((4,6),f15),((5,6),f176)],5,f181⟩
private def d355 : Dual := (1,[(0,1),(7,1)])
private def v356 : List Dual := [d60,d60,d355,d60,d52,d12]
private def t35 : Tree := (.step p352 v353 (.step p354 v356 (.endAt d50)))
private def f357 : F := ⟨5,-1,0,0,0,0⟩
private def r358 : List F := [f357,f177,f176,f89,f88,f297,f0,f5,f25,f26,f16]
private theorem s35 : Safe r358 r344 r33 2 := checks_sound t35 (by decide +kernel)
private def r359 : List F := [f177,f176,f89,f88,f297,f0,f5,f25,f26,f16]
private theorem s36 : Safe r359 r344 r33 2 := safeCut f309 s34 s35
private def p360 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f311),((2,8),f15),((3,7),f15),((4,6),f15),((4,5),f26)],5,f15⟩
private def v361 : List Dual := [d9,d24,d60,d52,d12]
private def f362 : F := ⟨-5,2,0,0,0,0⟩
private def p363 : Plan := ⟨[((0,9),f3),((1,9),f15),((1,8),f362),((2,8),f15),((2,7),f311),((3,7),f15),((4,6),f15)],5,f15⟩
private def v364 : List Dual := [d152,d24]
private def t37 : Tree := (.step p360 v361 (.step p363 v364 (.endAt d268)))
private def r365 : List F := [f185,f176,f89,f88,f297,f0,f5,f25,f26,f16]
private theorem s37 : Safe r365 r344 r33 2 := checks_sound t37 (by decide +kernel)
private def r366 : List F := [f176,f89,f88,f297,f0,f5,f25,f26,f16]
private theorem s38 : Safe r366 r344 r33 2 := safeCut f177 s36 s37
private def p367 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f311),((2,8),f88),((2,7),f185),((3,7),f88),((3,6),f185),((4,6),f88),((4,5),f79)],5,f88⟩
private def v368 : List Dual := [d52,d10,d52,d12,d52,d12,d52,d9]
private def p369 : Plan := ⟨[((0,9),f3),((1,9),f88),((1,8),f79),((2,8),f88),((2,7),f311),((3,7),f88),((3,6),f185),((4,6),f88),((4,5),f185)],5,f88⟩
private def v370 : List Dual := [d52,d52,d10,d52,d12,d52,d12,d9]
private def t39 : Tree := (.step p367 v368 (.step p369 v370 (.endAt d24)))
private def f371 : F := ⟨3,-1,0,0,0,0⟩
private def r372 : List F := [f371,f89,f88,f297,f0,f5,f25,f26,f16]
private theorem s39 : Safe r372 r344 r33 2 := checks_sound t39 (by decide +kernel)
private def r373 : List F := [f89,f88,f297,f0,f5,f25,f26,f16]
private theorem s40 : Safe r373 r344 r33 2 := safeCut f176 s38 s39
private def p374 : Plan := ⟨[((0,9),f3),((1,9),f16),((2,9),f3),((3,9),f3),((4,9),f289),((4,8),f25),((5,8),f3),((5,7),f3),((5,6),f3)],5,f88⟩
private def v375 : List Dual := [d10,d9,d301,d52]
private theorem s41 : Safe r373 r299 r33 3 := safeMove p374 v375 (by decide +kernel) s40
private def r376 : List F := [f88,f297,f0,f5,f25,f26,f16]
private theorem s42 : Safe r376 r299 r33 3 := safeCut f94 s31 s41
private def r377 : List F := [f297,f0,f5,f25,f26,f16]
private theorem s43 : Safe r377 r299 r33 3 := safeCut f201 s30 s42
private def p378 : Plan := ⟨[((0,9),f3),((1,9),f6),((2,9),f3),((4,8),f4),((4,7),f3),((4,5),f5)],5,f125⟩
private def v379 : List Dual := [d20,d52,d52,d12]
private theorem s44 : Safe r377 r288 r33 4 := safeMove p378 v379 (by decide +kernel) s43
private def r380 : List F := [f0,f5,f25,f26,f16]
private theorem s45 : Safe r380 r288 r33 4 := safeCut f1 s29 s44
private def f381 : F := ⟨0,-2,1,0,0,0⟩
private def p382 : Plan := ⟨[((0,9),f3),((1,9),f287),((3,9),f15),((4,8),f6),((5,8),f6)],6,f15⟩
private def v383 : List Dual := [d10,d20,d20,d12,d254,d52,d9]
private def p384 : Plan := ⟨[((1,9),f286),((2,8),f3),((3,8),f16),((3,6),f297),((4,6),f6),((5,6),f6)],6,f381⟩
private def d385 : Dual := (1,[(0,1),(1,2)])
private def v386 : List Dual := [d60,d52,d20,d20,d12,d385,d60]
private def f387 : F := ⟨-1,1,1,0,0,0⟩
private def p388 : Plan := ⟨[((0,8),f3),((1,8),f387),((2,8),f3),((2,7),f6),((3,6),f289),((4,5),f16)],5,f17⟩
private def v389 : List Dual := [d19,d20,d52,d60,d12,d254]
private def t46 : Tree := (.step p382 v383 (.step p384 v386 (.step p388 v389 (.endAt d50))))
private def f390 : F := ⟨1,1,-1,0,0,0⟩
private def r391 : List F := [f381,f390,f5,f25,f26,f16]
private def r392 : List F := [f3,f287,f17,f15,f6,f6,f15,f17,f287,f125]
private theorem s46 : Safe r391 r392 r33 3 := checks_sound t46 (by decide +kernel)
private def f393 : F := ⟨2,-2,1,0,0,0⟩
private def f394 : F := ⟨0,2,-1,0,0,0⟩
private def p395 : Plan := ⟨[((0,9),f3),((1,9),f287),((3,9),f15),((4,8),f6),((5,8),f332),((5,6),f394)],6,f393⟩
private def v396 : List Dual := [d24,d10,d60,d52,d12,d9,d60]
private def f397 : F := ⟨1,-2,1,0,0,0⟩
private def f398 : F := ⟨-2,4,-1,0,0,0⟩
private def f399 : F := ⟨-2,3,-1,0,0,0⟩
private def p400 : Plan := ⟨[((0,9),f3),((1,9),f393),((1,8),f398),((3,8),f393),((3,6),f6),((4,6),f393),((4,5),f399)],5,f393⟩
private def d401 : Dual := (1,[(2,1),(6,2)])
private def d402 : Dual := (1,[(2,2),(4,1)])
private def v403 : List Dual := [d12,d401,d12,d24,d12,d402,d52]
private def p404 : Plan := ⟨[((0,9),f3),((1,9),f393),((1,8),f399),((2,8),f393),((2,7),f398),((3,7),f393),((3,6),f399),((4,6),f393)],5,f393⟩
private def v405 : List Dual := [d12,d402,d12,d401,d12,d402,d12,d52]
private def d406 : Dual := (3,[(16,1),(20,1)])
private def f407 : F := ⟨0,2,0,0,0,0⟩
private def p408 : Plan := ⟨[((0,9),f3),((1,8),f407),((3,6),f311),((4,5),f6)],5,f17⟩
private def v409 : List Dual := [d24,d20,d24,d52,d12]
private def p410 : Plan := ⟨[((0,9),f3),((1,8),f6),((2,7),f407),((3,6),f311)],6,f17⟩
private def v411 : List Dual := [d24,d24,d20]
private def d412 : Dual := (1,[(16,1)])
private def t47 : Tree := (.step p395 v396 (.cut f397 (.step p400 v403 (.step p404 v405 (.endAt d406))) (.step p408 v409 (.step p410 v411 (.endAt d412)))))
private def f413 : F := ⟨-1,2,-1,0,0,0⟩
private def r414 : List F := [f393,f413,f390,f5,f25,f26,f16]
private theorem s47 : Safe r414 r392 r33 3 := checks_sound t47 (by decide +kernel)
private def f415 : F := ⟨-4,3,-2,0,0,0⟩
private def f416 : F := ⟨-5,3,-2,0,0,0⟩
private def f417 : F := ⟨-2,2,-1,0,0,0⟩
private def f418 : F := ⟨4,-2,2,0,0,0⟩
private def p419 : Plan := ⟨[((0,9),f3),((1,9),f417),((1,8),f418),((3,8),f311),((4,8),f415),((4,6),f311),((4,5),f311)],5,f417⟩
private def d420 : Dual := (1,[(5,2)])
private def d421 : Dual := (2,[(2,1),(3,1)])
private def v422 : List Dual := [d9,d420,d10,d12,d10,d10,d421]
private def f423 : F := ⟨-8,5,-4,0,0,0⟩
private def f424 : F := ⟨-9,5,-4,0,0,0⟩
private def f425 : F := ⟨6,-3,3,0,0,0⟩
private def p426 : Plan := ⟨[((0,9),f3),((1,9),f417),((1,8),f311),((2,8),f425),((4,8),f423),((4,7),f425)],5,f417⟩
private def d427 : Dual := (1,[(7,3)])
private def d428 : Dual := (2,[(4,1),(5,1)])
private def v429 : List Dual := [d20,d213,d427,d12,d427,d428]
private def d430 : Dual := (11,[(16,1),(20,1),(27,3)])
private def p431 : Plan := ⟨[((0,9),f3),((1,9),f417),((1,8),f311),((2,8),f425),((4,7),f417)],5,f417⟩
private def v432 : List Dual := [d20,d213,d427,d20,d428,d12,d52,d52,d12]
private def d433 : Dual := (10,[(16,1),(21,1),(27,3)])
private def f434 : F := ⟨8,-5,4,0,0,0⟩
private def p435 : Plan := ⟨[((0,9),f3),((1,9),f417),((1,8),f311),((2,8),f417),((2,7),f434),((4,7),f417)],5,f417⟩
private def d436 : Dual := (2,[(3,1),(4,1)])
private def v437 : List Dual := [d60,d24,d60,d12,d60,d436]
private def d438 : Dual := (5,[(16,1),(21,1),(26,1)])
private def p439 : Plan := ⟨[((0,9),f3),((1,9),f417),((1,8),f418),((3,8),f311),((4,6),f311),((4,5),f417)],5,f311⟩
private def v440 : List Dual := [d9,d420,d10,d10,d9,d10,d52,d12]
private def f441 : F := ⟨-6,5,-3,0,0,0⟩
private def p442 : Plan := ⟨[((0,9),f3),((1,9),f311),((1,8),f441),((2,8),f311),((2,7),f418),((4,7),f311)],5,f311⟩
private def d443 : Dual := (1,[(1,1),(2,1)])
private def v444 : List Dual := [d10,d443,d10,d420,d10,d10]
private def d445 : Dual := (4,[(16,1),(25,1)])
private def t48 : Tree := (.cut f416 (.step p419 v422 (.cut f423 (.cut f424 (.step p426 v429 (.endAt d430)) (.step p431 v432 (.endAt d433))) (.step p435 v437 (.endAt d438)))) (.step p439 v440 (.step p442 v444 (.endAt d445))))
private def f446 : F := ⟨-3,2,-1,0,0,0⟩
private def r447 : List F := [f415,f446,f413,f390,f5,f25,f26,f16]
private def r448 : List F := [f3,f32,f17,f311,f6,f6,f311,f17,f32,f413]
private theorem s48 : Safe r447 r448 r33 2 := checks_sound t48 (by decide +kernel)
private def f449 : F := ⟨4,-3,2,0,0,0⟩
private def p450 : Plan := ⟨[((0,9),f3),((1,9),f417),((1,8),f418),((3,8),f417),((3,6),f449),((4,6),f417),((4,5),f311)],5,f417⟩
private def d451 : Dual := (2,[(1,1),(2,1)])
private def v452 : List Dual := [d52,d241,d52,d12,d52,d20,d451]
private def f453 : F := ⟨-7,5,-3,0,0,0⟩
private def p454 : Plan := ⟨[((0,9),f3),((1,9),f417),((1,8),f311),((2,8),f417),((2,7),f418),((3,7),f449),((4,7),f441),((4,6),f449)],5,f417⟩
private def d455 : Dual := (1,[(6,2)])
private def v456 : List Dual := [d60,d24,d60,d455,d9,d12,d9,d436]
private def d457 : Dual := (8,[(16,2),(20,1),(26,1)])
private def p458 : Plan := ⟨[((0,9),f3),((1,9),f417),((1,8),f311),((2,8),f417),((2,7),f418),((3,7),f449),((4,6),f417)],5,f417⟩
private def v459 : List Dual := [d60,d24,d60,d455,d9,d60,d436,d12,d52,d52,d12]
private def d460 : Dual := (7,[(16,2),(21,1),(26,1)])
private def f461 : F := ⟨6,-5,3,0,0,0⟩
private def p462 : Plan := ⟨[((0,9),f3),((1,9),f417),((1,8),f311),((2,8),f417),((2,7),f418),((3,7),f417),((3,6),f461),((4,6),f417)],5,f417⟩
private def v463 : List Dual := [d9,d10,d9,d420,d9,d12,d9,d421]
private def d464 : Dual := (3,[(16,1),(22,1)])
private def t49 : Tree := (.step p450 v452 (.cut f441 (.cut f453 (.step p454 v456 (.endAt d457)) (.step p458 v459 (.endAt d460))) (.step p462 v463 (.endAt d464))))
private def f465 : F := ⟨3,-3,2,0,0,0⟩
private def r466 : List F := [f465,f446,f413,f390,f5,f25,f26,f16]
private theorem s49 : Safe r466 r448 r33 2 := checks_sound t49 (by decide +kernel)
private def r467 : List F := [f446,f413,f390,f5,f25,f26,f16]
private theorem s50 : Safe r467 r448 r33 2 := safeCut f415 s48 s49
private def p468 : Plan := ⟨[((0,9),f3),((1,9),f287),((3,9),f15),((4,8),f6),((5,8),f332),((5,6),f15)],5,f417⟩
private def d469 : Dual := (2,[(0,1),(1,1)])
private def v470 : List Dual := [d24,d10,d60,d469,d9,d60]
private theorem s51 : Safe r467 r392 r33 3 := safeMove p468 v470 (by decide +kernel) s50
private def r471 : List F := [f413,f390,f5,f25,f26,f16]
private theorem s52 : Safe r471 r392 r33 3 := safeCut f393 s47 s51
private def r472 : List F := [f390,f5,f25,f26,f16]
private theorem s53 : Safe r472 r392 r33 3 := safeCut f381 s46 s52
private def f473 : F := ⟨3,1,0,0,0,0⟩
private def p474 : Plan := ⟨[((0,9),f3),((1,9),f6),((2,8),f3),((4,8),f6),((4,7),f3),((4,5),f332)],5,f473⟩
private def v475 : List Dual := [d60,d60,d52,d52,d12]
private theorem s54 : Safe r472 r288 r33 4 := safeMove p474 v475 (by decide +kernel) s53
private def r476 : List F := [f5,f25,f26,f16]
theorem closed : Safe r476 r288 r33 4 := safeCut f0 s45 s54
end FiveCert.Chamber.Replay.Gap15Run14Part0

namespace FiveCert.Chamber.Replay.Gap15Run14Part1
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨0,-1,1,0,0,0⟩
private def f1 : F := ⟨2,1,-2,0,0,0⟩
private def f2 : F := ⟨1,0,0,0,0,0⟩
private def f3 : F := ⟨0,0,1,0,0,0⟩
private def f4 : F := ⟨1,1,-1,0,0,0⟩
private def f5 : F := ⟨1,-1,1,0,0,0⟩
private def f6 : F := ⟨-1,0,1,0,0,0⟩
private def f7 : F := ⟨2,0,0,0,0,0⟩
private def p8 : Plan := ⟨[((0,9),f2),((1,9),f3),((2,9),f4),((3,9),f5),((3,8),f4),((4,8),f6),((5,7),f6)],6,f7⟩
private def d9 : Dual := (1,[(6,1)])
private def d10 : Dual := (1,[(3,1)])
private def d11 : Dual := (1,[(1,1)])
private def d12 : Dual := (1,[(4,1)])
private def d13 : Dual := (1,[(0,1)])
private def d14 : Dual := (1,[(1,1),(4,1)])
private def v15 : List Dual := [d9,d10,d11,d10,d12,d12,d13,d14,d11,d10]
private def f16 : F := ⟨3,0,0,0,0,0⟩
private def f17 : F := ⟨-1,1,0,0,0,0⟩
private def f18 : F := ⟨-1,2,-1,0,0,0⟩
private def f19 : F := ⟨0,1,0,0,0,0⟩
private def p20 : Plan := ⟨[((1,9),f16),((1,8),f6),((2,8),f17),((3,7),f5),((4,7),f18),((4,6),f5)],5,f19⟩
private def d21 : Dual := (1,[(3,1),(4,1)])
private def d22 : Dual := (1,[(3,2),(4,1)])
private def d23 : Dual := (1,[(0,1),(1,2)])
private def v24 : List Dual := [d12,d21,d11,d22,d11,d23,d21]
private def f25 : F := ⟨3,-1,0,0,0,0⟩
private def f26 : F := ⟨0,-1,2,0,0,0⟩
private def f27 : F := ⟨-2,3,-1,0,0,0⟩
private def f28 : F := ⟨-4,5,-3,0,0,0⟩
private def p29 : Plan := ⟨[((1,9),f19),((1,8),f25),((2,8),f26),((3,7),f27),((4,6),f5),((5,6),f5)],6,f28⟩
private def d30 : Dual := (1,[(5,1)])
private def d31 : Dual := (1,[(2,1),(4,1)])
private def d32 : Dual := (1,[(3,2),(4,1),(5,1)])
private def d33 : Dual := (1,[(3,5),(4,2)])
private def d34 : Dual := (1,[(0,1),(1,5)])
private def d35 : Dual := (1,[(3,4),(4,1)])
private def d36 : Dual := (1,[(3,2)])
private def d37 : Dual := (1,[(1,2)])
private def v38 : List Dual := [d30,d23,d31,d32,d11,d11,d33,d34,d35,d36,d37]
private def d39 : Dual := (1,[(18,1)])
private def t0 : Tree := (.step p8 v15 (.step p20 v24 (.step p29 v38 (.endAt d39))))
private def f40 : F := ⟨0,1,-1,0,0,0⟩
private def f41 : F := ⟨-2,0,1,0,0,0⟩
private def r42 : List F := [f1,f0,f5,f40,f41,f17,f6]
private def f43 : F := ⟨3,0,1,0,0,0⟩
private def r44 : List F := [f2,f3,f4,f7,f6,f6,f7,f4,f3,f43]
private def f45 : F := ⟨0,0,0,0,0,0⟩
private def f46 : F := ⟨4,1,1,0,0,0⟩
private def f47 : F := ⟨1,1,1,0,0,0⟩
private def f48 : F := ⟨2,0,1,0,0,0⟩
private def r49 : List F := [f45,f45,f45,f45,f46,f47,f2,f45,f45,f48]
private theorem s0 : Safe r42 r44 r49 3 := checks_sound t0 (by decide +kernel)
private def f50 : F := ⟨4,1,-2,0,0,0⟩
private def f51 : F := ⟨-2,-1,2,0,0,0⟩
private def p52 : Plan := ⟨[((0,9),f2),((1,9),f3),((2,9),f4),((3,9),f5),((3,8),f4),((4,8),f6),((5,7),f4),((5,6),f51)],6,f50⟩
private def d53 : Dual := (1,[(7,1)])
private def d54 : Dual := (1,[(2,1)])
private def v55 : List Dual := [d53,d12,d54,d12,d30,d12,d11,d13,d54,d12]
private def f56 : F := ⟨3,1,-2,0,0,0⟩
private def f57 : F := ⟨-6,-2,5,0,0,0⟩
private def f58 : F := ⟨-2,1,0,0,0,0⟩
private def p59 : Plan := ⟨[((0,9),f2),((1,9),f50),((1,8),f57),((2,8),f50),((2,7),f58),((3,7),f5),((4,6),f5),((4,5),f18)],5,f5⟩
private def d60 : Dual := (1,[(2,1),(3,1),(6,2)])
private def d61 : Dual := (1,[(2,1),(5,2)])
private def d62 : Dual := (1,[(5,2),(6,1)])
private def d63 : Dual := (1,[(0,1),(5,1)])
private def d64 : Dual := (1,[(2,1),(3,1)])
private def v65 : List Dual := [d13,d60,d13,d61,d10,d10,d62,d12,d63,d64]
private def f66 : F := ⟨2,4,-4,0,0,0⟩
private def f67 : F := ⟨-5,-1,3,0,0,0⟩
private def p68 : Plan := ⟨[((0,9),f2),((1,9),f5),((1,8),f66),((2,8),f5),((2,7),f57),((3,7),f50),((4,6),f50),((4,5),f67)],5,f50⟩
private def d69 : Dual := (1,[(5,4)])
private def d70 : Dual := (1,[(2,2),(5,1)])
private def v71 : List Dual := [d10,d69,d10,d60,d13,d13,d70,d11,d64,d63]
private def f72 : F := ⟨-2,-1,3,0,0,0⟩
private def f73 : F := ⟨2,2,-2,0,0,0⟩
private def p74 : Plan := ⟨[((0,9),f2),((1,8),f72),((2,7),f73),((3,6),f5),((4,5),f19)],5,f45⟩
private def d75 : Dual := (1,[(4,1),(6,2)])
private def d76 : Dual := (1,[(5,2)])
private def v77 : List Dual := [d75,d76,d10,d53,d11,d13]
private def p78 : Plan := ⟨[((0,9),f2),((1,8),f19),((2,7),f72),((3,6),f5),((4,5),f73)],5,f45⟩
private def v79 : List Dual := [d53,d75,d10,d76]
private def t1 : Tree := (.step p52 v55 (.cut f56 (.step p59 v65 (.step p68 v71 (.endAt d39))) (.step p74 v77 (.step p78 v79 (.endAt d39)))))
private def f80 : F := ⟨-3,-1,2,0,0,0⟩
private def r81 : List F := [f50,f80,f0,f5,f40,f41,f17,f6]
private theorem s1 : Safe r81 r44 r49 3 := checks_sound t1 (by decide +kernel)
private def f82 : F := ⟨-6,-3,4,0,0,0⟩
private def f83 : F := ⟨-7,-3,4,0,0,0⟩
private def f84 : F := ⟨-8,-2,3,0,0,0⟩
private def f85 : F := ⟨-11,-1,2,0,0,0⟩
private def f86 : F := ⟨-12,-1,2,0,0,0⟩
private def f87 : F := ⟨-15,-5,6,0,0,0⟩
private def f88 : F := ⟨-16,-5,6,0,0,0⟩
private def f89 : F := ⟨-4,-1,2,0,0,0⟩
private def f90 : F := ⟨4,2,-2,0,0,0⟩
private def f91 : F := ⟨7,0,0,0,0,0⟩
private def f92 : F := ⟨4,4,-4,0,0,0⟩
private def f93 : F := ⟨-8,-5,6,0,0,0⟩
private def p94 : Plan := ⟨[((0,9),f2),((1,9),f89),((1,8),f90),((2,8),f91),((3,8),f92),((4,8),f87),((4,7),f91),((4,6),f73),((5,6),f73)],5,f93⟩
private def d95 : Dual := (1,[(11,2)])
private def d96 : Dual := (1,[(11,4)])
private def d97 : Dual := (1,[(4,1),(9,3)])
private def v98 : List Dual := [d53,d95,d96,d13,d95,d95,d97]
private def f99 : F := ⟨-13,-3,4,0,0,0⟩
private def f100 : F := ⟨17,7,-8,0,0,0⟩
private def f101 : F := ⟨-23,-10,12,0,0,0⟩
private def p102 : Plan := ⟨[((0,9),f2),((1,9),f89),((1,8),f90),((2,8),f91),((3,8),f92),((4,7),f91),((4,6),f99),((5,6),f100)],5,f101⟩
private def d103 : Dual := (3,[(1,2),(2,1),(11,2)])
private def d104 : Dual := (1,[(0,1),(11,2)])
private def d105 : Dual := (1,[(2,1),(3,1),(9,8)])
private def v106 : List Dual := [d53,d95,d96,d103,d104,d105,d11,d13]
private def f107 : F := ⟨15,5,-6,0,0,0⟩
private def p108 : Plan := ⟨[((0,9),f2),((1,9),f89),((1,8),f90),((2,8),f91),((3,8),f85),((3,7),f107),((4,7),f93),((4,6),f73),((5,6),f73)],5,f93⟩
private def d109 : Dual := (1,[(10,2)])
private def d110 : Dual := (3,[(2,1),(3,2),(8,10)])
private def d111 : Dual := (1,[(3,1),(8,3)])
private def v112 : List Dual := [d9,d109,d11,d13,d110,d109,d109,d111]
private def f113 : F := ⟨3,-4,4,0,0,0⟩
private def f114 : F := ⟨-9,1,0,0,0,0⟩
private def f115 : F := ⟨13,3,-4,0,0,0⟩
private def f116 : F := ⟨-19,-6,8,0,0,0⟩
private def p117 : Plan := ⟨[((0,9),f2),((1,9),f89),((1,8),f90),((2,8),f91),((3,7),f92),((4,7),f113),((4,6),f114),((5,6),f115)],5,f116⟩
private def d118 : Dual := (1,[(9,2)])
private def d119 : Dual := (1,[(9,4)])
private def d120 : Dual := (1,[(7,2),(8,2)])
private def d121 : Dual := (3,[(1,2),(2,1),(9,7)])
private def d122 : Dual := (1,[(0,1),(9,2)])
private def d123 : Dual := (1,[(1,1),(2,1),(7,3)])
private def v124 : List Dual := [d30,d118,d119,d120,d121,d122,d123,d11,d13]
private def t2 : Tree := (.cut f86 (.cut f87 (.cut f88 (.step p94 v98 (.endAt d39)) (.step p102 v106 (.endAt d39))) (.step p108 v112 (.endAt d39))) (.step p117 v124 (.endAt d39)))
private def f125 : F := ⟨-5,-1,2,0,0,0⟩
private def r126 : List F := [f85,f84,f83,f82,f125,f80,f0,f5,f40,f41,f17,f6]
private def r127 : List F := [f2,f19,f91,f92,f82,f82,f92,f91,f19,f80]
private theorem s2 : Safe r126 r127 r49 1 := checks_sound t2 (by decide +kernel)
private def f128 : F := ⟨-9,-5,6,0,0,0⟩
private def f129 : F := ⟨11,1,-2,0,0,0⟩
private def p130 : Plan := ⟨[((0,9),f2),((1,9),f89),((1,8),f90),((2,8),f89),((2,7),f129),((3,7),f92),((4,7),f93),((4,6),f73),((5,6),f73)],5,f93⟩
private def d131 : Dual := (1,[(2,1),(7,3)])
private def v132 : List Dual := [d30,d118,d30,d11,d119,d13,d118,d118,d131]
private def f133 : F := ⟨16,10,-12,0,0,0⟩
private def p134 : Plan := ⟨[((0,9),f2),((1,9),f89),((1,8),f90),((2,8),f89),((2,7),f129),((3,7),f92),((4,6),f82),((5,6),f82)],6,f133⟩
private def d135 : Dual := (1,[(0,2)])
private def v136 : List Dual := [d30,d118,d30,d11,d119,d10,d10,d135,d131,d13]
private def t3 : Tree := (.cut f128 (.step p130 v132 (.endAt d39)) (.step p134 v136 (.endAt d39)))
private def f137 : F := ⟨10,1,-2,0,0,0⟩
private def r138 : List F := [f137,f84,f83,f82,f125,f80,f0,f5,f40,f41,f17,f6]
private theorem s3 : Safe r138 r127 r49 1 := checks_sound t3 (by decide +kernel)
private def r139 : List F := [f84,f83,f82,f125,f80,f0,f5,f40,f41,f17,f6]
private theorem s4 : Safe r139 r127 r49 1 := safeCut f85 s2 s3
private def f140 : F := ⟨6,1,-1,0,0,0⟩
private def f141 : F := ⟨-7,-2,3,0,0,0⟩
private def p142 : Plan := ⟨[((0,9),f2),((1,9),f89),((1,8),f140),((2,8),f73),((3,8),f5),((4,8),f141),((4,7),f73),((4,6),f5),((4,5),f90)],5,f89⟩
private def d143 : Dual := (1,[(7,2)])
private def d144 : Dual := (2,[(3,1),(4,1)])
private def v145 : List Dual := [d10,d53,d143,d30,d13,d143,d30,d143,d144]
private def r146 : List F := [f2,f48,f73,f5,f19,f19,f5,f73,f48,f80]
private theorem s5 : Safe r139 r146 r49 2 := safeMove p142 v145 (by decide +kernel) s4
private def f147 : F := ⟨-3,0,1,0,0,0⟩
private def f148 : F := ⟨3,1,-1,0,0,0⟩
private def p149 : Plan := ⟨[((0,9),f2),((1,9),f89),((1,8),f140),((2,8),f73),((3,8),f5),((4,7),f73),((4,6),f5),((4,5),f147)],5,f148⟩
private def d150 : Dual := (2,[(3,1),(4,1),(7,2)])
private def d151 : Dual := (1,[(1,1),(7,1)])
private def v152 : List Dual := [d10,d53,d143,d30,d143,d30,d150,d53,d151,d13]
private def f153 : F := ⟨-10,-2,4,0,0,0⟩
private def f154 : F := ⟨4,-1,1,0,0,0⟩
private def f155 : F := ⟨1,3,-3,0,0,0⟩
private def p156 : Plan := ⟨[((0,9),f2),((1,9),f148),((1,8),f153),((2,8),f148),((2,7),f154),((3,7),f148),((3,6),f155),((4,6),f5),((5,6),f5)],6,f155⟩
private def d157 : Dual := (1,[(2,1),(3,1),(7,2)])
private def d158 : Dual := (1,[(7,3)])
private def v159 : List Dual := [d53,d157,d53,d9,d53,d158,d30,d30,d158]
private def t6 : Tree := (.step p149 v152 (.step p156 v159 (.endAt d39)))
private def f160 : F := ⟨7,2,-3,0,0,0⟩
private def r161 : List F := [f160,f83,f82,f125,f80,f0,f5,f40,f41,f17,f6]
private theorem s6 : Safe r161 r146 r49 2 := checks_sound t6 (by decide +kernel)
private def r162 : List F := [f83,f82,f125,f80,f0,f5,f40,f41,f17,f6]
private theorem s7 : Safe r162 r146 r49 2 := safeCut f84 s5 s6
private def p163 : Plan := ⟨[((0,9),f2),((1,9),f89),((1,8),f140),((2,8),f73),((3,7),f5),((4,7),f155),((4,6),f5),((4,5),f51)],5,f73⟩
private def d164 : Dual := (1,[(6,2)])
private def d165 : Dual := (1,[(6,3)])
private def v166 : List Dual := [d54,d9,d164,d12,d165,d12,d10,d164,d11,d13]
private def f167 : F := ⟨-8,-4,6,0,0,0⟩
private def f168 : F := ⟨5,-2,2,0,0,0⟩
private def f169 : F := ⟨0,4,-4,0,0,0⟩
private def p170 : Plan := ⟨[((0,9),f2),((1,9),f73),((1,8),f167),((2,8),f73),((2,7),f168),((3,7),f73),((3,6),f155),((4,6),f5),((5,6),f5)],6,f169⟩
private def d171 : Dual := (2,[(2,3),(3,1),(4,4)])
private def d172 : Dual := (1,[(6,4)])
private def v173 : List Dual := [d164,d171,d164,d76,d164,d165,d12,d12,d172]
private def t8 : Tree := (.step p163 v166 (.step p170 v173 (.endAt d39)))
private def f174 : F := ⟨6,3,-4,0,0,0⟩
private def r175 : List F := [f174,f82,f125,f80,f0,f5,f40,f41,f17,f6]
private theorem s8 : Safe r175 r146 r49 2 := checks_sound t8 (by decide +kernel)
private def r176 : List F := [f82,f125,f80,f0,f5,f40,f41,f17,f6]
private theorem s9 : Safe r176 r146 r49 2 := safeCut f83 s7 s8
private def p177 : Plan := ⟨[((0,9),f2),((1,9),f89),((1,8),f140),((2,8),f89),((2,7),f174),((3,7),f5),((4,6),f5),((4,5),f18)],5,f5⟩
private def d178 : Dual := (1,[(1,1),(5,1)])
private def d179 : Dual := (1,[(0,1),(3,3)])
private def v180 : List Dual := [d11,d30,d11,d13,d10,d10,d62,d12,d178,d179]
private def f181 : F := ⟨-6,2,0,0,0,0⟩
private def f182 : F := ⟨11,3,-5,0,0,0⟩
private def p183 : Plan := ⟨[((0,9),f2),((1,9),f5),((1,8),f181),((2,8),f5),((2,7),f140),((3,7),f89),((4,6),f89),((4,5),f182)],5,f89⟩
private def d184 : Dual := (2,[(1,1),(2,3),(5,8)])
private def d185 : Dual := (1,[(0,2),(3,3)])
private def d186 : Dual := (2,[(1,1),(2,1)])
private def v187 : List Dual := [d10,d184,d10,d30,d11,d11,d185,d186,d179,d178]
private def t10 : Tree := (.step p177 v180 (.step p183 v187 (.endAt d39)))
private def f188 : F := ⟨5,3,-4,0,0,0⟩
private def r189 : List F := [f188,f125,f80,f0,f5,f40,f41,f17,f6]
private theorem s10 : Safe r189 r146 r49 2 := checks_sound t10 (by decide +kernel)
private def r190 : List F := [f125,f80,f0,f5,f40,f41,f17,f6]
private theorem s11 : Safe r190 r146 r49 2 := safeCut f82 s9 s10
private def p191 : Plan := ⟨[((0,9),f2),((1,9),f3),((2,9),f4),((3,9),f5),((3,8),f4),((4,8),f6),((5,7),f4),((5,6),f7)],5,f89⟩
private def d192 : Dual := (2,[(0,1),(1,1)])
private def v193 : List Dual := [d53,d12,d54,d12,d30,d12,d192,d54,d12]
private theorem s12 : Safe r190 r44 r49 3 := safeMove p191 v193 (by decide +kernel) s11
private def r194 : List F := [f80,f0,f5,f40,f41,f17,f6]
private theorem s13 : Safe r194 r44 r49 3 := safeCut f50 s1 s12
private def r195 : List F := [f0,f5,f40,f41,f17,f6]
private theorem s14 : Safe r195 r44 r49 3 := safeCut f1 s0 s13
private def f196 : F := ⟨-1,-1,2,0,0,0⟩
private def p197 : Plan := ⟨[((0,9),f2),((1,9),f3),((2,9),f4),((3,8),f7),((4,8),f41),((4,7),f2),((5,7),f40),((5,6),f196)],6,f56⟩
private def d198 : Dual := (1,[(1,1),(3,1)])
private def v199 : List Dual := [d53,d12,d11,d54,d198,d13,d10,d54]
private def f200 : F := ⟨-4,-2,5,0,0,0⟩
private def p201 : Plan := ⟨[((0,9),f2),((1,9),f56),((1,8),f200),((2,8),f56),((2,7),f58),((3,7),f2),((4,6),f2),((4,5),f6)],5,f2⟩
private def d202 : Dual := (1,[(2,1),(4,2),(6,2)])
private def d203 : Dual := (1,[(3,1),(6,1)])
private def v204 : List Dual := [d13,d202,d13,d203,d9,d13,d31]
private def f205 : F := ⟨-4,0,2,0,0,0⟩
private def p206 : Plan := ⟨[((0,9),f2),((1,9),f2),((1,8),f4),((2,8),f2),((2,7),f200),((3,7),f56),((4,6),f56),((4,5),f205)],5,f56⟩
private def d207 : Dual := (1,[(2,1),(6,1)])
private def v208 : List Dual := [d30,d202,d13,d13,d207,d11,d31,d13]
private def d209 : Dual := (1,[(12,1)])
private def f210 : F := ⟨-1,-1,3,0,0,0⟩
private def f211 : F := ⟨1,2,-2,0,0,0⟩
private def p212 : Plan := ⟨[((0,9),f2),((1,8),f210),((2,7),f211),((3,6),f2),((4,5),f3)],5,f45⟩
private def d213 : Dual := (1,[(4,1),(6,1),(8,1)])
private def d214 : Dual := (1,[(8,1)])
private def v215 : List Dual := [d213,d76,d214,d11,d13]
private def p216 : Plan := ⟨[((0,9),f2),((1,8),f3),((2,7),f210),((3,6),f2),((4,5),f211)],5,f45⟩
private def v217 : List Dual := [d214,d213,d76]
private def t15 : Tree := (.step p197 v199 (.cut f1 (.step p201 v204 (.step p206 v208 (.endAt d209))) (.step p212 v215 (.step p216 v217 (.endAt d209)))))
private def f218 : F := ⟨-1,1,-1,0,0,0⟩
private def r219 : List F := [f56,f147,f218,f5,f40,f41,f17,f6]
private theorem s15 : Safe r219 r44 r49 3 := checks_sound t15 (by decide +kernel)
private def f220 : F := ⟨-4,-3,4,0,0,0⟩
private def f221 : F := ⟨-5,-3,4,0,0,0⟩
private def f222 : F := ⟨-9,-2,3,0,0,0⟩
private def f223 : F := ⟨-10,-2,3,0,0,0⟩
private def f224 : F := ⟨-11,-6,7,0,0,0⟩
private def f225 : F := ⟨-12,-6,7,0,0,0⟩
private def f226 : F := ⟨-5,-5,6,0,0,0⟩
private def p227 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f148),((2,8),f140),((3,8),f66),((4,8),f224),((4,7),f140),((4,6),f211),((5,6),f211)],5,f226⟩
private def d228 : Dual := (1,[(11,1)])
private def d229 : Dual := (2,[(3,1),(4,1),(10,5)])
private def v230 : List Dual := [d53,d228,d228,d96,d13,d228,d95,d95,d229]
private def f231 : F := ⟨-10,-4,5,0,0,0⟩
private def f232 : F := ⟨12,8,-9,0,0,0⟩
private def f233 : F := ⟨-16,-11,13,0,0,0⟩
private def p234 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f148),((2,8),f140),((3,8),f66),((4,7),f140),((4,6),f231),((5,6),f232)],5,f233⟩
private def d235 : Dual := (5,[(1,3),(2,2),(9,2)])
private def d236 : Dual := (5,[(1,3),(2,7),(10,23)])
private def v237 : List Dual := [d53,d228,d228,d96,d228,d235,d104,d236,d11,d13]
private def f238 : F := ⟨11,6,-7,0,0,0⟩
private def p239 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f148),((2,8),f140),((3,8),f222),((3,7),f238),((4,7),f226),((4,6),f211),((5,6),f211)],5,f226⟩
private def d240 : Dual := (1,[(10,1)])
private def d241 : Dual := (1,[(2,1),(9,3)])
private def d242 : Dual := (2,[(2,1),(3,1),(9,5)])
private def v243 : List Dual := [d9,d240,d240,d11,d13,d241,d109,d109,d242]
private def f244 : F := ⟨4,-3,3,0,0,0⟩
private def f245 : F := ⟨-8,0,1,0,0,0⟩
private def f246 : F := ⟨10,4,-5,0,0,0⟩
private def f247 : F := ⟨-14,-7,9,0,0,0⟩
private def p248 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f148),((2,8),f140),((3,7),f66),((4,7),f244),((4,6),f245),((5,6),f246)],5,f247⟩
private def d249 : Dual := (1,[(9,1)])
private def d250 : Dual := (1,[(8,3)])
private def d251 : Dual := (2,[(1,3),(2,1),(8,5)])
private def v252 : List Dual := [d30,d249,d249,d119,d250,d131,d122,d251,d11,d13]
private def t16 : Tree := (.cut f223 (.cut f224 (.cut f225 (.step p227 v230 (.endAt d39)) (.step p234 v237 (.endAt d39))) (.step p239 v243 (.endAt d39))) (.step p248 v252 (.endAt d39)))
private def r253 : List F := [f222,f82,f221,f220,f89,f147,f218,f5,f40,f41,f17,f6]
private def r254 : List F := [f2,f3,f140,f66,f220,f220,f66,f140,f3,f51]
private theorem s16 : Safe r253 r254 r49 1 := checks_sound t16 (by decide +kernel)
private def f255 : F := ⟨9,2,-3,0,0,0⟩
private def f256 : F := ⟨10,10,-12,0,0,0⟩
private def p257 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f148),((2,8),f80),((2,7),f255),((3,7),f66),((4,6),f220),((5,6),f220)],6,f256⟩
private def d258 : Dual := (1,[(1,2),(7,6)])
private def d259 : Dual := (1,[(1,1),(7,3)])
private def v260 : List Dual := [d30,d249,d30,d11,d119,d10,d10,d258,d13,d259]
private def f261 : F := ⟨5,5,-6,0,0,0⟩
private def p262 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f148),((2,8),f80),((2,7),f255),((3,7),f80),((3,6),f261),((4,6),f220),((5,6),f220)],6,f261⟩
private def v263 : List Dual := [d30,d249,d30,d11,d30,d13,d10,d10,d259]
private def t17 : Tree := (.cut f226 (.step p257 v260 (.endAt d39)) (.step p262 v263 (.endAt d39)))
private def f264 : F := ⟨8,2,-3,0,0,0⟩
private def r265 : List F := [f264,f82,f221,f220,f89,f147,f218,f5,f40,f41,f17,f6]
private theorem s17 : Safe r265 r254 r49 1 := checks_sound t17 (by decide +kernel)
private def r266 : List F := [f82,f221,f220,f89,f147,f218,f5,f40,f41,f17,f6]
private theorem s18 : Safe r266 r254 r49 1 := safeCut f222 s16 s17
private def f267 : F := ⟨5,1,-1,0,0,0⟩
private def p268 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f267),((2,8),f211),((3,8),f2),((4,8),f221),((4,7),f211),((4,6),f2),((4,5),f148)],5,f80⟩
private def d269 : Dual := (2,[(3,1),(4,1),(6,1)])
private def v270 : List Dual := [d10,d53,d143,d13,d143,d53,d269]
private def r271 : List F := [f2,f48,f211,f2,f3,f3,f2,f211,f48,f51]
private theorem s19 : Safe r266 r271 r49 2 := safeMove p268 v270 (by decide +kernel) s18
private def f272 : F := ⟨-2,-2,3,0,0,0⟩
private def p273 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f267),((2,8),f211),((3,8),f2),((4,7),f211),((4,6),f2),((4,5),f272)],5,f73⟩
private def v274 : List Dual := [d10,d53,d143,d143,d203,d143,d11,d13]
private def f275 : F := ⟨-7,-5,7,0,0,0⟩
private def f276 : F := ⟨0,2,-2,0,0,0⟩
private def p277 : Plan := ⟨[((0,9),f2),((1,9),f73),((1,8),f275),((2,8),f73),((2,7),f154),((3,7),f73),((3,6),f276),((4,6),f2),((5,6),f2)],6,f276⟩
private def d278 : Dual := (2,[(2,3),(3,1)])
private def d279 : Dual := (1,[(5,1),(7,1)])
private def v280 : List Dual := [d143,d278,d143,d9,d143,d279,d143]
private def t20 : Tree := (.step p273 v274 (.step p277 v280 (.endAt d39)))
private def r281 : List F := [f188,f221,f220,f89,f147,f218,f5,f40,f41,f17,f6]
private theorem s20 : Safe r281 r271 r49 2 := checks_sound t20 (by decide +kernel)
private def r282 : List F := [f221,f220,f89,f147,f218,f5,f40,f41,f17,f6]
private theorem s21 : Safe r282 r271 r49 2 := safeCut f82 s19 s20
private def f283 : F := ⟨-1,-2,3,0,0,0⟩
private def p284 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f267),((2,8),f211),((3,7),f2),((4,7),f276),((4,6),f2),((4,5),f283)],5,f211⟩
private def d285 : Dual := (1,[(4,1),(6,1)])
private def d286 : Dual := (2,[(2,1),(3,1),(5,3)])
private def v287 : List Dual := [d54,d9,d164,d285,d286,d164,d11,d13]
private def f288 : F := ⟨-5,-5,7,0,0,0⟩
private def f289 : F := ⟨5,-1,1,0,0,0⟩
private def f290 : F := ⟨-1,2,-2,0,0,0⟩
private def p291 : Plan := ⟨[((0,9),f2),((1,9),f211),((1,8),f288),((2,8),f211),((2,7),f289),((3,7),f211),((3,6),f276),((4,6),f2),((5,6),f2)],6,f290⟩
private def d292 : Dual := (2,[(1,1),(2,3),(5,4)])
private def v293 : List Dual := [d164,d292,d164,d30,d164,d285,d285]
private def t22 : Tree := (.step p284 v287 (.step p291 v293 (.endAt d39)))
private def f294 : F := ⟨4,3,-4,0,0,0⟩
private def r295 : List F := [f294,f220,f89,f147,f218,f5,f40,f41,f17,f6]
private theorem s22 : Safe r295 r271 r49 2 := checks_sound t22 (by decide +kernel)
private def r296 : List F := [f220,f89,f147,f218,f5,f40,f41,f17,f6]
private theorem s23 : Safe r296 r271 r49 2 := safeCut f221 s21 s22
private def p297 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f267),((2,8),f80),((2,7),f294),((3,7),f2),((4,7),f89),((4,6),f2),((4,5),f148)],5,f80⟩
private def d298 : Dual := (2,[(2,1),(3,1),(5,1)])
private def v299 : List Dual := [d54,d9,d54,d11,d13,d9,d298]
private def p300 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f148),((2,8),f80),((2,7),f255),((3,7),f80),((3,6),f89),((4,6),f188)],5,f188⟩
private def d301 : Dual := (1,[(0,2),(5,2)])
private def d302 : Dual := (1,[(1,2),(5,2)])
private def v303 : List Dual := [d54,d9,d54,d178,d54,d13,d11,d11,d301,d302]
private def d304 : Dual := (4,[(16,1),(20,1)])
private def p305 : Plan := ⟨[((0,9),f2),((1,9),f80),((1,8),f267),((2,8),f80),((2,7),f294),((3,7),f2),((4,6),f2),((4,5),f6)],5,f2⟩
private def v306 : List Dual := [d54,d9,d54,d11,d53,d54,d13]
private def f307 : F := ⟨8,4,-6,0,0,0⟩
private def p308 : Plan := ⟨[((0,9),f2),((1,9),f2),((1,8),f67),((2,8),f2),((2,7),f267),((3,7),f80),((4,6),f80),((4,5),f307)],5,f80⟩
private def d309 : Dual := (2,[(2,1),(3,3),(5,1)])
private def d310 : Dual := (1,[(0,1),(1,1)])
private def v311 : List Dual := [d309,d9,d54,d54,d310,d298,d13,d54]
private def t24 : Tree := (.cut f125 (.step p297 v299 (.step p300 v303 (.endAt d304))) (.step p305 v306 (.step p308 v311 (.endAt d209))))
private def f312 : F := ⟨3,3,-4,0,0,0⟩
private def r313 : List F := [f312,f89,f147,f218,f5,f40,f41,f17,f6]
private theorem s24 : Safe r313 r271 r49 2 := checks_sound t24 (by decide +kernel)
private def r314 : List F := [f89,f147,f218,f5,f40,f41,f17,f6]
private theorem s25 : Safe r314 r271 r49 2 := safeCut f220 s23 s24
private def p315 : Plan := ⟨[((0,9),f2),((1,9),f3),((2,9),f4),((3,8),f7),((4,8),f41),((4,7),f2),((5,7),f40),((5,6),f7)],5,f80⟩
private def d316 : Dual := (2,[(0,1),(1,1),(3,1)])
private def v317 : List Dual := [d53,d12,d11,d54,d316,d10,d54]
private theorem s26 : Safe r314 r44 r49 3 := safeMove p315 v317 (by decide +kernel) s25
private def r318 : List F := [f147,f218,f5,f40,f41,f17,f6]
private theorem s27 : Safe r318 r44 r49 3 := safeCut f56 s15 s26
private def p319 : Plan := ⟨[((0,9),f2),((1,9),f3),((2,9),f4),((3,8),f7),((4,7),f6),((5,7),f6)],6,f7⟩
private def d320 : Dual := (1,[(0,2),(1,1)])
private def d321 : Dual := (1,[(2,1),(4,2)])
private def v322 : List Dual := [d9,d10,d12,d12,d320,d321,d12,d13,d54,d11]
private def f323 : F := ⟨3,0,-1,0,0,0⟩
private def p324 : Plan := ⟨[((1,9),f16),((1,8),f6),((2,8),f2),((2,7),f58),((3,7),f6),((4,7),f323),((4,6),f6)],5,f7⟩
private def v325 : List Dual := [d12,d14,d12,d13,d12]
private def f326 : F := ⟨-2,0,2,0,0,0⟩
private def f327 : F := ⟨4,0,-1,0,0,0⟩
private def f328 : F := ⟨-3,1,1,0,0,0⟩
private def p329 : Plan := ⟨[((1,9),f7),((1,8),f2),((2,8),f326),((3,7),f327),((4,6),f328)],5,f328⟩
private def d330 : Dual := (1,[(3,1),(4,2)])
private def d331 : Dual := (1,[(4,1),(5,1)])
private def d332 : Dual := (1,[(0,3),(2,1)])
private def d333 : Dual := (1,[(1,1),(4,3)])
private def d334 : Dual := (1,[(4,3)])
private def d335 : Dual := (1,[(0,3)])
private def d336 : Dual := (1,[(4,2)])
private def v337 : List Dual := [d285,d13,d330,d331,d332,d333,d334,d335,d135,d336]
private def d338 : Dual := (2,[(2,1)])
private def t28 : Tree := (.step p319 v322 (.step p324 v325 (.step p329 v337 (.endAt d338))))
private def f339 : F := ⟨2,0,-1,0,0,0⟩
private def r340 : List F := [f339,f218,f5,f40,f41,f17,f6]
private theorem s28 : Safe r340 r44 r49 3 := checks_sound t28 (by decide +kernel)
private def r341 : List F := [f218,f5,f40,f41,f17,f6]
private theorem s29 : Safe r341 r44 r49 3 := safeCut f147 s27 s28
private def r342 : List F := [f5,f40,f41,f17,f6]
theorem closed : Safe r342 r44 r49 3 := safeCut f0 s14 s29
end FiveCert.Chamber.Replay.Gap15Run14Part1

namespace FiveCert.Chamber.Replay.Gap15Run14Part2
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,-1,2,0,0,0⟩
private def f1 : F := ⟨-2,-1,2,0,0,0⟩
private def f2 : F := ⟨4,0,-1,0,0,0⟩
private def f3 : F := ⟨1,0,0,0,0,0⟩
private def f4 : F := ⟨0,0,1,0,0,0⟩
private def f5 : F := ⟨2,0,0,0,0,0⟩
private def f6 : F := ⟨-1,1,-1,0,0,0⟩
private def f7 : F := ⟨0,1,-1,0,0,0⟩
private def f8 : F := ⟨-2,0,1,0,0,0⟩
private def p9 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f5),((2,8),f6),((3,8),f5),((4,8),f0),((4,7),f7),((5,7),f3),((5,6),f8)],6,f2⟩
private def d10 : Dual := (1,[(9,1)])
private def d11 : Dual := (1,[(5,1)])
private def d12 : Dual := (1,[(1,1)])
private def d13 : Dual := (2,[(5,1),(6,1)])
private def d14 : Dual := (1,[(2,1),(5,1)])
private def d15 : Dual := (1,[(0,1)])
private def v16 : List Dual := [d10,d11,d12,d13,d14,d15]
private def f17 : F := ⟨-2,0,2,0,0,0⟩
private def f18 : F := ⟨3,0,0,0,0,0⟩
private def f19 : F := ⟨-1,2,-2,0,0,0⟩
private def f20 : F := ⟨1,-1,2,0,0,0⟩
private def f21 : F := ⟨0,0,0,0,0,0⟩
private def p22 : Plan := ⟨[((0,9),f3),((1,8),f17),((2,7),f18),((3,6),f19),((4,5),f20)],5,f21⟩
private def d23 : Dual := (1,[(7,1),(9,1)])
private def d24 : Dual := (1,[(5,1),(6,1)])
private def d25 : Dual := (1,[(3,1)])
private def d26 : Dual := (1,[(1,1),(5,1)])
private def v27 : List Dual := [d23,d24,d25,d15,d26]
private def p28 : Plan := ⟨[((0,9),f3),((1,8),f20),((2,7),f17),((3,6),f19),((4,5),f18)],5,f21⟩
private def v29 : List Dual := [d25,d23,d24]
private def d30 : Dual := (1,[(18,1)])
private def t0 : Tree := (.step p9 v16 (.step p22 v27 (.step p28 v29 (.endAt d30))))
private def f31 : F := ⟨0,-1,2,0,0,0⟩
private def f32 : F := ⟨-2,1,-1,0,0,0⟩
private def f33 : F := ⟨-1,1,0,0,0,0⟩
private def f34 : F := ⟨-1,0,1,0,0,0⟩
private def r35 : List F := [f2,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private def f36 : F := ⟨1,1,-1,0,0,0⟩
private def f37 : F := ⟨3,0,1,0,0,0⟩
private def r38 : List F := [f3,f4,f36,f5,f34,f34,f5,f36,f4,f37]
private def f39 : F := ⟨4,1,1,0,0,0⟩
private def f40 : F := ⟨1,1,1,0,0,0⟩
private def f41 : F := ⟨2,0,1,0,0,0⟩
private def r42 : List F := [f21,f21,f21,f21,f39,f40,f3,f21,f21,f41]
private theorem s0 : Safe r35 r38 r42 3 := checks_sound t0 (by decide +kernel)
private def f43 : F := ⟨-7,0,1,0,0,0⟩
private def f44 : F := ⟨-8,0,1,0,0,0⟩
private def f45 : F := ⟨-6,-2,3,0,0,0⟩
private def f46 : F := ⟨-7,-2,3,0,0,0⟩
private def f47 : F := ⟨-5,1,-1,0,0,0⟩
private def f48 : F := ⟨-6,1,-1,0,0,0⟩
private def f49 : F := ⟨-4,-3,4,0,0,0⟩
private def f50 : F := ⟨-5,-3,4,0,0,0⟩
private def f51 : F := ⟨-10,-3,4,0,0,0⟩
private def f52 : F := ⟨-11,-3,4,0,0,0⟩
private def f53 : F := ⟨13,-2,2,0,0,0⟩
private def f54 : F := ⟨12,-2,2,0,0,0⟩
private def f55 : F := ⟨6,-2,3,0,0,0⟩
private def f56 : F := ⟨-15,3,-3,0,0,0⟩
private def f57 : F := ⟨10,1,-1,0,0,0⟩
private def f58 : F := ⟨6,0,0,0,0,0⟩
private def f59 : F := ⟨-7,2,-2,0,0,0⟩
private def f60 : F := ⟨-20,2,-1,0,0,0⟩
private def p61 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,8),f58),((4,8),f51),((4,7),f57),((4,6),f59),((5,6),f53)],5,f60⟩
private def d62 : Dual := (1,[(6,1),(7,2)])
private def d63 : Dual := (1,[(2,1)])
private def d64 : Dual := (3,[(7,4),(17,2)])
private def d65 : Dual := (3,[(7,5),(8,3),(17,7)])
private def v66 : List Dual := [d10,d62,d30,d63,d30,d64,d15,d65]
private def p67 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,8),f58),((4,8),f51),((4,7),f57),((4,6),f59)],5,f43⟩
private def d68 : Dual := (1,[(11,1)])
private def v69 : List Dual := [d10,d62,d30,d63,d30,d64,d68,d12,d15]
private def d70 : Dual := (51,[(16,2),(20,1),(22,2)])
private def f71 : F := ⟨-13,2,-2,0,0,0⟩
private def p72 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,8),f58),((4,8),f51),((4,7),f57),((4,6),f58),((4,5),f71)],5,f55⟩
private def d73 : Dual := (1,[(8,1)])
private def d74 : Dual := (1,[(5,1),(6,2)])
private def d75 : Dual := (1,[(17,1)])
private def v76 : List Dual := [d73,d74,d75,d12,d75,d15,d73]
private def t1 : Tree := (.cut f53 (.cut f54 (.step p61 v66 (.endAt d30)) (.step p67 v69 (.endAt d70))) (.step p72 v76 (.endAt d30)))
private def f77 : F := ⟨-5,0,1,0,0,0⟩
private def r78 : List F := [f52,f51,f50,f49,f48,f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private def f79 : F := ⟨-9,1,0,0,0,0⟩
private def f80 : F := ⟨7,-2,3,0,0,0⟩
private def r81 : List F := [f3,f79,f57,f58,f43,f43,f58,f57,f79,f80]
private theorem s1 : Safe r78 r81 r42 1 := checks_sound t1 (by decide +kernel)
private def f82 : F := ⟨23,1,-2,0,0,0⟩
private def f83 : F := ⟨22,1,-2,0,0,0⟩
private def f84 : F := ⟨-17,-1,2,0,0,0⟩
private def f85 : F := ⟨-30,-1,3,0,0,0⟩
private def p86 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,8),f58),((4,7),f57),((4,6),f84),((5,6),f82)],5,f85⟩
private def d87 : Dual := (5,[(3,1),(4,4),(6,10)])
private def d88 : Dual := (1,[(6,1),(7,2),(8,2)])
private def v89 : List Dual := [d10,d62,d30,d30,d87,d15,d88,d25,d63]
private def p90 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,8),f58),((4,7),f57),((4,6),f84)],5,f43⟩
private def v91 : List Dual := [d10,d62,d30,d30,d87,d68,d12,d15,d25,d63]
private def d92 : Dual := (49,[(16,2),(20,1),(23,1)])
private def f93 : F := ⟨-23,-1,2,0,0,0⟩
private def f94 : F := ⟨16,1,-1,0,0,0⟩
private def p95 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,8),f58),((4,7),f57),((4,6),f58),((4,5),f93)],5,f94⟩
private def v96 : List Dual := [d73,d74,d75,d75,d15,d75,d63,d12]
private def t2 : Tree := (.cut f82 (.cut f83 (.step p86 v89 (.endAt d30)) (.step p90 v91 (.endAt d92))) (.step p95 v96 (.endAt d30)))
private def f97 : F := ⟨10,3,-4,0,0,0⟩
private def r98 : List F := [f97,f51,f50,f49,f48,f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s2 : Safe r98 r81 r42 1 := checks_sound t2 (by decide +kernel)
private def r99 : List F := [f51,f50,f49,f48,f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s3 : Safe r99 r81 r42 1 := safeCut f52 s1 s2
private def f100 : F := ⟨0,-2,3,0,0,0⟩
private def p101 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,8),f49),((3,7),f97),((4,7),f100),((4,6),f59),((5,6),f53)],5,f60⟩
private def d102 : Dual := (3,[(6,4),(16,2)])
private def d103 : Dual := (3,[(6,5),(7,3),(16,7)])
private def v104 : List Dual := [d73,d74,d75,d25,d63,d73,d102,d15,d103]
private def p105 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,8),f49),((3,7),f97),((4,7),f100),((4,6),f59)],5,f43⟩
private def d106 : Dual := (1,[(10,1)])
private def v107 : List Dual := [d73,d74,d75,d25,d63,d73,d102,d106,d12,d15]
private def d108 : Dual := (39,[(16,2),(20,1),(23,2)])
private def p109 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,8),f49),((3,7),f97),((4,7),f100),((4,6),f58),((4,5),f71)],5,f55⟩
private def d110 : Dual := (1,[(7,1)])
private def d111 : Dual := (1,[(4,1),(5,2)])
private def d112 : Dual := (1,[(16,1)])
private def v113 : List Dual := [d110,d111,d112,d63,d12,d110,d15,d110]
private def t4 : Tree := (.cut f53 (.cut f54 (.step p101 v104 (.endAt d30)) (.step p105 v107 (.endAt d108))) (.step p109 v113 (.endAt d30)))
private def f114 : F := ⟨9,3,-4,0,0,0⟩
private def r115 : List F := [f114,f50,f49,f48,f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s4 : Safe r115 r81 r42 1 := checks_sound t4 (by decide +kernel)
private def r116 : List F := [f50,f49,f48,f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s5 : Safe r116 r81 r42 1 := safeCut f51 s3 s4
private def f117 : F := ⟨17,1,-2,0,0,0⟩
private def f118 : F := ⟨16,1,-2,0,0,0⟩
private def f119 : F := ⟨4,1,-1,0,0,0⟩
private def f120 : F := ⟨-11,-1,2,0,0,0⟩
private def f121 : F := ⟨-24,-1,3,0,0,0⟩
private def p122 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,7),f58),((4,7),f119),((4,6),f120),((5,6),f117)],5,f121⟩
private def d123 : Dual := (3,[(5,4),(6,6),(15,5)])
private def v124 : List Dual := [d110,d111,d112,d112,d24,d15,d123,d25,d63]
private def p125 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,7),f58),((4,7),f119),((4,6),f120)],5,f43⟩
private def v126 : List Dual := [d110,d111,d112,d112,d24,d10,d12,d15,d25,d63]
private def d127 : Dual := (37,[(16,2),(20,1),(23,1)])
private def p128 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f57),((3,7),f58),((4,7),f119),((4,6),f58),((4,5),f84)],5,f57⟩
private def d129 : Dual := (1,[(6,1)])
private def d130 : Dual := (1,[(3,1),(4,2)])
private def d131 : Dual := (1,[(15,1)])
private def v132 : List Dual := [d129,d130,d131,d131,d15,d131,d63,d12]
private def t6 : Tree := (.cut f117 (.cut f118 (.step p122 v124 (.endAt d30)) (.step p125 v126 (.endAt d127))) (.step p128 v132 (.endAt d30)))
private def f133 : F := ⟨4,3,-4,0,0,0⟩
private def r134 : List F := [f133,f49,f48,f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s6 : Safe r134 r81 r42 1 := checks_sound t6 (by decide +kernel)
private def r135 : List F := [f49,f48,f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s7 : Safe r135 r81 r42 1 := safeCut f50 s5 s6
private def p136 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f55),((2,7),f133),((3,7),f58),((4,7),f100),((4,6),f59),((5,6),f53)],5,f60⟩
private def d137 : Dual := (3,[(4,4),(14,2)])
private def d138 : Dual := (3,[(4,5),(5,3),(14,7)])
private def v139 : List Dual := [d129,d130,d129,d63,d129,d137,d15,d138]
private def p140 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f55),((2,7),f133),((3,7),f58),((4,7),f100),((4,6),f59)],5,f43⟩
private def v141 : List Dual := [d129,d130,d129,d63,d129,d137,d73,d12,d15]
private def d142 : Dual := (15,[(16,1),(25,1)])
private def p143 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f55),((2,7),f133),((3,7),f58),((4,7),f100),((4,6),f58),((4,5),f71)],5,f55⟩
private def d144 : Dual := (1,[(2,1),(3,2)])
private def v145 : List Dual := [d11,d144,d11,d12,d11,d15,d11]
private def t8 : Tree := (.cut f53 (.cut f54 (.step p136 v139 (.endAt d30)) (.step p140 v141 (.endAt d142))) (.step p143 v145 (.endAt d30)))
private def f146 : F := ⟨3,3,-4,0,0,0⟩
private def r147 : List F := [f146,f48,f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s8 : Safe r147 r81 r42 1 := checks_sound t8 (by decide +kernel)
private def r148 : List F := [f48,f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s9 : Safe r148 r81 r42 1 := safeCut f49 s7 s8
private def f149 : F := ⟨-4,0,1,0,0,0⟩
private def p150 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f19),((4,8),f45),((4,7),f18),((4,6),f119),((5,6),f47)],5,f55⟩
private def d151 : Dual := (1,[(11,1),(12,1)])
private def d152 : Dual := (1,[(12,1)])
private def v153 : List Dual := [d129,d151,d63,d152,d15,d25]
private def f154 : F := ⟨-3,0,1,0,0,0⟩
private def r155 : List F := [f3,f41,f18,f19,f20,f20,f19,f18,f41,f154]
private theorem s10 : Safe r148 r155 r42 2 := safeMove p150 v153 (by decide +kernel) s9
private def p156 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f19),((4,8),f45),((4,7),f18),((4,6),f119)],5,f20⟩
private def v157 : List Dual := [d129,d151,d63,d152,d106,d12,d15]
private def f158 : F := ⟨-9,-2,3,0,0,0⟩
private def f159 : F := ⟨-10,-2,3,0,0,0⟩
private def f160 : F := ⟨-15,-2,3,0,0,0⟩
private def f161 : F := ⟨-16,-2,3,0,0,0⟩
private def f162 : F := ⟨2,-1,2,0,0,0⟩
private def f163 : F := ⟨-4,1,-1,0,0,0⟩
private def f164 : F := ⟨9,1,-1,0,0,0⟩
private def f165 : F := ⟨8,-1,1,0,0,0⟩
private def f166 : F := ⟨-15,1,0,0,0,0⟩
private def p167 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f164),((3,8),f58),((4,8),f160),((4,7),f57),((4,6),f32),((5,6),f165)],5,f166⟩
private def d168 : Dual := (1,[(14,1)])
private def d169 : Dual := (3,[(5,1),(15,2)])
private def d170 : Dual := (1,[(4,1)])
private def d171 : Dual := (3,[(5,2),(6,3),(15,7)])
private def v172 : List Dual := [d168,d11,d112,d15,d112,d169,d170,d171]
private def p173 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f164),((3,8),f58),((4,7),f57),((4,6),f84),((5,6),f82)],5,f85⟩
private def d174 : Dual := (5,[(1,3),(2,2),(5,5)])
private def d175 : Dual := (1,[(0,1),(4,1)])
private def d176 : Dual := (2,[(3,1),(5,6),(6,3)])
private def v177 : List Dual := [d168,d11,d112,d112,d174,d175,d176,d12,d15]
private def f178 : F := ⟨15,2,-3,0,0,0⟩
private def f179 : F := ⟨-5,-1,2,0,0,0⟩
private def p180 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f164),((3,8),f158),((3,7),f178),((4,7),f179),((4,6),f32),((5,6),f165)],5,f166⟩
private def d181 : Dual := (1,[(13,1)])
private def d182 : Dual := (5,[(6,2),(7,2),(10,1)])
private def d183 : Dual := (3,[(4,1),(14,2)])
private def d184 : Dual := (3,[(4,2),(5,3),(14,7)])
private def v185 : List Dual := [d181,d170,d131,d12,d15,d182,d183,d25,d184]
private def p186 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f164),((3,7),f58),((4,7),f119),((4,6),f120),((5,6),f117)],5,f121⟩
private def d187 : Dual := (1,[(3,1),(4,1)])
private def d188 : Dual := (1,[(0,1),(2,1)])
private def d189 : Dual := (3,[(3,4),(4,6),(13,5)])
private def v190 : List Dual := [d152,d25,d168,d168,d187,d188,d189,d12,d15]
private def f191 : F := ⟨9,2,-3,0,0,0⟩
private def p192 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f31),((2,7),f191),((3,7),f58),((4,7),f179),((4,6),f32),((5,6),f165)],5,f166⟩
private def d193 : Dual := (5,[(4,2),(5,2),(8,1)])
private def d194 : Dual := (3,[(2,1),(12,2)])
private def d195 : Dual := (3,[(2,2),(3,3),(12,7)])
private def v196 : List Dual := [d68,d63,d10,d15,d193,d194,d12,d195]
private def t11 : Tree := (.step p156 v157 (.cut f158 (.cut f159 (.cut f160 (.cut f161 (.step p167 v172 (.endAt d30)) (.step p173 v177 (.endAt d30))) (.step p180 v185 (.endAt d30))) (.step p186 v190 (.endAt d30))) (.step p192 v196 (.endAt d30))))
private def f197 : F := ⟨5,-1,1,0,0,0⟩
private def r198 : List F := [f197,f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s11 : Safe r198 r155 r42 2 := checks_sound t11 (by decide +kernel)
private def r199 : List F := [f47,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s12 : Safe r199 r155 r42 2 := safeCut f48 s10 s11
private def p200 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f19),((4,8),f45),((4,7),f18),((4,6),f19),((4,5),f197)],5,f149⟩
private def d201 : Dual := (1,[(10,1),(11,1)])
private def d202 : Dual := (1,[(6,1),(10,1)])
private def v203 : List Dual := [d11,d201,d12,d201,d15,d202]
private def f204 : F := ⟨5,2,-2,0,0,0⟩
private def f205 : F := ⟨-10,0,1,0,0,0⟩
private def p206 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f204),((3,8),f58),((4,8),f160),((4,7),f204),((4,6),f18),((5,6),f18)],5,f205⟩
private def d207 : Dual := (1,[(15,2)])
private def d208 : Dual := (1,[(6,1),(14,2)])
private def v209 : List Dual := [d10,d170,d207,d15,d207,d208]
private def f210 : F := ⟨-12,-2,3,0,0,0⟩
private def f211 : F := ⟨18,2,-3,0,0,0⟩
private def f212 : F := ⟨-25,-2,4,0,0,0⟩
private def p213 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f204),((3,8),f58),((4,7),f204),((4,6),f210),((5,6),f211)],5,f212⟩
private def d214 : Dual := (5,[(1,3),(2,2)])
private def d215 : Dual := (5,[(1,1),(2,9),(14,10)])
private def v216 : List Dual := [d10,d170,d207,d207,d214,d15,d215,d12,d15]
private def p217 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f204),((3,8),f158),((3,7),f178),((4,7),f205),((4,6),f18),((5,6),f18)],5,f205⟩
private def d218 : Dual := (1,[(14,2)])
private def d219 : Dual := (1,[(4,1),(13,2)])
private def d220 : Dual := (1,[(5,1),(13,2)])
private def v221 : List Dual := [d73,d25,d218,d12,d15,d219,d220]
private def f222 : F := ⟨12,2,-3,0,0,0⟩
private def f223 : F := ⟨-19,-2,4,0,0,0⟩
private def p224 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f204),((3,7),f58),((4,7),f19),((4,6),f45),((5,6),f222)],5,f223⟩
private def d225 : Dual := (1,[(13,2)])
private def d226 : Dual := (1,[(12,1),(13,1)])
private def d227 : Dual := (2,[(1,1),(3,3),(12,4)])
private def v228 : List Dual := [d110,d63,d225,d226,d25,d15,d227,d12,d15]
private def p229 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f149),((2,7),f191),((3,7),f58),((4,7),f205),((4,6),f18),((5,6),f18)],5,f205⟩
private def d230 : Dual := (1,[(2,1),(11,2)])
private def d231 : Dual := (1,[(3,1),(11,2)])
private def v232 : List Dual := [d129,d12,d129,d15,d230,d231]
private def t13 : Tree := (.step p200 v203 (.cut f158 (.cut f159 (.cut f160 (.cut f161 (.step p206 v209 (.endAt d30)) (.step p213 v216 (.endAt d30))) (.step p217 v221 (.endAt d30))) (.step p224 v228 (.endAt d30))) (.step p229 v232 (.endAt d30))))
private def f233 : F := ⟨4,-1,1,0,0,0⟩
private def r234 : List F := [f233,f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s13 : Safe r234 r155 r42 2 := checks_sound t13 (by decide +kernel)
private def r235 : List F := [f46,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s14 : Safe r235 r155 r42 2 := safeCut f47 s12 s13
private def f236 : F := ⟨1,3,-4,0,0,0⟩
private def f237 : F := ⟨0,3,-4,0,0,0⟩
private def f238 : F := ⟨0,-4,6,0,0,0⟩
private def p239 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f19),((4,7),f18),((4,6),f1),((5,6),f236)],5,f238⟩
private def d240 : Dual := (10,[(3,1),(4,1),(7,8)])
private def d241 : Dual := (1,[(3,2)])
private def v242 : List Dual := [d129,d151,d240,d15,d241,d25,d63]
private def f243 : F := ⟨1,-6,8,0,0,0⟩
private def f244 : F := ⟨0,-6,8,0,0,0⟩
private def f245 : F := ⟨-3,7,-9,0,0,0⟩
private def f246 : F := ⟨-6,-4,6,0,0,0⟩
private def f247 : F := ⟨5,6,-8,0,0,0⟩
private def f248 : F := ⟨-2,8,-10,0,0,0⟩
private def p249 : Plan := ⟨[((0,9),f3),((1,9),f238),((1,8),f245),((2,8),f238),((2,7),f133),((3,7),f58),((4,7),f246),((4,6),f247),((5,6),f243)],5,f248⟩
private def d250 : Dual := (1,[(5,2)])
private def d251 : Dual := (1,[(2,1),(3,2),(5,1)])
private def d252 : Dual := (3,[(3,1),(4,2),(13,2)])
private def d253 : Dual := (3,[(3,4),(4,2),(13,2)])
private def d254 : Dual := (1,[(3,2),(13,2)])
private def v255 : List Dual := [d250,d251,d250,d252,d250,d253,d15,d254]
private def p256 : Plan := ⟨[((0,9),f3),((1,9),f238),((1,8),f245),((2,8),f238),((2,7),f133),((3,7),f58),((4,7),f246),((4,6),f247)],5,f19⟩
private def d257 : Dual := (2,[(13,1),(14,3)])
private def v258 : List Dual := [d250,d251,d250,d252,d250,d253,d257,d12,d15]
private def d259 : Dual := (14,[(16,1),(25,2)])
private def f260 : F := ⟨-1,6,-8,0,0,0⟩
private def p261 : Plan := ⟨[((0,9),f3),((1,9),f238),((1,8),f245),((2,8),f238),((2,7),f133),((3,7),f58),((4,7),f246),((4,6),f58),((4,5),f260)],5,f238⟩
private def d262 : Dual := (1,[(4,2)])
private def d263 : Dual := (1,[(1,1),(2,2),(4,1)])
private def d264 : Dual := (3,[(2,1),(3,2),(12,2)])
private def v265 : List Dual := [d262,d263,d262,d264,d262,d15,d262]
private def p266 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f19),((4,7),f18),((4,6),f1)],5,f20⟩
private def v267 : List Dual := [d129,d151,d240,d106,d12,d15,d25,d63]
private def f268 : F := ⟨2,-3,4,0,0,0⟩
private def f269 : F := ⟨-3,5,-6,0,0,0⟩
private def p270 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f31),((2,7),f18),((3,7),f58),((4,7),f179),((4,6),f133),((5,6),f268)],5,f269⟩
private def d271 : Dual := (1,[(1,1),(3,1)])
private def d272 : Dual := (5,[(3,2),(4,2),(7,1)])
private def d273 : Dual := (3,[(1,1),(2,2),(11,2)])
private def d274 : Dual := (1,[(1,1),(11,2)])
private def v275 : List Dual := [d106,d271,d73,d272,d273,d15,d274]
private def t15 : Tree := (.cut f237 (.step p239 v242 (.cut f243 (.cut f244 (.step p249 v255 (.endAt d30)) (.step p256 v258 (.endAt d259))) (.step p261 v265 (.endAt d30)))) (.step p266 v267 (.step p270 v275 (.endAt d30))))
private def f276 : F := ⟨6,2,-3,0,0,0⟩
private def r277 : List F := [f236,f276,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s15 : Safe r277 r155 r42 2 := checks_sound t15 (by decide +kernel)
private def f278 : F := ⟨-1,-3,4,0,0,0⟩
private def f279 : F := ⟨2,2,-2,0,0,0⟩
private def p280 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f19),((4,7),f18),((4,6),f19),((4,5),f278)],5,f279⟩
private def d281 : Dual := (1,[(11,2)])
private def v282 : List Dual := [d11,d201,d201,d15,d281,d63,d12]
private def f283 : F := ⟨-5,2,-2,0,0,0⟩
private def f284 : F := ⟨-7,-5,7,0,0,0⟩
private def f285 : F := ⟨-4,2,-2,0,0,0⟩
private def p286 : Plan := ⟨[((0,9),f3),((1,9),f279),((1,8),f284),((2,8),f279),((2,7),f18),((3,7),f58),((4,7),f285),((4,6),f18),((5,6),f18)],5,f285⟩
private def d287 : Dual := (1,[(12,2)])
private def v288 : List Dual := [d287,d271,d287,d15,d281]
private def f289 : F := ⟨8,-4,4,0,0,0⟩
private def p290 : Plan := ⟨[((0,9),f3),((1,9),f279),((1,8),f284),((2,8),f279),((2,7),f18),((3,7),f58),((4,6),f19),((5,6),f19)],6,f289⟩
private def d291 : Dual := (1,[(0,2)])
private def v292 : List Dual := [d287,d271,d287,d151,d151,d291,d281,d15]
private def t16 : Tree := (.step p280 v282 (.cut f283 (.step p286 v288 (.endAt d30)) (.step p290 v292 (.endAt d30))))
private def f293 : F := ⟨-2,-3,4,0,0,0⟩
private def r294 : List F := [f293,f276,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s16 : Safe r294 r155 r42 2 := checks_sound t16 (by decide +kernel)
private def r295 : List F := [f276,f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s17 : Safe r295 r155 r42 2 := safeCut f236 s15 s16
private def r296 : List F := [f45,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s18 : Safe r296 r155 r42 2 := safeCut f46 s14 s17
private def f297 : F := ⟨-3,-2,3,0,0,0⟩
private def f298 : F := ⟨-4,-2,3,0,0,0⟩
private def p299 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f276),((4,7),f297),((4,6),f119),((5,6),f47)],5,f55⟩
private def v300 : List Dual := [d110,d11,d170,d63,d181,d15,d25]
private def f301 : F := ⟨7,-4,5,0,0,0⟩
private def p302 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f55),((2,7),f133),((3,7),f100),((4,7),f58),((4,6),f59)],5,f19⟩
private def d303 : Dual := (1,[(1,1),(2,2)])
private def d304 : Dual := (1,[(5,1),(13,1)])
private def d305 : Dual := (3,[(2,4),(13,2)])
private def d306 : Dual := (1,[(1,2),(5,1)])
private def v307 : List Dual := [d170,d303,d170,d304,d170,d305,d257,d15,d306]
private def d308 : Dual := (13,[(16,1),(20,1),(21,2)])
private def f309 : F := ⟨-7,4,-5,0,0,0⟩
private def p310 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f55),((2,7),f133),((3,7),f100),((4,7),f58),((4,6),f100),((4,5),f309)],5,f55⟩
private def v311 : List Dual := [d170,d303,d170,d304,d170,d170,d15,d170]
private def p312 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f276),((4,7),f297),((4,6),f119)],5,f20⟩
private def v313 : List Dual := [d110,d11,d170,d63,d181,d68,d12,d15]
private def p314 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f31),((2,7),f191),((3,7),f100),((4,7),f36),((4,6),f32),((5,6),f268)],5,f269⟩
private def d315 : Dual := (3,[(1,1),(12,2)])
private def d316 : Dual := (3,[(1,2),(4,3),(12,7)])
private def v317 : List Dual := [d68,d12,d10,d170,d25,d181,d315,d188,d316]
private def t19 : Tree := (.cut f48 (.step p299 v300 (.cut f301 (.step p302 v307 (.endAt d308)) (.step p310 v311 (.endAt d30)))) (.step p312 v313 (.step p314 v317 (.endAt d30))))
private def f318 : F := ⟨5,2,-3,0,0,0⟩
private def r319 : List F := [f47,f298,f297,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s19 : Safe r319 r155 r42 2 := checks_sound t19 (by decide +kernel)
private def p320 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f276),((4,7),f297),((4,6),f19),((4,5),f197)],5,f149⟩
private def d321 : Dual := (1,[(7,1),(11,1)])
private def v322 : List Dual := [d129,d170,d25,d12,d151,d15,d321]
private def f323 : F := ⟨2,4,-5,0,0,0⟩
private def p324 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f149),((2,7),f191),((3,7),f100),((4,7),f285),((4,6),f18),((5,6),f297)],5,f323⟩
private def d325 : Dual := (2,[(4,2),(12,3),(13,1)])
private def v326 : List Dual := [d110,d12,d110,d170,d25,d15,d63,d325]
private def f327 : F := ⟨1,-4,5,0,0,0⟩
private def f328 : F := ⟨-2,6,-7,0,0,0⟩
private def p329 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f149),((2,7),f191),((3,7),f100),((4,6),f19),((5,6),f327)],5,f328⟩
private def d330 : Dual := (2,[(4,2),(12,7),(13,1)])
private def v331 : List Dual := [d110,d12,d110,d170,d25,d226,d188,d330,d287,d15]
private def t20 : Tree := (.step p320 v322 (.cut f283 (.step p324 v326 (.endAt d30)) (.step p329 v331 (.endAt d30))))
private def r332 : List F := [f233,f298,f297,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s20 : Safe r332 r155 r42 2 := checks_sound t20 (by decide +kernel)
private def r333 : List F := [f298,f297,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s21 : Safe r333 r155 r42 2 := safeCut f47 s19 s20
private def f334 : F := ⟨-2,3,-4,0,0,0⟩
private def f335 : F := ⟨-3,3,-4,0,0,0⟩
private def f336 : F := ⟨3,-4,6,0,0,0⟩
private def p337 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f276),((4,6),f20),((5,6),f334)],5,f336⟩
private def v338 : List Dual := [d110,d11,d170,d106,d15,d241,d25,d63]
private def f339 : F := ⟨-9,7,-9,0,0,0⟩
private def f340 : F := ⟨-4,6,-8,0,0,0⟩
private def p341 : Plan := ⟨[((0,9),f3),((1,9),f336),((1,8),f339),((2,8),f336),((2,7),f133),((3,7),f18),((4,7),f238),((4,6),f18),((4,5),f340)],5,f336⟩
private def d342 : Dual := (1,[(0,1),(1,2),(3,1)])
private def d343 : Dual := (1,[(4,1),(12,1)])
private def d344 : Dual := (1,[(0,1),(1,1)])
private def v345 : List Dual := [d241,d342,d241,d343,d241,d344,d241]
private def p346 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f276),((4,6),f20)],5,f20⟩
private def v347 : List Dual := [d110,d11,d170,d106,d68,d12,d15,d25,d63]
private def p348 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f31),((2,7),f58),((3,7),f18),((4,7),f1),((4,6),f236)],5,f19⟩
private def d349 : Dual := (7,[(3,1),(5,1),(8,5)])
private def d350 : Dual := (5,[(1,1),(2,6),(5,2)])
private def d351 : Dual := (2,[(12,1),(13,3)])
private def v352 : List Dual := [d68,d271,d10,d349,d350,d351,d15,d12]
private def d353 : Dual := (10,[(2,1),(21,1),(23,2)])
private def p354 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f276),((4,6),f19),((4,5),f268)],5,f19⟩
private def d355 : Dual := (2,[(11,1),(12,3)])
private def v356 : List Dual := [d129,d170,d25,d151,d15,d355,d63,d12]
private def f357 : F := ⟨-1,-5,7,0,0,0⟩
private def p358 : Plan := ⟨[((0,9),f3),((1,9),f19),((1,8),f357),((2,8),f19),((2,7),f58),((3,7),f18),((4,7),f285),((4,6),f18)],5,f19⟩
private def d359 : Dual := (1,[(1,1),(4,1)])
private def v360 : List Dual := [d151,d188,d151,d359,d355]
private def d361 : Dual := (6,[(16,1),(21,1),(24,1)])
private def t22 : Tree := (.cut f334 (.cut f335 (.step p337 v338 (.step p341 v345 (.endAt d30))) (.step p346 v347 (.step p348 v352 (.endAt d353)))) (.step p354 v356 (.step p358 v360 (.endAt d361))))
private def f362 : F := ⟨3,2,-3,0,0,0⟩
private def r363 : List F := [f362,f297,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s22 : Safe r363 r155 r42 2 := checks_sound t22 (by decide +kernel)
private def r364 : List F := [f297,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s23 : Safe r364 r155 r42 2 := safeCut f298 s21 s22
private def f365 : F := ⟨-6,2,-3,0,0,0⟩
private def p366 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f18),((3,6),f362),((4,6),f20),((5,6),f20)],6,f365⟩
private def v367 : List Dual := [d110,d11,d25,d106,d106,d15]
private def f368 : F := ⟨-7,2,-3,0,0,0⟩
private def f369 : F := ⟨-13,3,-5,0,0,0⟩
private def f370 : F := ⟨-14,3,-5,0,0,0⟩
private def f371 : F := ⟨3,-3,6,0,0,0⟩
private def f372 : F := ⟨7,-1,2,0,0,0⟩
private def f373 : F := ⟨12,0,0,0,0,0⟩
private def f374 : F := ⟨2,-2,4,0,0,0⟩
private def p375 : Plan := ⟨[((0,9),f3),((1,9),f365),((1,8),f371),((2,8),f372),((3,8),f369),((3,7),f372),((3,6),f373),((4,6),f365),((4,5),f374)],5,f365⟩
private def d376 : Dual := (1,[(13,1),(14,2)])
private def d377 : Dual := (1,[(13,1),(14,1)])
private def v378 : List Dual := [d63,d376,d168,d15,d168,d63,d377,d25]
private def f379 : F := ⟨-1,3,-5,0,0,0⟩
private def f380 : F := ⟨-11,1,-1,0,0,0⟩
private def p381 : Plan := ⟨[((0,9),f3),((1,9),f365),((1,8),f371),((2,8),f372),((3,7),f372),((3,6),f379),((4,6),f372),((4,5),f380)],5,f372⟩
private def d382 : Dual := (8,[(1,3),(2,5),(11,11)])
private def v383 : List Dual := [d63,d376,d168,d168,d12,d168,d382,d168,d12,d15]
private def f384 : F := ⟨13,-3,5,0,0,0⟩
private def p385 : Plan := ⟨[((0,9),f3),((1,9),f365),((1,8),f371),((2,8),f365),((2,7),f384),((3,7),f365),((3,6),f373),((4,6),f365),((4,5),f374)],5,f365⟩
private def d386 : Dual := (1,[(12,1),(13,2)])
private def v387 : List Dual := [d12,d386,d12,d15,d12,d12,d226,d63]
private def f388 : F := ⟨-3,-1,3,0,0,0⟩
private def p389 : Plan := ⟨[((0,9),f3),((1,8),f388),((2,7),f372),((3,6),f276),((4,5),f149)],5,f21⟩
private def d390 : Dual := (1,[(10,2),(13,1)])
private def v391 : List Dual := [d390,d152,d11,d73,d12,d15]
private def t24 : Tree := (.step p366 v367 (.cut f368 (.cut f369 (.cut f370 (.step p375 v378 (.endAt d30)) (.step p381 v383 (.endAt d30))) (.step p385 v387 (.endAt d30))) (.step p389 v391 (.endAt d30))))
private def f392 : F := ⟨2,2,-3,0,0,0⟩
private def r393 : List F := [f365,f48,f47,f392,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s24 : Safe r393 r155 r42 2 := checks_sound t24 (by decide +kernel)
private def p394 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f18),((3,6),f362),((4,6),f20),((5,6),f47)],5,f55⟩
private def v395 : List Dual := [d110,d11,d25,d106,d12,d15]
private def f396 : F := ⟨-1,-4,6,0,0,0⟩
private def f397 : F := ⟨-10,2,-2,0,0,0⟩
private def p398 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f55),((2,7),f36),((3,7),f276),((4,7),f238),((4,6),f276),((4,5),f397)],5,f55⟩
private def v399 : List Dual := [d63,d130,d63,d131,d129,d15,d129,d187,d63]
private def f400 : F := ⟨-10,-2,4,0,0,0⟩
private def p401 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f55),((2,7),f36),((3,7),f276),((4,6),f276),((4,5),f400)],5,f276⟩
private def d402 : Dual := (8,[(1,7),(3,12),(7,2)])
private def v403 : List Dual := [d63,d130,d63,d131,d129,d129,d402,d129,d12,d15]
private def f404 : F := ⟨0,4,-6,0,0,0⟩
private def p405 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f56),((2,8),f55),((2,7),f36),((3,7),f55),((3,6),f404),((4,6),f55),((4,5),f397)],5,f55⟩
private def d406 : Dual := (1,[(2,1),(3,1)])
private def v407 : List Dual := [d12,d144,d12,d168,d12,d15,d12,d406,d12]
private def t25 : Tree := (.step p394 v395 (.cut f238 (.cut f396 (.step p398 v399 (.endAt d30)) (.step p401 v403 (.endAt d30))) (.step p405 v407 (.endAt d30))))
private def f408 : F := ⟨5,-2,3,0,0,0⟩
private def r409 : List F := [f408,f48,f47,f392,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s25 : Safe r409 r155 r42 2 := checks_sound t25 (by decide +kernel)
private def r410 : List F := [f48,f47,f392,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s26 : Safe r410 r155 r42 2 := safeCut f365 s24 s25
private def p411 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f18),((3,6),f362),((4,6),f20)],5,f20⟩
private def v412 : List Dual := [d129,d170,d63,d10,d106,d12,d15]
private def f413 : F := ⟨-5,-3,5,0,0,0⟩
private def f414 : F := ⟨-6,-3,5,0,0,0⟩
private def p415 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f31),((2,7),f58),((3,7),f276),((4,7),f413),((4,6),f236)],5,f149⟩
private def d416 : Dual := (1,[(4,1),(13,1)])
private def d417 : Dual := (1,[(9,1),(13,1)])
private def v418 : List Dual := [d152,d25,d106,d11,d15,d416,d417,d63,d25]
private def d419 : Dual := (15,[(2,2),(20,1),(23,1)])
private def p420 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f31),((2,7),f58),((3,7),f276),((4,6),f149)],5,f149⟩
private def v421 : List Dual := [d152,d25,d106,d11,d73,d417,d188,d271,d12,d15]
private def d422 : Dual := (14,[(2,2),(21,1),(23,1)])
private def f423 : F := ⟨5,3,-5,0,0,0⟩
private def p424 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f31),((2,7),f58),((3,7),f20),((3,6),f423),((4,6),f149)],5,f149⟩
private def d425 : Dual := (1,[(8,1),(12,1)])
private def v426 : List Dual := [d68,d63,d10,d106,d15,d110,d425,d12,d63]
private def d427 : Dual := (5,[(2,1),(21,1),(25,1)])
private def t27 : Tree := (.step p411 v412 (.cut f413 (.cut f414 (.step p415 v418 (.endAt d419)) (.step p420 v421 (.endAt d422))) (.step p424 v426 (.endAt d427))))
private def r428 : List F := [f197,f47,f392,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s27 : Safe r428 r155 r42 2 := checks_sound t27 (by decide +kernel)
private def r429 : List F := [f47,f392,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s28 : Safe r429 r155 r42 2 := safeCut f48 s26 s27
private def p430 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f18),((3,6),f362),((4,6),f149),((4,5),f197)],5,f149⟩
private def v431 : List Dual := [d11,d25,d12,d11,d15,d202]
private def f432 : F := ⟨-11,-2,4,0,0,0⟩
private def p433 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f149),((2,7),f58),((3,7),f276),((4,7),f400),((4,6),f276)],5,f149⟩
private def v434 : List Dual := [d110,d63,d110,d170,d15,d170,d425]
private def d435 : Dual := (7,[(16,1),(20,1),(23,1)])
private def p436 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f149),((2,7),f58),((3,7),f276),((4,6),f149)],5,f149⟩
private def v437 : List Dual := [d110,d63,d110,d170,d110,d425,d15,d12,d12,d15]
private def d438 : Dual := (6,[(16,1),(25,1)])
private def f439 : F := ⟨10,2,-4,0,0,0⟩
private def p440 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f149),((2,7),f58),((3,7),f149),((3,6),f439),((4,6),f149)],5,f149⟩
private def v441 : List Dual := [d129,d12,d129,d129,d15,d129,d321]
private def d442 : Dual := (6,[(16,1),(24,1)])
private def t29 : Tree := (.step p430 v431 (.cut f400 (.cut f432 (.step p433 v434 (.endAt d435)) (.step p436 v437 (.endAt d438))) (.step p440 v441 (.endAt d442))))
private def r443 : List F := [f233,f392,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s29 : Safe r443 r155 r42 2 := checks_sound t29 (by decide +kernel)
private def r444 : List F := [f392,f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s30 : Safe r444 r155 r42 2 := safeCut f47 s28 s29
private def r445 : List F := [f318,f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s31 : Safe r445 r155 r42 2 := safeCut f297 s23 s30
private def r446 : List F := [f44,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s32 : Safe r446 r155 r42 2 := safeCut f45 s18 s31
private def f447 : F := ⟨4,-2,2,0,0,0⟩
private def p448 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,7),f19),((4,6),f19),((4,5),f268)],5,f19⟩
private def d449 : Dual := (1,[(8,1),(9,1)])
private def d450 : Dual := (6,[(0,7),(2,2),(4,4)])
private def d451 : Dual := (2,[(8,1),(9,3)])
private def d452 : Dual := (1,[(8,2)])
private def v453 : List Dual := [d25,d449,d449,d450,d451,d15,d452,d63,d12]
private def p454 : Plan := ⟨[((0,9),f3),((1,9),f19),((1,8),f357),((2,8),f19),((2,7),f58),((3,7),f18),((4,6),f19)],5,f19⟩
private def d455 : Dual := (6,[(0,13),(2,8),(4,4)])
private def v456 : List Dual := [d449,d455,d449,d449,d451,d15,d452,d452,d15]
private def d457 : Dual := (5,[(16,1),(28,2)])
private def f458 : F := ⟨2,1,-2,0,0,0⟩
private def p459 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,7),f18),((3,6),f285),((4,6),f20)],5,f20⟩
private def v460 : List Dual := [d170,d12,d110,d73,d15,d11,d25,d63]
private def p461 : Plan := ⟨[((1,9),f162),((1,8),f163),((2,8),f31),((2,7),f58),((3,7),f20),((3,6),f334),((4,6),f18)],5,f18⟩
private def d462 : Dual := (1,[(0,1),(3,1)])
private def v463 : List Dual := [d73,d462,d129,d110,d344,d11,d15]
private def d464 : Dual := (4,[(2,1),(25,1)])
private def p465 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,7),f18),((3,6),f285),((4,6),f18),((4,5),f1)],5,f18⟩
private def v466 : List Dual := [d170,d12,d15,d25,d63]
private def f467 : F := ⟨-9,-1,3,0,0,0⟩
private def p468 : Plan := ⟨[((0,9),f3),((1,9),f18),((1,8),f467),((2,8),f18),((2,7),f58),((3,7),f18),((3,6),f285),((4,6),f18)],5,f18⟩
private def v469 : List Dual := [d462,d12]
private def d470 : Dual := (5,[(16,1)])
private def t33 : Tree := (.cut f447 (.step p448 v453 (.step p454 v456 (.endAt d457))) (.cut f458 (.step p459 v460 (.step p461 v463 (.endAt d464))) (.step p465 v466 (.step p468 v469 (.endAt d470)))))
private def f471 : F := ⟨7,0,-1,0,0,0⟩
private def r472 : List F := [f471,f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s33 : Safe r472 r155 r42 2 := checks_sound t33 (by decide +kernel)
private def r473 : List F := [f43,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s34 : Safe r473 r155 r42 2 := safeCut f44 s32 s33
private def p474 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f149),((2,7),f471),((3,7),f149),((3,6),f362),((4,6),f149),((4,5),f197)],5,f149⟩
private def d475 : Dual := (1,[(0,1),(6,2)])
private def d476 : Dual := (1,[(2,1),(6,1)])
private def v477 : List Dual := [d12,d12,d15,d12,d475,d12,d188,d476]
private def p478 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f197),((2,8),f149),((2,7),f58),((3,7),f149),((3,6),f362),((4,6),f149),((4,5),f471)],5,f149⟩
private def v479 : List Dual := [d12,d188,d12,d12,d475,d12,d15,d476]
private def t35 : Tree := (.step p474 v477 (.step p478 v479 (.endAt d30)))
private def f480 : F := ⟨6,0,-1,0,0,0⟩
private def r481 : List F := [f480,f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s35 : Safe r481 r155 r42 2 := checks_sound t35 (by decide +kernel)
private def r482 : List F := [f77,f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s36 : Safe r482 r155 r42 2 := safeCut f43 s34 s35
private def p483 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f5),((2,8),f6),((3,8),f5),((4,8),f0),((4,7),f7),((5,7),f3),((5,6),f5)],5,f149⟩
private def v484 : List Dual := [d10,d11,d12,d13,d26]
private theorem s37 : Safe r482 r38 r42 3 := safeMove p483 v484 (by decide +kernel) s36
private def r485 : List F := [f1,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s38 : Safe r485 r38 r42 3 := safeCut f2 s0 s37
private def f486 : F := ⟨5,1,-3,0,0,0⟩
private def p487 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f5),((2,8),f6),((3,8),f5),((4,7),f34),((5,7),f458),((5,6),f388)],6,f486⟩
private def d488 : Dual := (1,[(2,2),(5,1)])
private def v489 : List Dual := [d10,d11,d110,d12,d488,d15,d63,d12]
private def f490 : F := ⟨4,1,-3,0,0,0⟩
private def f491 : F := ⟨-8,-2,7,0,0,0⟩
private def f492 : F := ⟨-7,0,3,0,0,0⟩
private def p493 : Plan := ⟨[((0,9),f3),((1,9),f486),((1,8),f491),((2,8),f486),((2,7),f34),((3,7),f486),((3,6),f492),((4,6),f486),((4,5),f388)],5,f486⟩
private def d494 : Dual := (1,[(3,3),(6,1),(8,2)])
private def d495 : Dual := (1,[(3,2),(6,2),(8,1)])
private def d496 : Dual := (1,[(3,2),(6,1)])
private def v497 : List Dual := [d15,d494,d15,d73,d15,d495,d15,d496,d12]
private def p498 : Plan := ⟨[((0,9),f3),((1,9),f486),((1,8),f388),((2,8),f486),((2,7),f491),((3,7),f486),((3,6),f492),((4,6),f486),((4,5),f34)],5,f486⟩
private def v499 : List Dual := [d15,d496,d15,d494,d15,d495,d15,d73,d12]
private def f500 : F := ⟨-3,-1,4,0,0,0⟩
private def f501 : F := ⟨4,1,-2,0,0,0⟩
private def f502 : F := ⟨-2,1,0,0,0,0⟩
private def p503 : Plan := ⟨[((0,9),f3),((1,8),f500),((2,7),f501),((3,6),f502),((4,5),f5)],5,f21⟩
private def d504 : Dual := (1,[(4,1),(8,2)])
private def d505 : Dual := (2,[(6,1),(7,1),(8,2)])
private def v506 : List Dual := [d504,d63,d505,d12,d15]
private def p507 : Plan := ⟨[((0,9),f3),((1,8),f5),((2,7),f500),((3,6),f502),((4,5),f501)],5,f21⟩
private def v508 : List Dual := [d504,d505,d63]
private def t39 : Tree := (.step p487 v489 (.cut f490 (.step p493 v497 (.step p498 v499 (.endAt d30))) (.step p503 v506 (.step p507 v508 (.endAt d30)))))
private def f509 : F := ⟨1,1,-2,0,0,0⟩
private def r510 : List F := [f486,f509,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s39 : Safe r510 r38 r42 3 := checks_sound t39 (by decide +kernel)
private def f511 : F := ⟨-9,-2,5,0,0,0⟩
private def f512 : F := ⟨-10,-2,5,0,0,0⟩
private def f513 : F := ⟨-5,-1,3,0,0,0⟩
private def f514 : F := ⟨7,1,-2,0,0,0⟩
private def p515 : Plan := ⟨[((0,9),f3),((1,9),f513),((1,8),f514),((2,8),f501),((3,8),f511),((3,7),f501),((3,6),f362),((4,6),f5),((5,6),f5)],6,f467⟩
private def d516 : Dual := (1,[(3,1),(8,1)])
private def v517 : List Dual := [d63,d25,d25,d15,d25,d516,d462]
private def f518 : F := ⟨-10,-1,3,0,0,0⟩
private def f519 : F := ⟨-18,-2,5,0,0,0⟩
private def f520 : F := ⟨-19,-2,5,0,0,0⟩
private def f521 : F := ⟨9,1,-2,0,0,0⟩
private def f522 : F := ⟨16,4,-8,0,0,0⟩
private def f523 : F := ⟨4,0,0,0,0,0⟩
private def p524 : Plan := ⟨[((0,9),f3),((1,9),f467),((1,8),f58),((2,8),f521),((3,8),f519),((3,7),f521),((3,6),f522),((4,6),f467),((4,5),f523)],5,f467⟩
private def d525 : Dual := (1,[(6,4)])
private def d526 : Dual := (1,[(3,1),(6,1)])
private def v527 : List Dual := [d63,d129,d15,d129,d525,d63,d526]
private def f528 : F := ⟨-2,2,-3,0,0,0⟩
private def f529 : F := ⟨-14,-2,5,0,0,0⟩
private def p530 : Plan := ⟨[((0,9),f3),((1,9),f467),((1,8),f58),((2,8),f521),((3,7),f521),((3,6),f528),((4,6),f521),((4,5),f529)],5,f521⟩
private def d531 : Dual := (1,[(5,1),(6,3)])
private def d532 : Dual := (7,[(1,4),(2,3),(7,3)])
private def v533 : List Dual := [d63,d129,d129,d531,d129,d532,d129,d12,d15]
private def f534 : F := ⟨18,2,-5,0,0,0⟩
private def p535 : Plan := ⟨[((0,9),f3),((1,9),f467),((1,8),f58),((2,8),f467),((2,7),f534),((3,7),f467),((3,6),f522),((4,6),f467),((4,5),f523)],5,f467⟩
private def d536 : Dual := (1,[(5,4)])
private def v537 : List Dual := [d12,d12,d15,d12,d536,d12,d14]
private def f538 : F := ⟨7,3,-5,0,0,0⟩
private def p539 : Plan := ⟨[((0,9),f3),((1,8),f388),((2,7),f521),((3,6),f538),((4,5),f513)],5,f21⟩
private def d540 : Dual := (1,[(5,2),(8,1)])
private def d541 : Dual := (1,[(4,2),(9,1)])
private def v542 : List Dual := [d540,d170,d541,d25,d359,d15]
private def f543 : F := ⟨-6,0,2,0,0,0⟩
private def p544 : Plan := ⟨[((0,9),f3),((1,9),f513),((1,8),f514),((2,8),f501),((3,7),f501),((3,6),f543),((4,6),f5),((5,6),f458)],5,f31⟩
private def d545 : Dual := (2,[(2,1),(4,2),(7,3)])
private def v546 : List Dual := [d63,d25,d25,d25,d545,d25,d11,d12,d15]
private def f547 : F := ⟨-3,1,-1,0,0,0⟩
private def f548 : F := ⟨9,2,-4,0,0,0⟩
private def f549 : F := ⟨-2,2,-2,0,0,0⟩
private def f550 : F := ⟨4,2,-4,0,0,0⟩
private def p551 : Plan := ⟨[((0,9),f3),((1,9),f31),((1,8),f547),((2,8),f31),((2,7),f548),((3,7),f31),((3,6),f549),((4,6),f31),((4,5),f550)],5,f31⟩
private def d552 : Dual := (2,[(7,3),(8,1)])
private def v553 : List Dual := [d170,d144,d170,d241,d170,d552,d170,d241,d11]
private def t40 : Tree := (.cut f512 (.step p515 v517 (.cut f518 (.cut f519 (.cut f520 (.step p524 v527 (.endAt d30)) (.step p530 v533 (.endAt d30))) (.step p535 v537 (.endAt d30))) (.step p539 v542 (.endAt d30)))) (.step p544 v546 (.step p551 v553 (.endAt d30))))
private def f554 : F := ⟨-6,-1,3,0,0,0⟩
private def r555 : List F := [f511,f554,f509,f0,f31,f20,f32,f7,f8,f33,f34]
private def f556 : F := ⟨-4,-1,3,0,0,0⟩
private def r557 : List F := [f3,f41,f501,f502,f5,f5,f502,f501,f41,f556]
private theorem s40 : Safe r555 r557 r42 2 := checks_sound t40 (by decide +kernel)
private def f558 : F := ⟨-7,-1,3,0,0,0⟩
private def f559 : F := ⟨9,2,-5,0,0,0⟩
private def p560 : Plan := ⟨[((0,9),f3),((1,9),f513),((1,8),f514),((2,8),f513),((2,7),f559),((3,7),f513),((3,6),f362),((4,6),f5)],5,f5⟩
private def v561 : List Dual := [d63,d25,d63,d12,d63,d516,d15,d359]
private def f562 : F := ⟨-4,1,0,0,0,0⟩
private def p563 : Plan := ⟨[((1,9),f18),((1,8),f554),((2,8),f3),((2,7),f514),((3,7),f5),((3,6),f562),((4,6),f5),((4,5),f458)],5,f5⟩
private def d564 : Dual := (1,[(4,1),(7,2)])
private def v565 : List Dual := [d15,d25,d564,d25]
private def f566 : F := ⟨7,1,-3,0,0,0⟩
private def p567 : Plan := ⟨[((0,9),f3),((1,9),f513),((1,8),f514),((2,8),f513),((2,7),f559),((3,7),f513),((3,6),f362),((4,6),f513),((4,5),f566)],5,f513⟩
private def d568 : Dual := (2,[(2,1),(4,2),(7,1)])
private def v569 : List Dual := [d63,d25,d63,d12,d63,d516,d63,d15,d568]
private def p570 : Plan := ⟨[((0,9),f3),((1,9),f513),((1,8),f566),((2,8),f513),((2,7),f514),((3,7),f513),((3,6),f362),((4,6),f513),((4,5),f559)],5,f513⟩
private def v571 : List Dual := [d63,d15,d63,d25,d63,d516,d63,d12,d568]
private def t41 : Tree := (.cut f558 (.step p560 v561 (.step p563 v565 (.endAt d30))) (.step p567 v569 (.step p570 v571 (.endAt d30))))
private def f572 : F := ⟨8,2,-5,0,0,0⟩
private def r573 : List F := [f572,f554,f509,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s41 : Safe r573 r557 r42 2 := checks_sound t41 (by decide +kernel)
private def r574 : List F := [f554,f509,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s42 : Safe r574 r557 r42 2 := safeCut f511 s40 s41
private def p575 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f5),((2,8),f6),((3,8),f5),((4,7),f34),((5,7),f458),((5,6),f5)],5,f513⟩
private def d576 : Dual := (2,[(0,1),(2,2),(5,1)])
private def v577 : List Dual := [d10,d11,d110,d12,d576,d63,d12]
private theorem s43 : Safe r574 r38 r42 3 := safeMove p575 v577 (by decide +kernel) s42
private def r578 : List F := [f509,f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s44 : Safe r578 r38 r42 3 := safeCut f486 s39 s43
private def r579 : List F := [f0,f31,f20,f32,f7,f8,f33,f34]
private theorem s45 : Safe r579 r38 r42 3 := safeCut f1 s38 s44
private def f580 : F := ⟨2,0,-1,0,0,0⟩
private def p581 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f5),((2,8),f6),((3,8),f20),((3,7),f509),((4,7),f34),((5,7),f34)],6,f5⟩
private def v582 : List Dual := [d73,d170,d63,d12,d129,d129,d15,d129]
private def p583 : Plan := ⟨[((1,9),f18),((1,8),f34),((2,8),f3),((2,7),f34),((3,7),f502),((4,6),f5)],5,f5⟩
private def d584 : Dual := (2,[(4,1),(5,1),(6,2)])
private def d585 : Dual := (1,[(4,1),(6,1)])
private def d586 : Dual := (1,[(0,2),(2,1)])
private def v587 : List Dual := [d129,d129,d584,d585,d586,d586,d585]
private def f588 : F := ⟨-5,1,1,0,0,0⟩
private def p589 : Plan := ⟨[((1,9),f5),((1,8),f3),((2,8),f5),((2,7),f34),((3,7),f3),((4,7),f3),((4,6),f3),((4,5),f588)],5,f5⟩
private def d590 : Dual := (1,[(4,1),(6,2)])
private def v591 : List Dual := [d129,d590]
private def t46 : Tree := (.step p581 v582 (.step p583 v587 (.step p589 v591 (.endAt d30))))
private def f592 : F := ⟨0,1,-2,0,0,0⟩
private def r593 : List F := [f580,f592,f31,f20,f32,f7,f8,f33,f34]
private theorem s46 : Safe r593 r38 r42 3 := checks_sound t46 (by decide +kernel)
private def p594 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f5),((2,8),f6),((3,8),f20),((3,7),f509),((4,7),f34),((5,7),f3),((5,6),f8)],6,f2⟩
private def v595 : List Dual := [d10,d11,d25,d63,d110,d12,d15]
private def f596 : F := ⟨3,0,-1,0,0,0⟩
private def f597 : F := ⟨-6,0,3,0,0,0⟩
private def f598 : F := ⟨-6,1,1,0,0,0⟩
private def p599 : Plan := ⟨[((0,9),f3),((1,9),f2),((1,8),f597),((2,8),f2),((2,7),f34),((3,7),f2),((3,6),f598),((4,6),f2),((4,5),f8)],5,f2⟩
private def d600 : Dual := (1,[(2,1),(8,2)])
private def d601 : Dual := (1,[(2,1),(6,1),(8,1)])
private def v602 : List Dual := [d15,d600,d15,d73,d15,d601,d15,d63,d12]
private def p603 : Plan := ⟨[((0,9),f3),((1,9),f2),((1,8),f8),((2,8),f2),((2,7),f597),((3,7),f2),((3,6),f598),((4,6),f2),((4,5),f34)],5,f2⟩
private def v604 : List Dual := [d15,d63,d15,d600,d15,d601,d15,d73,d12]
private def p605 : Plan := ⟨[((0,9),f3),((1,8),f17),((2,7),f18),((3,6),f502),((4,5),f5)],5,f21⟩
private def d606 : Dual := (1,[(8,1),(10,1)])
private def v607 : List Dual := [d606,d505,d12,d15]
private def p608 : Plan := ⟨[((0,9),f3),((1,8),f5),((2,7),f17),((3,6),f502),((4,5),f18)],5,f21⟩
private def v609 : List Dual := [d606,d505]
private def t47 : Tree := (.step p594 v595 (.cut f596 (.step p599 v602 (.step p603 v604 (.endAt d30))) (.step p605 v607 (.step p608 v609 (.endAt d30)))))
private def r610 : List F := [f2,f154,f592,f31,f20,f32,f7,f8,f33,f34]
private theorem s47 : Safe r610 r38 r42 3 := checks_sound t47 (by decide +kernel)
private def f611 : F := ⟨2,1,-1,0,0,0⟩
private def p612 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,8),f43),((3,7),f18),((3,6),f611),((4,6),f5),((5,6),f5)],6,f44⟩
private def v613 : List Dual := [d63,d15,d73,d15]
private def f614 : F := ⟨-9,0,1,0,0,0⟩
private def f615 : F := ⟨-16,0,1,0,0,0⟩
private def f616 : F := ⟨-17,0,1,0,0,0⟩
private def f617 : F := ⟨8,0,0,0,0,0⟩
private def f618 : F := ⟨13,1,-2,0,0,0⟩
private def p619 : Plan := ⟨[((0,9),f3),((1,9),f44),((1,8),f58),((2,8),f617),((3,8),f615),((3,7),f617),((3,6),f618),((4,6),f44),((4,5),f523)],5,f44⟩
private def v620 : List Dual := [d63,d15,d110,d63,d25]
private def f621 : F := ⟨-12,0,1,0,0,0⟩
private def p622 : Plan := ⟨[((0,9),f3),((1,9),f44),((1,8),f58),((2,8),f617),((3,7),f617),((3,6),f547),((4,6),f617),((4,5),f621)],5,f617⟩
private def d623 : Dual := (2,[(5,1),(6,1),(7,2)])
private def d624 : Dual := (7,[(1,4),(2,3)])
private def v625 : List Dual := [d63,d623,d624,d12,d15]
private def f626 : F := ⟨16,0,-1,0,0,0⟩
private def p627 : Plan := ⟨[((0,9),f3),((1,9),f44),((1,8),f58),((2,8),f44),((2,7),f626),((3,7),f44),((3,6),f618),((4,6),f44),((4,5),f523)],5,f44⟩
private def v628 : List Dual := [d12,d12,d15,d12,d129,d12,d63]
private def f629 : F := ⟨5,1,-1,0,0,0⟩
private def p630 : Plan := ⟨[((0,9),f3),((1,8),f8),((2,7),f617),((3,6),f629),((4,5),f149)],5,f21⟩
private def v631 : List Dual := [d170,d10,d25,d12,d15]
private def f632 : F := ⟨-5,1,0,0,0,0⟩
private def p633 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f18),((3,7),f18),((3,6),f632),((4,6),f5),((5,6),f3)],5,f3⟩
private def d634 : Dual := (1,[(3,2),(4,1)])
private def v635 : List Dual := [d63,d634,d12,d15]
private def f636 : F := ⟨7,0,0,0,0,0⟩
private def f637 : F := ⟨-3,1,0,0,0,0⟩
private def p638 : Plan := ⟨[((0,9),f3),((1,9),f3),((1,8),f149),((2,8),f3),((2,7),f636),((3,7),f3),((3,6),f637),((4,6),f3),((4,5),f5)],5,f3⟩
private def v639 : List Dual := [d63,d23]
private def t48 : Tree := (.cut f44 (.step p612 v613 (.cut f614 (.cut f615 (.cut f616 (.step p619 v620 (.endAt d30)) (.step p622 v625 (.endAt d30))) (.step p627 v628 (.endAt d30))) (.step p630 v631 (.endAt d30)))) (.step p633 v635 (.step p638 v639 (.endAt d30))))
private def r640 : List F := [f43,f77,f154,f592,f31,f20,f32,f7,f8,f33,f34]
private def r641 : List F := [f3,f41,f18,f502,f5,f5,f502,f18,f41,f154]
private theorem s48 : Safe r640 r641 r42 2 := checks_sound t48 (by decide +kernel)
private def f642 : F := ⟨-6,0,1,0,0,0⟩
private def p643 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f149),((2,7),f471),((3,7),f149),((3,6),f611),((4,6),f5)],5,f5⟩
private def v644 : List Dual := [d63,d63,d12,d63,d73,d15,d12]
private def p645 : Plan := ⟨[((1,9),f18),((1,8),f77),((2,8),f3),((2,7),f58),((3,7),f5),((3,6),f562),((4,6),f5),((4,5),f3)],5,f5⟩
private def d646 : Dual := (1,[(3,1),(7,1)])
private def v647 : List Dual := [d15,d646]
private def p648 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f58),((2,8),f149),((2,7),f471),((3,7),f149),((3,6),f611),((4,6),f149),((4,5),f480)],5,f149⟩
private def d649 : Dual := (2,[(2,1),(3,1)])
private def v650 : List Dual := [d63,d63,d12,d63,d73,d63,d15,d649]
private def p651 : Plan := ⟨[((0,9),f3),((1,9),f149),((1,8),f480),((2,8),f149),((2,7),f58),((3,7),f149),((3,6),f611),((4,6),f149),((4,5),f471)],5,f149⟩
private def v652 : List Dual := [d63,d15,d63,d63,d73,d63,d12,d649]
private def t49 : Tree := (.cut f642 (.step p643 v644 (.step p645 v647 (.endAt d30))) (.step p648 v650 (.step p651 v652 (.endAt d30))))
private def r653 : List F := [f480,f77,f154,f592,f31,f20,f32,f7,f8,f33,f34]
private theorem s49 : Safe r653 r641 r42 2 := checks_sound t49 (by decide +kernel)
private def r654 : List F := [f77,f154,f592,f31,f20,f32,f7,f8,f33,f34]
private theorem s50 : Safe r654 r641 r42 2 := safeCut f43 s48 s49
private def p655 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f5),((2,8),f6),((3,8),f20),((3,7),f509),((4,7),f34),((5,7),f3),((5,6),f5)],5,f149⟩
private def d656 : Dual := (2,[(0,1),(1,1)])
private def v657 : List Dual := [d10,d11,d25,d63,d110,d656]
private theorem s51 : Safe r654 r38 r42 3 := safeMove p655 v657 (by decide +kernel) s50
private def r658 : List F := [f154,f592,f31,f20,f32,f7,f8,f33,f34]
private theorem s52 : Safe r658 r38 r42 3 := safeCut f2 s47 s51
private def r659 : List F := [f592,f31,f20,f32,f7,f8,f33,f34]
private theorem s53 : Safe r659 r38 r42 3 := safeCut f580 s46 s52
private def r660 : List F := [f31,f20,f32,f7,f8,f33,f34]
theorem closed : Safe r660 r38 r42 3 := safeCut f0 s45 s53
end FiveCert.Chamber.Replay.Gap15Run14Part2

namespace FiveCert.Chamber.Replay.Gap15Run14Part3
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨1,1,-3,0,0,0⟩
private def f1 : F := ⟨1,0,0,0,0,0⟩
private def f2 : F := ⟨0,0,1,0,0,0⟩
private def f3 : F := ⟨2,0,0,0,0,0⟩
private def f4 : F := ⟨-1,1,-1,0,0,0⟩
private def f5 : F := ⟨-1,0,1,0,0,0⟩
private def p6 : Plan := ⟨[((0,9),f1),((1,9),f2),((2,9),f3),((2,8),f4),((3,7),f3),((4,7),f5),((5,7),f5)],6,f3⟩
private def d7 : Dual := (1,[(7,1)])
private def d8 : Dual := (1,[(3,1)])
private def d9 : Dual := (1,[(5,1)])
private def d10 : Dual := (1,[(0,1)])
private def d11 : Dual := (1,[(2,1),(5,1)])
private def d12 : Dual := (1,[(2,1)])
private def d13 : Dual := (1,[(1,1)])
private def v14 : List Dual := [d7,d8,d9,d9,d10,d11,d12,d13]
private def f15 : F := ⟨3,0,0,0,0,0⟩
private def f16 : F := ⟨-4,1,0,0,0,0⟩
private def p17 : Plan := ⟨[((1,9),f15),((1,8),f5),((2,8),f1),((2,7),f5),((3,7),f3),((3,6),f16),((4,6),f3)],5,f3⟩
private def d18 : Dual := (1,[(1,1),(5,2)])
private def v19 : List Dual := [d9,d9,d18]
private def f20 : F := ⟨-3,1,0,0,0,0⟩
private def f21 : F := ⟨4,-1,1,0,0,0⟩
private def p22 : Plan := ⟨[((1,9),f3),((1,8),f1),((2,8),f3),((2,7),f5),((3,7),f20),((4,6),f20),((4,5),f21)],5,f20⟩
private def d23 : Dual := (1,[(3,1),(5,1)])
private def d24 : Dual := (1,[(0,1),(2,2)])
private def d25 : Dual := (2,[(3,1),(4,1),(5,2)])
private def d26 : Dual := (1,[(0,2),(2,3)])
private def v27 : List Dual := [d9,d23,d23,d24,d25,d26,d18]
private def d28 : Dual := (1,[(6,1)])
private def t0 : Tree := (.step p6 v14 (.step p17 v19 (.step p22 v27 (.endAt d28))))
private def f29 : F := ⟨-1,1,-2,0,0,0⟩
private def f30 : F := ⟨1,-1,2,0,0,0⟩
private def f31 : F := ⟨-2,1,-1,0,0,0⟩
private def f32 : F := ⟨0,1,-1,0,0,0⟩
private def f33 : F := ⟨-2,0,1,0,0,0⟩
private def f34 : F := ⟨-1,1,0,0,0,0⟩
private def r35 : List F := [f0,f29,f30,f31,f32,f33,f34,f5]
private def f36 : F := ⟨1,1,-1,0,0,0⟩
private def f37 : F := ⟨3,0,1,0,0,0⟩
private def r38 : List F := [f1,f2,f36,f3,f5,f5,f3,f36,f2,f37]
private def f39 : F := ⟨0,0,0,0,0,0⟩
private def f40 : F := ⟨4,1,1,0,0,0⟩
private def f41 : F := ⟨1,1,1,0,0,0⟩
private def f42 : F := ⟨2,0,1,0,0,0⟩
private def r43 : List F := [f39,f39,f39,f39,f40,f41,f1,f39,f39,f42]
private theorem s0 : Safe r35 r38 r43 3 := checks_sound t0 (by decide +kernel)
private def f44 : F := ⟨3,1,-3,0,0,0⟩
private def f45 : F := ⟨0,1,-2,0,0,0⟩
private def f46 : F := ⟨-1,-1,3,0,0,0⟩
private def p47 : Plan := ⟨[((0,9),f1),((1,9),f2),((2,9),f3),((2,8),f4),((3,7),f3),((4,7),f5),((5,7),f45),((5,6),f46)],6,f44⟩
private def d48 : Dual := (1,[(8,1)])
private def d49 : Dual := (1,[(4,1)])
private def v50 : List Dual := [d48,d49,d28,d12,d13,d10,d8,d12]
private def f51 : F := ⟨2,1,-3,0,0,0⟩
private def f52 : F := ⟨-4,-2,7,0,0,0⟩
private def f53 : F := ⟨-5,0,3,0,0,0⟩
private def p54 : Plan := ⟨[((0,9),f1),((1,9),f44),((1,8),f52),((2,8),f44),((2,7),f5),((3,7),f44),((3,6),f53),((4,6),f44),((4,5),f46)],5,f44⟩
private def d55 : Dual := (1,[(2,1),(4,1),(7,2)])
private def d56 : Dual := (1,[(7,3)])
private def v57 : List Dual := [d10,d55,d10,d7,d10,d56,d10,d12,d13]
private def p58 : Plan := ⟨[((0,9),f1),((1,9),f44),((1,8),f46),((2,8),f44),((2,7),f52),((3,7),f44),((3,6),f53),((4,6),f44),((4,5),f5)],5,f44⟩
private def v59 : List Dual := [d10,d12,d10,d55,d10,d56,d10,d7,d13]
private def d60 : Dual := (1,[(18,1)])
private def f61 : F := ⟨-1,-1,4,0,0,0⟩
private def f62 : F := ⟨2,1,-2,0,0,0⟩
private def f63 : F := ⟨-2,1,0,0,0,0⟩
private def p64 : Plan := ⟨[((0,9),f1),((1,8),f61),((2,7),f62),((3,6),f63),((4,5),f3)],5,f39⟩
private def d65 : Dual := (1,[(4,1),(7,1),(9,1)])
private def d66 : Dual := (2,[(5,1),(6,1),(7,2)])
private def v67 : List Dual := [d65,d8,d66,d13,d10]
private def p68 : Plan := ⟨[((0,9),f1),((1,8),f3),((2,7),f61),((3,6),f63),((4,5),f62)],5,f39⟩
private def v69 : List Dual := [d65,d66,d8]
private def t1 : Tree := (.step p47 v50 (.cut f51 (.step p54 v57 (.step p58 v59 (.endAt d60))) (.step p64 v67 (.step p68 v69 (.endAt d60)))))
private def f70 : F := ⟨-2,-1,3,0,0,0⟩
private def r71 : List F := [f44,f70,f29,f30,f31,f32,f33,f34,f5]
private theorem s1 : Safe r71 r38 r43 3 := checks_sound t1 (by decide +kernel)
private def f72 : F := ⟨-5,-2,5,0,0,0⟩
private def f73 : F := ⟨-6,-2,5,0,0,0⟩
private def f74 : F := ⟨-3,-1,3,0,0,0⟩
private def f75 : F := ⟨5,1,-2,0,0,0⟩
private def f76 : F := ⟨1,2,-3,0,0,0⟩
private def f77 : F := ⟨-7,-1,3,0,0,0⟩
private def p78 : Plan := ⟨[((0,9),f1),((1,9),f74),((1,8),f75),((2,8),f62),((3,8),f72),((3,7),f62),((3,6),f76),((4,6),f3),((5,6),f3)],6,f77⟩
private def d79 : Dual := (1,[(4,1),(7,1)])
private def d80 : Dual := (1,[(0,1),(4,1)])
private def v81 : List Dual := [d12,d49,d49,d10,d49,d79,d80]
private def f82 : F := ⟨-8,-1,3,0,0,0⟩
private def f83 : F := ⟨-14,-2,5,0,0,0⟩
private def f84 : F := ⟨-15,-2,5,0,0,0⟩
private def f85 : F := ⟨6,0,0,0,0,0⟩
private def f86 : F := ⟨7,1,-2,0,0,0⟩
private def f87 : F := ⟨10,4,-8,0,0,0⟩
private def f88 : F := ⟨4,0,0,0,0,0⟩
private def p89 : Plan := ⟨[((0,9),f1),((1,9),f77),((1,8),f85),((2,8),f86),((3,8),f83),((3,7),f86),((3,6),f87),((4,6),f77),((4,5),f88)],5,f77⟩
private def d90 : Dual := (1,[(7,4)])
private def d91 : Dual := (1,[(3,1),(7,1)])
private def v92 : List Dual := [d12,d7,d10,d7,d90,d12,d91]
private def f93 : F := ⟨-4,2,-3,0,0,0⟩
private def f94 : F := ⟨-10,-2,5,0,0,0⟩
private def p95 : Plan := ⟨[((0,9),f1),((1,9),f77),((1,8),f85),((2,8),f86),((3,7),f86),((3,6),f93),((4,6),f86),((4,5),f94)],5,f86⟩
private def d96 : Dual := (1,[(6,1),(7,3)])
private def d97 : Dual := (7,[(1,4),(2,3),(8,3)])
private def v98 : List Dual := [d12,d7,d7,d96,d7,d97,d7,d13,d10]
private def f99 : F := ⟨14,2,-5,0,0,0⟩
private def p100 : Plan := ⟨[((0,9),f1),((1,9),f77),((1,8),f85),((2,8),f77),((2,7),f99),((3,7),f77),((3,6),f87),((4,6),f77),((4,5),f88)],5,f77⟩
private def d101 : Dual := (1,[(6,4)])
private def d102 : Dual := (1,[(2,1),(6,1)])
private def v103 : List Dual := [d13,d13,d10,d13,d101,d13,d102]
private def f104 : F := ⟨3,3,-5,0,0,0⟩
private def p105 : Plan := ⟨[((0,9),f1),((1,8),f46),((2,7),f86),((3,6),f104),((4,5),f74)],5,f39⟩
private def d106 : Dual := (1,[(5,2),(8,1)])
private def d107 : Dual := (1,[(1,1),(5,1)])
private def v108 : List Dual := [d49,d9,d106,d8,d107,d10]
private def f109 : F := ⟨-4,0,2,0,0,0⟩
private def f110 : F := ⟨2,-1,2,0,0,0⟩
private def p111 : Plan := ⟨[((0,9),f1),((1,9),f74),((1,8),f75),((2,8),f62),((3,7),f62),((3,6),f109),((4,6),f3),((5,6),f45)],5,f110⟩
private def d112 : Dual := (1,[(3,1),(4,1),(8,1)])
private def v113 : List Dual := [d12,d49,d49,d49,d112,d49,d9,d13,d10]
private def f114 : F := ⟨-5,1,-1,0,0,0⟩
private def f115 : F := ⟨5,2,-4,0,0,0⟩
private def f116 : F := ⟨-4,2,-2,0,0,0⟩
private def f117 : F := ⟨0,2,-4,0,0,0⟩
private def p118 : Plan := ⟨[((0,9),f1),((1,9),f110),((1,8),f114),((2,8),f110),((2,7),f115),((3,7),f110),((3,6),f116),((4,6),f110),((4,5),f117)],5,f110⟩
private def d119 : Dual := (1,[(2,1),(4,2)])
private def d120 : Dual := (1,[(4,2)])
private def d121 : Dual := (1,[(4,1),(6,1),(8,1)])
private def v122 : List Dual := [d9,d119,d9,d120,d9,d121,d9,d120,d9]
private def t2 : Tree := (.cut f73 (.step p78 v81 (.cut f82 (.cut f83 (.cut f84 (.step p89 v92 (.endAt d60)) (.step p95 v98 (.endAt d60))) (.step p100 v103 (.endAt d60))) (.step p105 v108 (.endAt d60)))) (.step p111 v113 (.step p118 v122 (.endAt d60))))
private def f123 : F := ⟨-4,-1,3,0,0,0⟩
private def r124 : List F := [f72,f123,f70,f29,f30,f31,f32,f33,f34,f5]
private def r125 : List F := [f1,f42,f62,f63,f3,f3,f63,f62,f42,f70]
private theorem s2 : Safe r124 r125 r43 2 := checks_sound t2 (by decide +kernel)
private def f126 : F := ⟨-5,-1,3,0,0,0⟩
private def f127 : F := ⟨5,2,-5,0,0,0⟩
private def p128 : Plan := ⟨[((0,9),f1),((1,9),f74),((1,8),f75),((2,8),f74),((2,7),f127),((3,7),f74),((3,6),f76),((4,6),f3)],5,f3⟩
private def v129 : List Dual := [d12,d49,d12,d13,d12,d79,d10,d107]
private def p130 : Plan := ⟨[((1,9),f15),((1,8),f123),((2,8),f1),((2,7),f75),((3,7),f3),((3,6),f16),((4,6),f3),((4,5),f45)],5,f3⟩
private def d131 : Dual := (1,[(4,1),(8,2)])
private def v132 : List Dual := [d10,d49,d131,d49]
private def f133 : F := ⟨5,1,-3,0,0,0⟩
private def p134 : Plan := ⟨[((0,9),f1),((1,9),f74),((1,8),f75),((2,8),f74),((2,7),f127),((3,7),f74),((3,6),f76),((4,6),f74),((4,5),f133)],5,f74⟩
private def d135 : Dual := (2,[(2,1),(3,1)])
private def v136 : List Dual := [d12,d49,d12,d13,d12,d79,d12,d10,d135]
private def p137 : Plan := ⟨[((0,9),f1),((1,9),f74),((1,8),f133),((2,8),f74),((2,7),f75),((3,7),f74),((3,6),f76),((4,6),f74),((4,5),f127)],5,f74⟩
private def v138 : List Dual := [d12,d10,d12,d49,d12,d79,d12,d13,d135]
private def t3 : Tree := (.cut f126 (.step p128 v129 (.step p130 v132 (.endAt d60))) (.step p134 v136 (.step p137 v138 (.endAt d60))))
private def f139 : F := ⟨4,2,-5,0,0,0⟩
private def r140 : List F := [f139,f123,f70,f29,f30,f31,f32,f33,f34,f5]
private theorem s3 : Safe r140 r125 r43 2 := checks_sound t3 (by decide +kernel)
private def r141 : List F := [f123,f70,f29,f30,f31,f32,f33,f34,f5]
private theorem s4 : Safe r141 r125 r43 2 := safeCut f72 s2 s3
private def p142 : Plan := ⟨[((0,9),f1),((1,9),f2),((2,9),f3),((2,8),f4),((3,7),f3),((4,7),f5),((5,7),f45),((5,6),f3)],5,f74⟩
private def d143 : Dual := (2,[(0,1),(1,1)])
private def v144 : List Dual := [d48,d49,d28,d12,d143,d8,d12]
private theorem s5 : Safe r141 r38 r43 3 := safeMove p142 v144 (by decide +kernel) s4
private def r145 : List F := [f70,f29,f30,f31,f32,f33,f34,f5]
private theorem s6 : Safe r145 r38 r43 3 := safeCut f44 s1 s5
private def r146 : List F := [f29,f30,f31,f32,f33,f34,f5]
theorem closed : Safe r146 r38 r43 3 := safeCut f0 s0 s6
end FiveCert.Chamber.Replay.Gap15Run14Part3

namespace FiveCert.Chamber.Replay.Gap15Run14Part4
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨2,0,-1,0,0,0⟩
private def f1 : F := ⟨1,0,0,0,0,0⟩
private def f2 : F := ⟨0,0,1,0,0,0⟩
private def f3 : F := ⟨2,0,0,0,0,0⟩
private def f4 : F := ⟨-1,1,-2,0,0,0⟩
private def f5 : F := ⟨-1,0,1,0,0,0⟩
private def p6 : Plan := ⟨[((0,9),f1),((1,9),f2),((2,9),f3),((2,8),f2),((2,7),f4),((3,7),f3),((4,7),f5),((5,7),f5)],6,f3⟩
private def d7 : Dual := (1,[(6,1)])
private def d8 : Dual := (1,[(1,1)])
private def d9 : Dual := (1,[(4,1)])
private def d10 : Dual := (1,[(0,1)])
private def v11 : List Dual := [d7,d7,d8,d9,d9,d10,d9]
private def f12 : F := ⟨3,0,0,0,0,0⟩
private def f13 : F := ⟨-3,0,2,0,0,0⟩
private def p14 : Plan := ⟨[((1,9),f12),((1,8),f5),((2,8),f1),((2,7),f5),((3,7),f3),((3,6),f13),((4,6),f3),((4,5),f4)],5,f3⟩
private def d15 : Dual := (1,[(4,2)])
private def v16 : List Dual := [d9,d9,d15,d8]
private def f17 : F := ⟨-2,0,2,0,0,0⟩
private def f18 : F := ⟨3,0,-1,0,0,0⟩
private def p19 : Plan := ⟨[((0,9),f1),((1,9),f1),((1,8),f4),((2,8),f12),((2,7),f5),((3,7),f17),((4,6),f17),((4,5),f18)],5,f17⟩
private def d20 : Dual := (1,[(4,1),(6,1)])
private def d21 : Dual := (1,[(6,2)])
private def d22 : Dual := (1,[(0,2)])
private def v23 : List Dual := [d8,d9,d20,d20,d10,d21,d22,d15]
private def d24 : Dual := (1,[(18,1)])
private def t0 : Tree := (.step p6 v11 (.step p14 v16 (.step p19 v23 (.endAt d24))))
private def f25 : F := ⟨-2,1,-2,0,0,0⟩
private def f26 : F := ⟨-2,1,-1,0,0,0⟩
private def f27 : F := ⟨0,1,-1,0,0,0⟩
private def f28 : F := ⟨-2,0,1,0,0,0⟩
private def f29 : F := ⟨-1,1,0,0,0,0⟩
private def r30 : List F := [f0,f25,f26,f27,f28,f29,f5]
private def f31 : F := ⟨1,1,-1,0,0,0⟩
private def f32 : F := ⟨3,0,1,0,0,0⟩
private def r33 : List F := [f1,f2,f31,f3,f5,f5,f3,f31,f2,f32]
private def f34 : F := ⟨0,0,0,0,0,0⟩
private def f35 : F := ⟨4,1,1,0,0,0⟩
private def f36 : F := ⟨1,1,1,0,0,0⟩
private def f37 : F := ⟨2,0,1,0,0,0⟩
private def r38 : List F := [f34,f34,f34,f34,f35,f36,f1,f34,f34,f37]
private theorem s0 : Safe r30 r33 r38 3 := checks_sound t0 (by decide +kernel)
private def f39 : F := ⟨4,0,-1,0,0,0⟩
private def p40 : Plan := ⟨[((0,9),f1),((1,9),f2),((2,9),f3),((2,8),f2),((2,7),f4),((3,7),f3),((4,7),f5),((5,7),f1),((5,6),f28)],6,f39⟩
private def d41 : Dual := (1,[(7,1)])
private def d42 : Dual := (1,[(2,1)])
private def d43 : Dual := (1,[(5,1)])
private def v44 : List Dual := [d41,d41,d42,d43,d8,d10]
private def f45 : F := ⟨-6,0,3,0,0,0⟩
private def f46 : F := ⟨-5,0,3,0,0,0⟩
private def f47 : F := ⟨-3,1,-1,0,0,0⟩
private def p48 : Plan := ⟨[((0,9),f1),((1,9),f39),((1,8),f45),((2,8),f39),((2,7),f5),((3,7),f39),((3,6),f46),((4,6),f39),((4,5),f47)],5,f39⟩
private def d49 : Dual := (1,[(2,1),(6,2)])
private def d50 : Dual := (1,[(6,3)])
private def d51 : Dual := (1,[(3,1),(6,1)])
private def v52 : List Dual := [d10,d49,d10,d7,d10,d50,d10,d51,d8]
private def p53 : Plan := ⟨[((0,9),f1),((1,9),f39),((1,8),f47),((2,8),f39),((2,7),f45),((3,7),f39),((3,6),f46),((4,6),f39),((4,5),f5)],5,f39⟩
private def v54 : List Dual := [d10,d51,d10,d49,d10,d50,d10,d7,d8]
private def f55 : F := ⟨-1,0,2,0,0,0⟩
private def f56 : F := ⟨1,1,-2,0,0,0⟩
private def p57 : Plan := ⟨[((0,9),f1),((1,8),f17),((2,7),f12),((3,6),f55),((4,5),f56)],5,f34⟩
private def d58 : Dual := (1,[(6,1),(8,1)])
private def d59 : Dual := (1,[(8,2)])
private def d60 : Dual := (1,[(3,1)])
private def v61 : List Dual := [d58,d59,d60,d8,d10]
private def p62 : Plan := ⟨[((0,9),f1),((1,8),f56),((2,7),f17),((3,6),f55),((4,5),f12)],5,f34⟩
private def v63 : List Dual := [d60,d58,d59]
private def t1 : Tree := (.step p40 v44 (.cut f18 (.step p48 v52 (.step p53 v54 (.endAt d24))) (.step p57 v61 (.step p62 v63 (.endAt d24)))))
private def f64 : F := ⟨-3,0,1,0,0,0⟩
private def r65 : List F := [f39,f64,f25,f26,f27,f28,f29,f5]
private theorem s1 : Safe r65 r33 r38 3 := checks_sound t1 (by decide +kernel)
private def f66 : F := ⟨-7,0,1,0,0,0⟩
private def f67 : F := ⟨-8,0,1,0,0,0⟩
private def f68 : F := ⟨-5,-1,3,0,0,0⟩
private def f69 : F := ⟨-6,-1,3,0,0,0⟩
private def f70 : F := ⟨-6,-2,5,0,0,0⟩
private def f71 : F := ⟨-4,0,1,0,0,0⟩
private def f72 : F := ⟨6,0,0,0,0,0⟩
private def p73 : Plan := ⟨[((0,9),f1),((1,9),f71),((1,8),f72),((2,8),f12),((3,8),f66),((3,7),f12),((3,6),f32),((4,6),f56),((5,6),f56)],6,f70⟩
private def v74 : List Dual := [d43,d60,d41,d41,d10]
private def f75 : F := ⟨-7,-2,5,0,0,0⟩
private def f76 : F := ⟨-13,-3,7,0,0,0⟩
private def f77 : F := ⟨-14,-3,7,0,0,0⟩
private def f78 : F := ⟨3,3,-6,0,0,0⟩
private def f79 : F := ⟨7,1,-2,0,0,0⟩
private def f80 : F := ⟨12,2,-4,0,0,0⟩
private def f81 : F := ⟨2,2,-4,0,0,0⟩
private def p82 : Plan := ⟨[((0,9),f1),((1,9),f70),((1,8),f78),((2,8),f79),((3,8),f76),((3,7),f79),((3,6),f80),((4,6),f70),((4,5),f81)],5,f70⟩
private def d83 : Dual := (1,[(10,3)])
private def d84 : Dual := (1,[(10,1)])
private def d85 : Dual := (1,[(10,2)])
private def v86 : List Dual := [d42,d83,d84,d10,d84,d85,d42,d85,d60]
private def f87 : F := ⟨-1,-1,3,0,0,0⟩
private def f88 : F := ⟨-11,-1,3,0,0,0⟩
private def p89 : Plan := ⟨[((0,9),f1),((1,9),f70),((1,8),f78),((2,8),f79),((3,7),f79),((3,6),f87),((4,6),f79),((4,5),f88)],5,f79⟩
private def d90 : Dual := (8,[(1,3),(2,5),(10,11)])
private def v91 : List Dual := [d42,d83,d84,d84,d43,d84,d90,d84,d8,d10]
private def f92 : F := ⟨13,3,-7,0,0,0⟩
private def p93 : Plan := ⟨[((0,9),f1),((1,9),f70),((1,8),f78),((2,8),f70),((2,7),f92),((3,7),f70),((3,6),f80),((4,6),f70),((4,5),f81)],5,f70⟩
private def d94 : Dual := (1,[(9,3)])
private def d95 : Dual := (1,[(9,2)])
private def v96 : List Dual := [d8,d94,d8,d10,d8,d95,d8,d95,d42]
private def f97 : F := ⟨6,0,1,0,0,0⟩
private def p98 : Plan := ⟨[((0,9),f1),((1,8),f47),((2,7),f79),((3,6),f97),((4,5),f71)],5,f34⟩
private def d99 : Dual := (1,[(8,1),(11,1)])
private def d100 : Dual := (1,[(8,1)])
private def v101 : List Dual := [d99,d100,d7,d8,d10]
private def f102 : F := ⟨6,2,-5,0,0,0⟩
private def p103 : Plan := ⟨[((0,9),f1),((1,9),f71),((1,8),f72),((2,8),f12),((3,8),f66),((3,7),f12),((3,6),f32),((4,6),f56),((5,6),f68)],5,f102⟩
private def v104 : List Dual := [d43,d60,d41,d8,d10]
private def f105 : F := ⟨-15,-3,9,0,0,0⟩
private def f106 : F := ⟨1,-1,3,0,0,0⟩
private def f107 : F := ⟨0,-2,6,0,0,0⟩
private def f108 : F := ⟨-10,-2,6,0,0,0⟩
private def p109 : Plan := ⟨[((0,9),f1),((1,9),f102),((1,8),f105),((2,8),f102),((2,7),f106),((3,7),f102),((3,6),f107),((4,6),f102),((4,5),f108)],5,f102⟩
private def d110 : Dual := (1,[(1,1),(2,2)])
private def d111 : Dual := (1,[(2,2)])
private def d112 : Dual := (1,[(1,1),(2,1)])
private def v113 : List Dual := [d10,d110,d10,d42,d10,d111,d10,d112,d10]
private def t2 : Tree := (.cut f70 (.step p73 v74 (.cut f75 (.cut f76 (.cut f77 (.step p82 v86 (.endAt d24)) (.step p89 v91 (.endAt d24))) (.step p93 v96 (.endAt d24))) (.step p98 v101 (.endAt d24)))) (.step p103 v104 (.step p109 v113 (.endAt d24))))
private def f114 : F := ⟨-5,0,1,0,0,0⟩
private def r115 : List F := [f69,f68,f67,f66,f114,f64,f25,f26,f27,f28,f29,f5]
private def r116 : List F := [f1,f37,f12,f55,f56,f56,f55,f12,f37,f64]
private theorem s2 : Safe r115 r116 r38 2 := checks_sound t2 (by decide +kernel)
private def p117 : Plan := ⟨[((0,9),f1),((1,9),f71),((1,8),f72),((2,8),f12),((3,8),f66),((3,7),f12),((3,6),f32),((4,6),f56)],5,f56⟩
private def v118 : List Dual := [d9,d42,d7,d7,d8,d10]
private def f119 : F := ⟨2,1,-2,0,0,0⟩
private def f120 : F := ⟨-4,-1,3,0,0,0⟩
private def f121 : F := ⟨0,1,-2,0,0,0⟩
private def f122 : F := ⟨5,-1,3,0,0,0⟩
private def p123 : Plan := ⟨[((1,9),f119),((1,8),f120),((2,8),f121),((2,7),f72),((3,7),f56),((3,6),f122),((4,6),f71)],5,f71⟩
private def d124 : Dual := (2,[(4,1),(5,1)])
private def v125 : List Dual := [d7,d8,d7,d7,d8,d9,d124,d10,d8]
private def d126 : Dual := (5,[(2,1),(20,1),(22,1)])
private def t3 : Tree := (.step p117 v118 (.step p123 v125 (.endAt d126)))
private def f127 : F := ⟨5,1,-3,0,0,0⟩
private def r128 : List F := [f127,f68,f67,f66,f114,f64,f25,f26,f27,f28,f29,f5]
private theorem s3 : Safe r128 r116 r38 2 := checks_sound t3 (by decide +kernel)
private def r129 : List F := [f68,f67,f66,f114,f64,f25,f26,f27,f28,f29,f5]
private theorem s4 : Safe r129 r116 r38 2 := safeCut f69 s2 s3
private def p130 : Plan := ⟨[((0,9),f1),((1,9),f71),((1,8),f72),((2,8),f12),((3,8),f66),((3,7),f12),((3,6),f32),((4,6),f71),((4,5),f127)],5,f71⟩
private def d131 : Dual := (2,[(3,1),(4,1)])
private def v132 : List Dual := [d60,d8,d60,d10,d131]
private def f133 : F := ⟨10,0,0,0,0,0⟩
private def p134 : Plan := ⟨[((0,9),f1),((1,9),f71),((1,8),f127),((2,8),f71),((2,7),f72),((3,7),f71),((3,6),f133),((4,6),f71)],5,f71⟩
private def v135 : List Dual := [d60,d10,d60,d60,d60,d131]
private def d136 : Dual := (6,[(16,1),(21,1)])
private def t5 : Tree := (.step p130 v132 (.step p134 v135 (.endAt d136)))
private def f137 : F := ⟨4,1,-3,0,0,0⟩
private def r138 : List F := [f137,f67,f66,f114,f64,f25,f26,f27,f28,f29,f5]
private theorem s5 : Safe r138 r116 r38 2 := checks_sound t5 (by decide +kernel)
private def r139 : List F := [f67,f66,f114,f64,f25,f26,f27,f28,f29,f5]
private theorem s6 : Safe r139 r116 r38 2 := safeCut f68 s4 s5
private def f140 : F := ⟨2,-1,2,0,0,0⟩
private def f141 : F := ⟨-4,0,2,0,0,0⟩
private def p142 : Plan := ⟨[((0,9),f1),((1,9),f71),((1,8),f72),((2,8),f12),((3,7),f12),((3,6),f141),((4,6),f56)],5,f56⟩
private def d143 : Dual := (1,[(4,1),(8,1)])
private def v144 : List Dual := [d60,d143,d43,d43,d10,d43,d42,d8]
private def f145 : F := ⟨-2,-1,4,0,0,0⟩
private def p146 : Plan := ⟨[((1,9),f119),((1,8),f120),((2,8),f121),((2,7),f72),((3,7),f56),((3,6),f145),((4,6),f12)],5,f12⟩
private def d147 : Dual := (1,[(0,1),(2,1)])
private def d148 : Dual := (1,[(0,1),(4,1),(8,1)])
private def v149 : List Dual := [d43,d147,d43,d43,d148,d43,d10]
private def d150 : Dual := (4,[(2,1),(25,1)])
private def p151 : Plan := ⟨[((0,9),f1),((1,9),f71),((1,8),f72),((2,8),f12),((3,7),f12),((3,6),f141),((4,6),f12),((4,5),f25)],5,f12⟩
private def v152 : List Dual := [d60,d143,d10,d42,d8]
private def f153 : F := ⟨-9,1,-1,0,0,0⟩
private def p154 : Plan := ⟨[((0,9),f1),((1,9),f12),((1,8),f153),((2,8),f12),((2,7),f72),((3,7),f12),((3,6),f141),((4,6),f12)],5,f12⟩
private def v155 : List Dual := [d147,d143]
private def d156 : Dual := (5,[(16,1)])
private def t7 : Tree := (.cut f140 (.step p142 v144 (.step p146 v149 (.endAt d150))) (.step p151 v152 (.step p154 v155 (.endAt d156))))
private def f157 : F := ⟨7,0,-1,0,0,0⟩
private def r158 : List F := [f157,f66,f114,f64,f25,f26,f27,f28,f29,f5]
private theorem s7 : Safe r158 r116 r38 2 := checks_sound t7 (by decide +kernel)
private def r159 : List F := [f66,f114,f64,f25,f26,f27,f28,f29,f5]
private theorem s8 : Safe r159 r116 r38 2 := safeCut f67 s6 s7
private def p160 : Plan := ⟨[((0,9),f1),((1,9),f71),((1,8),f72),((2,8),f71),((2,7),f157),((3,7),f71),((3,6),f32),((4,6),f71),((4,5),f127)],5,f71⟩
private def d161 : Dual := (1,[(0,1),(3,1)])
private def d162 : Dual := (2,[(1,1),(2,1)])
private def v163 : List Dual := [d8,d8,d10,d8,d8,d161,d162]
private def p164 : Plan := ⟨[((0,9),f1),((1,9),f71),((1,8),f127),((2,8),f71),((2,7),f72),((3,7),f71),((3,6),f32),((4,6),f71),((4,5),f157)],5,f71⟩
private def v165 : List Dual := [d8,d161,d8,d8,d8,d10,d162]
private def t9 : Tree := (.step p160 v163 (.step p164 v165 (.endAt d24)))
private def f166 : F := ⟨6,0,-1,0,0,0⟩
private def r167 : List F := [f166,f114,f64,f25,f26,f27,f28,f29,f5]
private theorem s9 : Safe r167 r116 r38 2 := checks_sound t9 (by decide +kernel)
private def r168 : List F := [f114,f64,f25,f26,f27,f28,f29,f5]
private theorem s10 : Safe r168 r116 r38 2 := safeCut f66 s8 s9
private def p169 : Plan := ⟨[((0,9),f1),((1,9),f2),((2,9),f3),((2,8),f2),((2,7),f4),((3,7),f3),((4,7),f5),((5,7),f1),((5,6),f3)],5,f71⟩
private def d170 : Dual := (2,[(0,1),(1,1)])
private def v171 : List Dual := [d41,d41,d42,d43,d170]
private theorem s11 : Safe r168 r33 r38 3 := safeMove p169 v171 (by decide +kernel) s10
private def r172 : List F := [f64,f25,f26,f27,f28,f29,f5]
private theorem s12 : Safe r172 r33 r38 3 := safeCut f39 s1 s11
private def r173 : List F := [f25,f26,f27,f28,f29,f5]
theorem closed : Safe r173 r33 r38 3 := safeCut f0 s0 s12
end FiveCert.Chamber.Replay.Gap15Run14Part4

namespace FiveCert.Chamber.Replay.Gap15Run14Part5
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨3,-1,-1,0,0,0⟩
private def f1 : F := ⟨2,-1,-1,0,0,0⟩
private def f2 : F := ⟨1,0,0,0,0,0⟩
private def f3 : F := ⟨0,0,1,0,0,0⟩
private def f4 : F := ⟨0,1,0,0,0,0⟩
private def f5 : F := ⟨-1,1,1,0,0,0⟩
private def f6 : F := ⟨2,-1,0,0,0,0⟩
private def p7 : Plan := ⟨[((0,9),f2),((1,9),f3),((2,9),f4),((3,9),f0),((3,8),f5),((6,7),f4)],6,f6⟩
private def d8 : Dual := (1,[(4,1)])
private def d9 : Dual := (1,[(3,1)])
private def d10 : Dual := (1,[(0,1)])
private def d11 : Dual := (1,[(3,1),(4,1)])
private def d12 : Dual := (1,[(1,1),(4,1)])
private def d13 : Dual := (1,[(0,1),(4,1)])
private def v14 : List Dual := [d8,d9,d10,d11,d9,d12,d13,d9]
private def f15 : F := ⟨-2,2,1,0,0,0⟩
private def p16 : Plan := ⟨[((0,9),f2),((1,9),f6),((1,8),f15),((2,8),f4),((3,7),f0),((4,6),f5)],5,f5⟩
private def d17 : Dual := (1,[(3,2),(4,1)])
private def d18 : Dual := (1,[(0,2)])
private def d19 : Dual := (1,[(3,2),(4,2)])
private def d20 : Dual := (1,[(0,2),(4,1)])
private def d21 : Dual := (1,[(0,2),(4,2)])
private def d22 : Dual := (1,[(3,2)])
private def v23 : List Dual := [d13,d17,d9,d10,d11,d8,d18,d19,d17,d20,d21,d22]
private def f24 : F := ⟨0,1,1,0,0,0⟩
private def f25 : F := ⟨4,-2,-1,0,0,0⟩
private def f26 : F := ⟨-4,3,2,0,0,0⟩
private def p27 : Plan := ⟨[((1,9),f24),((1,8),f25),((2,7),f26),((3,7),f4),((4,6),f0)],5,f0⟩
private def d28 : Dual := (1,[(3,3),(4,2)])
private def d29 : Dual := (1,[(1,1)])
private def v30 : List Dual := [d8,d20,d28,d9,d10,d29,d17,d20,d13,d9,d11,d10]
private def d31 : Dual := (2,[(2,1),(23,1),(24,1)])
private def f32 : F := ⟨2,0,-1,0,0,0⟩
private def f33 : F := ⟨-2,1,1,0,0,0⟩
private def f34 : F := ⟨4,-1,-1,0,0,0⟩
private def p35 : Plan := ⟨[((0,9),f2),((1,9),f3),((2,9),f4),((3,8),f3),((3,7),f32),((6,7),f33)],6,f34⟩
private def d36 : Dual := (1,[(2,1)])
private def v37 : List Dual := [d8,d9,d8,d36,d10,d29,d29,d10]
private def f38 : F := ⟨-6,2,3,0,0,0⟩
private def f39 : F := ⟨-4,2,1,0,0,0⟩
private def p40 : Plan := ⟨[((0,9),f2),((1,9),f34),((1,8),f38),((2,8),f34),((2,7),f39),((4,7),f34),((4,5),f33)],5,f34⟩
private def d41 : Dual := (1,[(0,2),(2,1)])
private def v42 : List Dual := [d29,d20,d29,d41,d29,d10,d29]
private def f43 : F := ⟨14,-4,-5,0,0,0⟩
private def p44 : Plan := ⟨[((0,9),f2),((1,9),f34),((1,8),f33),((2,8),f38),((3,7),f38),((3,6),f43),((4,6),f39)],5,f39⟩
private def d45 : Dual := (1,[(1,4),(2,1)])
private def d46 : Dual := (1,[(0,1),(3,1)])
private def d47 : Dual := (1,[(4,2)])
private def d48 : Dual := (1,[(2,2)])
private def d49 : Dual := (1,[(1,3),(2,1)])
private def d50 : Dual := (1,[(0,3),(4,1)])
private def v51 : List Dual := [d29,d10,d20,d20,d45,d41,d46,d47,d48,d49,d50]
private def d52 : Dual := (3,[(16,1),(21,1)])
private def t0 : Tree := (.cut f1 (.step p7 v14 (.step p16 v23 (.step p27 v30 (.endAt d31)))) (.step p35 v37 (.step p40 v42 (.step p44 v51 (.endAt d52)))))
private def f53 : F := ⟨1,0,-1,0,0,0⟩
private def f54 : F := ⟨-1,1,0,0,0,0⟩
private def f55 : F := ⟨-1,0,1,0,0,0⟩
private def r56 : List F := [f0,f53,f54,f55]
private def f57 : F := ⟨2,0,0,0,0,0⟩
private def f58 : F := ⟨0,0,0,0,0,0⟩
private def f59 : F := ⟨4,0,0,0,0,0⟩
private def r60 : List F := [f2,f3,f4,f57,f58,f58,f57,f4,f3,f59]
private def f61 : F := ⟨4,1,1,0,0,0⟩
private def f62 : F := ⟨1,1,1,0,0,0⟩
private def f63 : F := ⟨2,0,1,0,0,0⟩
private def r64 : List F := [f58,f58,f58,f58,f61,f62,f2,f58,f58,f63]
private theorem s0 : Safe r56 r60 r64 3 := checks_sound t0 (by decide +kernel)
private def f65 : F := ⟨3,-1,0,0,0,0⟩
private def f66 : F := ⟨3,0,-1,0,0,0⟩
private def f67 : F := ⟨-3,1,1,0,0,0⟩
private def f68 : F := ⟨-2,1,0,0,0,0⟩
private def f69 : F := ⟨4,-1,0,0,0,0⟩
private def p70 : Plan := ⟨[((0,9),f2),((1,9),f3),((2,9),f66),((2,8),f67),((3,7),f57),((6,7),f68)],6,f69⟩
private def d71 : Dual := (1,[(1,1),(2,1)])
private def v72 : List Dual := [d8,d36,d29,d71,d10,d10,d71]
private def f73 : F := ⟨-6,2,1,0,0,0⟩
private def f74 : F := ⟨-1,1,-1,0,0,0⟩
private def f75 : F := ⟨5,-1,-1,0,0,0⟩
private def p76 : Plan := ⟨[((0,9),f2),((1,9),f69),((1,8),f73),((2,8),f69),((2,7),f74),((3,7),f67),((4,6),f67),((4,5),f75)],5,f67⟩
private def d77 : Dual := (1,[(1,2),(2,1)])
private def d78 : Dual := (1,[(1,1),(2,2)])
private def d79 : Dual := (1,[(0,1),(2,1)])
private def d80 : Dual := (2,[(1,1),(3,1),(4,1)])
private def v81 : List Dual := [d10,d77,d10,d78,d29,d29,d79,d80,d41,d77]
private def f82 : F := ⟨12,-3,-2,0,0,0⟩
private def f83 : F := ⟨-8,3,0,0,0,0⟩
private def p84 : Plan := ⟨[((0,9),f2),((1,9),f67),((1,8),f82),((2,8),f67),((2,7),f73),((3,7),f69),((4,6),f69),((4,5),f83)],5,f69⟩
private def d85 : Dual := (1,[(0,3),(2,2)])
private def d86 : Dual := (1,[(1,3),(2,3)])
private def v87 : List Dual := [d29,d85,d29,d77,d10,d10,d86,d10,d77,d41]
private def d88 : Dual := (1,[(18,1)])
private def f89 : F := ⟨-3,1,0,0,0,0⟩
private def p90 : Plan := ⟨[((0,9),f2),((1,9),f3),((2,9),f66),((2,8),f3),((2,7),f89),((3,7),f57),((6,7),f2)],6,f2⟩
private def v91 : List Dual := [d8,d36,d8,d10]
private def p92 : Plan := ⟨[((0,9),f2),((1,9),f2),((1,8),f3),((2,8),f2),((2,7),f32),((3,7),f3),((4,6),f3),((4,5),f74)],5,f3⟩
private def v93 : List Dual := [d8,d36,d8,d8,d78,d36,d8]
private def f94 : F := ⟨0,1,-2,0,0,0⟩
private def p95 : Plan := ⟨[((0,9),f2),((1,9),f3),((1,8),f94),((2,8),f3),((2,7),f3),((3,7),f2),((4,6),f2),((4,5),f2)],5,f2⟩
private def d96 : Dual := (1,[(1,1),(2,3)])
private def v97 : List Dual := [d8,d96,d8,d8,d8,d36]
private def t1 : Tree := (.cut f65 (.step p70 v72 (.step p76 v81 (.step p84 v87 (.endAt d88)))) (.step p90 v91 (.step p92 v93 (.step p95 v97 (.endAt d88)))))
private def f98 : F := ⟨-4,1,1,0,0,0⟩
private def r99 : List F := [f98,f53,f54,f55]
private theorem s1 : Safe r99 r60 r64 3 := checks_sound t1 (by decide +kernel)
private def r100 : List F := [f53,f54,f55]
private theorem s2 : Safe r100 r60 r64 3 := safeCut f0 s0 s1
private def f101 : F := ⟨3,0,0,0,0,0⟩
private def p102 : Plan := ⟨[((0,9),f2),((1,8),f4),((2,8),f2),((4,7),f2),((4,5),f3)],5,f101⟩
private def v103 : List Dual := [d29,d36,d36,d10]
private def f104 : F := ⟨1,0,1,0,0,0⟩
private def f105 : F := ⟨3,0,1,0,0,0⟩
private def f106 : F := ⟨1,1,0,0,0,0⟩
private def r107 : List F := [f2,f4,f2,f58,f104,f105,f58,f2,f106,f3]
theorem closed : Safe r100 r107 r64 4 := safeMove p102 v103 (by decide +kernel) s2
end FiveCert.Chamber.Replay.Gap15Run14Part5

namespace FiveCert.Chamber.Replay.Gap15Run14Part6
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-2,0,1,0,0,0⟩
private def f1 : F := ⟨-3,0,1,0,0,0⟩
private def f2 : F := ⟨3,-2,-1,0,0,0⟩
private def f3 : F := ⟨1,0,0,0,0,0⟩
private def f4 : F := ⟨1,-1,0,0,0,0⟩
private def f5 : F := ⟨-1,1,1,0,0,0⟩
private def f6 : F := ⟨-2,2,1,0,0,0⟩
private def p7 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f3),((3,9),f3),((4,9),f5),((5,8),f4),((5,7),f6)],6,f3⟩
private def d8 : Dual := (1,[(3,1)])
private def d9 : Dual := (1,[(2,1)])
private def d10 : Dual := (1,[(1,1)])
private def d11 : Dual := (1,[(0,1)])
private def v12 : List Dual := [d8,d9,d8,d10,d11,d10,d8]
private def f13 : F := ⟨2,0,0,0,0,0⟩
private def f14 : F := ⟨-2,1,1,0,0,0⟩
private def p15 : Plan := ⟨[((1,9),f13),((1,8),f4),((2,7),f6),((3,7),f3),((3,6),f4),((4,6),f3),((4,5),f14)],5,f3⟩
private def v16 : List Dual := [d8,d10,d8,d10]
private def f17 : F := ⟨-2,3,1,0,0,0⟩
private def p18 : Plan := ⟨[((0,9),f3),((1,8),f14),((2,8),f13),((2,7),f4),((3,7),f4),((4,6),f4),((4,5),f17)],5,f4⟩
private def v19 : List Dual := [d10,d8,d8,d8,d10,d8,d8]
private def d20 : Dual := (1,[(6,1)])
private def t0 : Tree := (.step p7 v12 (.step p15 v16 (.step p18 v19 (.endAt d20))))
private def f21 : F := ⟨0,-1,0,0,0,0⟩
private def f22 : F := ⟨-1,0,1,0,0,0⟩
private def r23 : List F := [f2,f1,f0,f21,f22]
private def f24 : F := ⟨3,1,1,0,0,0⟩
private def r25 : List F := [f3,f4,f3,f3,f5,f5,f3,f3,f4,f24]
private def f26 : F := ⟨0,0,0,0,0,0⟩
private def f27 : F := ⟨4,1,1,0,0,0⟩
private def f28 : F := ⟨1,1,1,0,0,0⟩
private def f29 : F := ⟨2,0,1,0,0,0⟩
private def r30 : List F := [f26,f26,f26,f26,f27,f28,f3,f26,f26,f29]
private theorem s0 : Safe r23 r25 r30 3 := checks_sound t0 (by decide +kernel)
private def f31 : F := ⟨4,-2,-1,0,0,0⟩
private def f32 : F := ⟨-3,2,1,0,0,0⟩
private def p33 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f3),((3,9),f3),((4,9),f5),((5,8),f4),((5,7),f3),((5,6),f32)],6,f31⟩
private def d34 : Dual := (1,[(4,1)])
private def v35 : List Dual := [d34,d8,d34,d10,d11,d34]
private def f36 : F := ⟨2,-1,0,0,0,0⟩
private def p37 : Plan := ⟨[((0,9),f3),((1,8),f14),((2,7),f13),((3,6),f36),((4,5),f5)],5,f26⟩
private def v38 : List Dual := [d9,d34,d8,d11,d10]
private def p39 : Plan := ⟨[((0,9),f3),((1,8),f5),((2,7),f14),((3,6),f36),((4,5),f13)],5,f26⟩
private def v40 : List Dual := [d8,d9,d34]
private def d41 : Dual := (1,[(18,1)])
private def t1 : Tree := (.step p33 v35 (.step p37 v38 (.step p39 v40 (.endAt d41))))
private def f42 : F := ⟨-4,2,1,0,0,0⟩
private def r43 : List F := [f31,f42,f1,f0,f21,f22]
private theorem s1 : Safe r43 r25 r30 3 := checks_sound t1 (by decide +kernel)
private def f44 : F := ⟨-6,3,1,0,0,0⟩
private def f45 : F := ⟨-7,3,1,0,0,0⟩
private def f46 : F := ⟨-8,3,1,0,0,0⟩
private def f47 : F := ⟨-9,3,1,0,0,0⟩
private def f48 : F := ⟨-10,4,1,0,0,0⟩
private def f49 : F := ⟨-11,4,1,0,0,0⟩
private def f50 : F := ⟨-13,5,1,0,0,0⟩
private def f51 : F := ⟨-14,5,1,0,0,0⟩
private def f52 : F := ⟨-17,6,1,0,0,0⟩
private def f53 : F := ⟨-18,6,1,0,0,0⟩
private def f54 : F := ⟨5,-2,0,0,0,0⟩
private def f55 : F := ⟨4,-1,0,0,0,0⟩
private def f56 : F := ⟨-12,4,1,0,0,0⟩
private def p57 : Plan := ⟨[((0,9),f3),((1,9),f54),((2,9),f55),((3,9),f55),((4,9),f52),((4,8),f54),((4,7),f55),((5,6),f55)],5,f56⟩
private def d58 : Dual := (1,[(14,2)])
private def d59 : Dual := (1,[(14,1)])
private def d60 : Dual := (2,[(3,1),(4,1),(14,1)])
private def v61 : List Dual := [d58,d59,d59,d11,d58,d59,d59,d60]
private def p62 : Plan := ⟨[((0,9),f3),((1,9),f54),((2,9),f55),((3,9),f55),((4,8),f54),((4,7),f50),((5,6),f55)],5,f56⟩
private def v63 : List Dual := [d58,d59,d59,d58,d9,d59,d60,d11,d10,d10,d11]
private def f64 : F := ⟨17,-6,-1,0,0,0⟩
private def p65 : Plan := ⟨[((0,9),f3),((1,9),f54),((2,9),f55),((3,9),f50),((3,8),f64),((4,8),f56),((4,7),f55),((5,6),f55)],5,f56⟩
private def d66 : Dual := (1,[(13,2)])
private def d67 : Dual := (1,[(13,1)])
private def d68 : Dual := (1,[(2,1),(13,1)])
private def d69 : Dual := (2,[(2,1),(3,1),(13,1)])
private def v70 : List Dual := [d66,d67,d10,d11,d68,d67,d67,d69]
private def f71 : F := ⟨-9,4,1,0,0,0⟩
private def p72 : Plan := ⟨[((0,9),f3),((1,9),f54),((2,9),f55),((3,8),f55),((4,8),f4),((4,7),f71),((5,6),f55)],5,f56⟩
private def d73 : Dual := (1,[(12,2)])
private def d74 : Dual := (1,[(12,1)])
private def d75 : Dual := (2,[(1,1),(2,1),(12,1)])
private def v76 : List Dual := [d73,d74,d74,d74,d8,d74,d75,d11,d10,d10,d11]
private def t2 : Tree := (.cut f51 (.cut f52 (.cut f53 (.step p57 v61 (.endAt d41)) (.step p62 v63 (.endAt d41))) (.step p65 v70 (.endAt d41))) (.step p72 v76 (.endAt d41)))
private def f77 : F := ⟨-5,2,1,0,0,0⟩
private def r78 : List F := [f50,f49,f48,f47,f46,f45,f44,f77,f42,f1,f0,f21,f22]
private def r79 : List F := [f3,f54,f55,f55,f46,f46,f55,f55,f54,f32]
private theorem s2 : Safe r78 r79 r30 1 := checks_sound t2 (by decide +kernel)
private def f80 : F := ⟨13,-5,-1,0,0,0⟩
private def f81 : F := ⟨12,-4,-1,0,0,0⟩
private def p82 : Plan := ⟨[((0,9),f3),((1,9),f54),((2,9),f71),((2,8),f80),((3,8),f55),((4,7),f46),((5,6),f46)],6,f81⟩
private def v83 : List Dual := [d73,d8,d10,d74,d34,d34,d10,d10,d11,d11,d10]
private def p84 : Plan := ⟨[((0,9),f3),((1,9),f54),((2,9),f71),((2,8),f80),((3,8),f46),((3,7),f81),((4,7),f46),((5,6),f46)],6,f81⟩
private def v85 : List Dual := [d73,d8,d10,d34,d11,d34,d34,d10]
private def t3 : Tree := (.cut f56 (.step p82 v83 (.endAt d41)) (.step p84 v85 (.endAt d41)))
private def f86 : F := ⟨12,-5,-1,0,0,0⟩
private def r87 : List F := [f86,f49,f48,f47,f46,f45,f44,f77,f42,f1,f0,f21,f22]
private theorem s3 : Safe r87 r79 r30 1 := checks_sound t3 (by decide +kernel)
private def r88 : List F := [f49,f48,f47,f46,f45,f44,f77,f42,f1,f0,f21,f22]
private theorem s4 : Safe r88 r79 r30 1 := safeCut f50 s2 s3
private def f89 : F := ⟨3,-1,0,0,0,0⟩
private def p90 : Plan := ⟨[((0,9),f3),((1,9),f36),((2,9),f13),((3,9),f36),((4,9),f48),((4,8),f36),((4,7),f13),((4,6),f36),((4,5),f89)],5,f42⟩
private def d91 : Dual := (1,[(10,1)])
private def d92 : Dual := (1,[(7,1)])
private def v93 : List Dual := [d91,d91,d11,d91,d91,d91,d92]
private def r94 : List F := [f3,f36,f13,f36,f5,f5,f36,f13,f36,f32]
private theorem s5 : Safe r88 r94 r30 2 := safeMove p90 v93 (by decide +kernel) s4
private def f95 : F := ⟨6,-2,0,0,0,0⟩
private def p96 : Plan := ⟨[((0,9),f3),((1,9),f36),((2,9),f13),((3,9),f36),((4,8),f36),((4,7),f13),((4,6),f36),((4,5),f45)],5,f95⟩
private def d97 : Dual := (1,[(10,2)])
private def v98 : List Dual := [d91,d91,d91,d91,d8,d97,d10,d11]
private def f99 : F := ⟨11,-4,-1,0,0,0⟩
private def p100 : Plan := ⟨[((0,9),f3),((1,9),f77),((2,9),f99),((2,8),f45),((3,8),f36),((3,7),f13),((4,7),f36),((5,6),f36)],6,f13⟩
private def d101 : Dual := (1,[(5,1),(10,1)])
private def v102 : List Dual := [d101,d11,d8,d91,d91,d91]
private def t6 : Tree := (.step p96 v98 (.step p100 v102 (.endAt d41)))
private def f103 : F := ⟨10,-4,-1,0,0,0⟩
private def r104 : List F := [f103,f48,f47,f46,f45,f44,f77,f42,f1,f0,f21,f22]
private theorem s6 : Safe r104 r94 r30 2 := checks_sound t6 (by decide +kernel)
private def r105 : List F := [f48,f47,f46,f45,f44,f77,f42,f1,f0,f21,f22]
private theorem s7 : Safe r105 r94 r30 2 := safeCut f49 s5 s6
private def p106 : Plan := ⟨[((0,9),f3),((1,9),f36),((2,9),f13),((3,9),f46),((3,8),f103),((4,8),f46),((4,7),f13),((4,6),f36),((4,5),f89)],5,f42⟩
private def d107 : Dual := (1,[(9,1)])
private def v108 : List Dual := [d107,d10,d11,d10,d107,d107,d20]
private def f109 : F := ⟨-7,4,1,0,0,0⟩
private def f110 : F := ⟨-8,4,1,0,0,0⟩
private def p111 : Plan := ⟨[((0,9),f3),((1,9),f54),((2,8),f55),((3,8),f4),((3,7),f109),((4,7),f36),((5,6),f36)],6,f110⟩
private def d112 : Dual := (1,[(9,2)])
private def v113 : List Dual := [d112,d107,d107,d9,d107,d107,d9,d11,d10,d10,d11]
private def t8 : Tree := (.step p106 v108 (.step p111 v113 (.endAt d41)))
private def f114 : F := ⟨9,-4,-1,0,0,0⟩
private def r115 : List F := [f114,f47,f46,f45,f44,f77,f42,f1,f0,f21,f22]
private theorem s8 : Safe r115 r94 r30 2 := checks_sound t8 (by decide +kernel)
private def r116 : List F := [f47,f46,f45,f44,f77,f42,f1,f0,f21,f22]
private theorem s9 : Safe r116 r94 r30 2 := safeCut f48 s7 s8
private def p117 : Plan := ⟨[((0,9),f3),((1,9),f36),((2,9),f13),((3,8),f36),((4,7),f13),((4,6),f36),((4,5),f77)],5,f55⟩
private def d118 : Dual := (1,[(8,1)])
private def d119 : Dual := (1,[(3,1),(8,1)])
private def v120 : List Dual := [d118,d118,d118,d119,d118,d10,d11]
private def f121 : F := ⟨-7,2,1,0,0,0⟩
private def f122 : F := ⟨0,1,0,0,0,0⟩
private def p123 : Plan := ⟨[((0,9),f3),((1,9),f55),((1,8),f121),((2,8),f55),((3,7),f13),((4,7),f36),((5,6),f36)],6,f122⟩
private def d124 : Dual := (1,[(1,1),(8,1)])
private def v125 : List Dual := [d118,d124,d118,d118,d118]
private def t10 : Tree := (.step p117 v120 (.step p123 v125 (.endAt d41)))
private def f126 : F := ⟨8,-3,-1,0,0,0⟩
private def r127 : List F := [f126,f46,f45,f44,f77,f42,f1,f0,f21,f22]
private theorem s10 : Safe r127 r94 r30 2 := checks_sound t10 (by decide +kernel)
private def r128 : List F := [f46,f45,f44,f77,f42,f1,f0,f21,f22]
private theorem s11 : Safe r128 r94 r30 2 := safeCut f47 s9 s10
private def f129 : F := ⟨-6,2,1,0,0,0⟩
private def p130 : Plan := ⟨[((0,9),f3),((1,9),f36),((2,9),f44),((2,8),f126),((3,8),f129),((3,7),f126),((4,7),f44),((4,6),f36),((4,5),f89)],5,f42⟩
private def d131 : Dual := (1,[(1,1),(7,1)])
private def v132 : List Dual := [d92,d10,d11,d131,d11,d10,d92,d92,d34]
private def f133 : F := ⟨8,-4,-1,0,0,0⟩
private def p134 : Plan := ⟨[((0,9),f3),((1,9),f42),((1,8),f114),((2,8),f42),((3,7),f13),((4,7),f129),((4,6),f126),((5,6),f44)],5,f133⟩
private def d135 : Dual := (1,[(0,1),(7,1)])
private def v136 : List Dual := [d8,d135,d8,d131,d11,d10,d135]
private def t12 : Tree := (.step p130 v132 (.step p134 v136 (.endAt d41)))
private def f137 : F := ⟨7,-3,-1,0,0,0⟩
private def r138 : List F := [f137,f45,f44,f77,f42,f1,f0,f21,f22]
private theorem s12 : Safe r138 r94 r30 2 := checks_sound t12 (by decide +kernel)
private def r139 : List F := [f45,f44,f77,f42,f1,f0,f21,f22]
private theorem s13 : Safe r139 r94 r30 2 := safeCut f46 s11 s12
private def p140 : Plan := ⟨[((0,9),f3),((1,9),f36),((2,8),f13),((3,7),f36),((4,6),f36),((4,5),f32)],5,f36⟩
private def v141 : List Dual := [d20,d20,d20,d8,d20,d20,d20,d10,d11]
private def p142 : Plan := ⟨[((0,9),f3),((1,9),f36),((1,8),f32),((2,8),f36),((3,7),f13),((4,6),f36)],5,f36⟩
private def v143 : List Dual := [d20,d8,d20,d20,d20,d20,d20]
private def d144 : Dual := (4,[(16,1),(26,1)])
private def t14 : Tree := (.step p140 v141 (.step p142 v143 (.endAt d144)))
private def f145 : F := ⟨6,-3,-1,0,0,0⟩
private def r146 : List F := [f145,f44,f77,f42,f1,f0,f21,f22]
private theorem s14 : Safe r146 r94 r30 2 := checks_sound t14 (by decide +kernel)
private def r147 : List F := [f44,f77,f42,f1,f0,f21,f22]
private theorem s15 : Safe r147 r94 r30 2 := safeCut f45 s13 s14
private def f148 : F := ⟨6,-2,-1,0,0,0⟩
private def p149 : Plan := ⟨[((0,9),f3),((1,9),f42),((1,8),f145),((2,8),f42),((2,7),f148),((3,7),f42),((3,6),f145),((4,6),f42),((4,5),f89)],5,f42⟩
private def d150 : Dual := (1,[(5,1)])
private def v151 : List Dual := [d10,d11,d10,d11,d10,d11,d10,d150,d9]
private def p152 : Plan := ⟨[((0,9),f3),((1,9),f42),((1,8),f89),((2,8),f42),((2,7),f145),((3,7),f42),((3,6),f145),((4,6),f42),((4,5),f148)],5,f42⟩
private def v153 : List Dual := [d10,d150,d10,d11,d10,d11,d10,d11,d9]
private def t16 : Tree := (.step p149 v151 (.step p152 v153 (.endAt d41)))
private def f154 : F := ⟨5,-3,-1,0,0,0⟩
private def r155 : List F := [f154,f77,f42,f1,f0,f21,f22]
private theorem s16 : Safe r155 r94 r30 2 := checks_sound t16 (by decide +kernel)
private def r156 : List F := [f77,f42,f1,f0,f21,f22]
private theorem s17 : Safe r156 r94 r30 2 := safeCut f44 s15 s16
private def p157 : Plan := ⟨[((0,9),f3),((1,9),f4),((2,9),f3),((3,9),f3),((4,9),f5),((5,8),f4),((5,7),f3),((5,6),f3)],5,f42⟩
private def v158 : List Dual := [d34,d8,d34,d10,d34]
private theorem s18 : Safe r156 r25 r30 3 := safeMove p157 v158 (by decide +kernel) s17
private def r159 : List F := [f42,f1,f0,f21,f22]
private theorem s19 : Safe r159 r25 r30 3 := safeCut f31 s1 s18
private def r160 : List F := [f1,f0,f21,f22]
private theorem s20 : Safe r160 r25 r30 3 := safeCut f2 s0 s19
private def f161 : F := ⟨1,1,0,0,0,0⟩
private def f162 : F := ⟨2,1,1,0,0,0⟩
private def p163 : Plan := ⟨[((0,9),f3),((2,9),f3),((4,9),f0),((4,8),f161),((4,7),f3),((4,5),f4)],5,f162⟩
private def v164 : List Dual := [d11,d9,d9]
private def f165 : F := ⟨1,0,1,0,0,0⟩
private def f166 : F := ⟨3,0,1,0,0,0⟩
private def f167 : F := ⟨0,0,1,0,0,0⟩
private def r168 : List F := [f3,f122,f3,f26,f165,f166,f26,f3,f161,f167]
private theorem s21 : Safe r160 r168 r30 4 := safeMove p163 v164 (by decide +kernel) s20
private def f169 : F := ⟨-1,-1,1,0,0,0⟩
private def f170 : F := ⟨4,1,0,0,0,0⟩
private def p171 : Plan := ⟨[((0,9),f3),((2,9),f3),((4,8),f161),((4,7),f3),((4,5),f169)],5,f170⟩
private def d172 : Dual := (1,[(1,1),(2,1)])
private def v173 : List Dual := [d172,d9,d10,d11]
private def p174 : Plan := ⟨[((0,9),f3),((1,9),f169),((2,9),f3),((3,9),f3),((4,9),f161),((5,8),f161),((6,7),f3)],7,f26⟩
private def d175 : Dual := (1,[(1,1),(2,2)])
private def v176 : List Dual := [d172,d175,d11,d11,d172]
private def f177 : F := ⟨0,-1,1,0,0,0⟩
private def f178 : F := ⟨2,1,0,0,0,0⟩
private def p179 : Plan := ⟨[((0,9),f3),((1,8),f177),((2,7),f3),((3,6),f178),((4,5),f161)],5,f26⟩
private def d180 : Dual := (1,[(2,1),(3,1)])
private def v181 : List Dual := [d180]
private def p182 : Plan := ⟨[((0,9),f3),((1,8),f161),((2,7),f177),((3,6),f178),((4,5),f3)],5,f26⟩
private def t22 : Tree := (.step p171 v173 (.step p174 v176 (.step p179 v181 (.step p182 v181 (.endAt d9)))))
private def f183 : F := ⟨2,0,-1,0,0,0⟩
private def r184 : List F := [f183,f0,f21,f22]
private theorem s22 : Safe r184 r168 r30 4 := checks_sound t22 (by decide +kernel)
private def r185 : List F := [f0,f21,f22]
private theorem s23 : Safe r185 r168 r30 4 := safeCut f1 s21 s22
private def f186 : F := ⟨3,0,0,0,0,0⟩
private def p187 : Plan := ⟨[((0,9),f3),((2,8),f3),((4,7),f3),((4,5),f167)],5,f186⟩
private def v188 : List Dual := [d9,d10,d10,d9,d11]
private def p189 : Plan := ⟨[((0,9),f3),((1,9),f167),((3,9),f13),((6,8),f167)],6,f183⟩
private def v190 : List Dual := [d9,d9,d11,d11,d9]
private def f191 : F := ⟨3,0,-1,0,0,0⟩
private def f192 : F := ⟨-1,0,2,0,0,0⟩
private def p193 : Plan := ⟨[((1,9),f191),((1,8),f192),((3,7),f167),((3,6),f183)],6,f167⟩
private def d194 : Dual := (1,[(2,2)])
private def v195 : List Dual := [d11,d194,d9,d11,d9,d11,d11,d9]
private def f196 : F := ⟨-2,0,3,0,0,0⟩
private def p197 : Plan := ⟨[((1,9),f183),((2,8),f191),((2,7),f196),((4,6),f167)],5,f167⟩
private def d198 : Dual := (1,[(2,3)])
private def d199 : Dual := (1,[(0,2)])
private def v200 : List Dual := [d11,d11,d198,d9,d11,d9,d199,d194,d11,d9,d194,d199]
private def d201 : Dual := (1,[(2,1),(20,1)])
private def t24 : Tree := (.step p187 v188 (.step p189 v190 (.step p193 v195 (.step p197 v200 (.endAt d201)))))
private def f202 : F := ⟨1,0,-1,0,0,0⟩
private def r203 : List F := [f202,f21,f22]
private theorem s24 : Safe r203 r168 r30 4 := checks_sound t24 (by decide +kernel)
private def r204 : List F := [f21,f22]
theorem closed : Safe r204 r168 r30 4 := safeCut f0 s23 s24
end FiveCert.Chamber.Replay.Gap15Run14Part6

namespace FiveCert.Chamber.Replay.Gap15Run14Part7
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,1,0,0,0,0⟩
private def f1 : F := ⟨2,-1,1,0,0,0⟩
private def f2 : F := ⟨1,-1,1,0,0,0⟩
private def f3 : F := ⟨1,0,0,0,0,0⟩
private def f4 : F := ⟨0,1,0,0,0,0⟩
private def p5 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f4),((4,8),f3),((5,7),f3)],7,f0⟩
private def d6 : Dual := (1,[(2,1)])
private def d7 : Dual := (1,[(3,1)])
private def d8 : Dual := (1,[(0,1)])
private def d9 : Dual := (1,[(2,1),(3,1)])
private def v10 : List Dual := [d6,d6,d7,d8,d9]
private def f11 : F := ⟨2,-1,0,0,0,0⟩
private def f12 : F := ⟨0,0,0,0,0,0⟩
private def p13 : Plan := ⟨[((1,9),f4),((1,7),f11),((2,7),f3),((3,6),f4),((4,5),f3)],5,f12⟩
private def d14 : Dual := (1,[(0,1),(3,1)])
private def v15 : List Dual := [d6,d14,d6,d6,d14]
private def f16 : F := ⟨2,0,0,0,0,0⟩
private def p17 : Plan := ⟨[((0,8),f3),((2,8),f3),((3,6),f16),((4,5),f3)],5,f12⟩
private def v18 : List Dual := [d6,d14,d6,d14]
private def d19 : Dual := (1,[(14,1)])
private def f20 : F := ⟨-2,1,0,0,0,0⟩
private def p21 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f4),((4,7),f3),((5,7),f3)],7,f20⟩
private def d22 : Dual := (1,[(1,1)])
private def v23 : List Dual := [d6,d8,d7,d22,d8]
private def f24 : F := ⟨3,-1,0,0,0,0⟩
private def f25 : F := ⟨1,1,0,0,0,0⟩
private def p26 : Plan := ⟨[((1,9),f0),((1,7),f24),((2,7),f3),((3,6),f25)],6,f12⟩
private def d27 : Dual := (1,[(1,1),(3,1)])
private def v28 : List Dual := [d8,d27,d8,d27]
private def f29 : F := ⟨3,0,0,0,0,0⟩
private def p30 : Plan := ⟨[((2,8),f0),((2,6),f24),((3,6),f29),((4,5),f3)],5,f12⟩
private def v31 : List Dual := [d8,d27,d8,d27,d8,d27]
private def t0 : Tree := (.cut f2 (.step p5 v10 (.step p13 v15 (.step p17 v18 (.endAt d19)))) (.step p21 v23 (.step p26 v28 (.step p30 v31 (.endAt d6)))))
private def f32 : F := ⟨0,0,-1,0,0,0⟩
private def r33 : List F := [f1,f0,f32]
private def f34 : F := ⟨0,0,1,0,0,0⟩
private def f35 : F := ⟨2,0,1,0,0,0⟩
private def r36 : List F := [f3,f34,f25,f12,f3,f3,f12,f4,f35,f16]
private def f37 : F := ⟨4,1,1,0,0,0⟩
private def f38 : F := ⟨1,1,1,0,0,0⟩
private def r39 : List F := [f12,f12,f12,f12,f37,f38,f3,f12,f12,f35]
private theorem s0 : Safe r33 r36 r39 3 := checks_sound t0 (by decide +kernel)
private def f40 : F := ⟨-2,1,-1,0,0,0⟩
private def p41 : Plan := ⟨[((0,9),f3),((2,9),f3),((2,8),f35),((2,7),f40),((4,7),f3),((5,7),f3)],7,f34⟩
private def v42 : List Dual := [d8,d6]
private def f43 : F := ⟨1,0,1,0,0,0⟩
private def f44 : F := ⟨1,0,-1,0,0,0⟩
private def f45 : F := ⟨3,0,1,0,0,0⟩
private def p46 : Plan := ⟨[((1,9),f43),((1,7),f44),((2,7),f3),((3,6),f45),((4,5),f40)],5,f12⟩
private def v47 : List Dual := [d6,d8,d6]
private def f48 : F := ⟨-4,1,0,0,0,0⟩
private def f49 : F := ⟨-3,1,0,0,0,0⟩
private def f50 : F := ⟨4,0,0,0,0,0⟩
private def p51 : Plan := ⟨[((0,8),f3),((1,8),f49),((2,8),f3),((3,6),f50),((4,5),f3)],5,f12⟩
private def v52 : List Dual := [d8]
private def d53 : Dual := (1,[(18,1)])
private def p54 : Plan := ⟨[((0,8),f3),((2,8),f3),((3,6),f50),((4,5),f3)],5,f12⟩
private def v55 : List Dual := [d22,d8,d22,d8]
private def t1 : Tree := (.step p41 v42 (.step p46 v47 (.cut f48 (.step p51 v52 (.endAt d53)) (.step p54 v55 (.endAt d19)))))
private def f56 : F := ⟨-3,1,-1,0,0,0⟩
private def r57 : List F := [f56,f0,f32]
private theorem s1 : Safe r57 r36 r39 3 := checks_sound t1 (by decide +kernel)
private def r58 : List F := [f0,f32]
private theorem s2 : Safe r58 r36 r39 3 := safeCut f1 s0 s1
private def p59 : Plan := ⟨[((0,8),f3),((1,8),f4),((2,7),f3),((4,5),f43)],5,f16⟩
private def v60 : List Dual := [d8,d22]
private def r61 : List F := [f3,f4,f3,f12,f43,f45,f12,f3,f25,f34]
private theorem s3 : Safe r58 r61 r39 4 := safeMove p59 v60 (by decide +kernel) s2
private def p62 : Plan := ⟨[((0,8),f3),((2,7),f3),((4,5),f43)],5,f16⟩
private def v63 : List Dual := [d8,d8,d22]
private def p64 : Plan := ⟨[((0,9),f3),((2,9),f3),((4,8),f3),((5,8),f3)],8,f34⟩
private def v65 : List Dual := [d22]
private def p66 : Plan := ⟨[((1,9),f3),((2,7),f3),((2,6),f3),((4,5),f3)],5,f12⟩
private def p67 : Plan := ⟨[((0,8),f3),((2,8),f3),((4,5),f16)],5,f12⟩
private def v68 : List Dual := []
private def d69 : Dual := (1,[(12,1)])
private def t4 : Tree := (.step p62 v63 (.step p64 v65 (.step p66 v65 (.step p67 v68 (.endAt d69)))))
private def f70 : F := ⟨0,-1,0,0,0,0⟩
private def r71 : List F := [f70,f32]
private theorem s4 : Safe r71 r61 r39 4 := checks_sound t4 (by decide +kernel)
private def r72 : List F := [f32]
theorem closed : Safe r72 r61 r39 4 := safeCut f0 s3 s4
end FiveCert.Chamber.Replay.Gap15Run14Part7

namespace FiveCert.Chamber.Replay.Gap15Run14
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,0,1,0,0,0⟩
private def f1 : F := ⟨-1,1,0,0,0,0⟩
private def f2 : F := ⟨-2,0,1,0,0,0⟩
private def f3 : F := ⟨-1,-1,1,0,0,0⟩
private def f4 : F := ⟨1,-1,1,0,0,0⟩
private def f5 : F := ⟨1,-1,2,0,0,0⟩
private def f6 : F := ⟨0,-1,2,0,0,0⟩
private def f7 : F := ⟨-2,1,-1,0,0,0⟩
private def f8 : F := ⟨0,1,-1,0,0,0⟩
private def r9 : List F := [f5,f7,f8,f2,f1,f0]
private def f10 : F := ⟨1,0,0,0,0,0⟩
private def f11 : F := ⟨0,0,1,0,0,0⟩
private def f12 : F := ⟨1,1,-1,0,0,0⟩
private def f13 : F := ⟨2,0,0,0,0,0⟩
private def f14 : F := ⟨3,0,1,0,0,0⟩
private def r15 : List F := [f10,f11,f12,f13,f0,f0,f13,f12,f11,f14]
private def f16 : F := ⟨0,0,0,0,0,0⟩
private def f17 : F := ⟨4,1,1,0,0,0⟩
private def f18 : F := ⟨1,1,1,0,0,0⟩
private def f19 : F := ⟨2,0,1,0,0,0⟩
private def r20 : List F := [f16,f16,f16,f16,f17,f18,f10,f16,f16,f19]
private theorem s0 : Safe r9 r15 r20 3 := safeCut f6 FiveCert.Chamber.Replay.Gap15Run14Part2.closed FiveCert.Chamber.Replay.Gap15Run14Part3.closed
private def r21 : List F := [f7,f8,f2,f1,f0]
private theorem s1 : Safe r21 r15 r20 3 := safeCut f5 s0 FiveCert.Chamber.Replay.Gap15Run14Part4.closed
private def r22 : List F := [f8,f2,f1,f0]
private theorem s2 : Safe r22 r15 r20 3 := safeCut f4 FiveCert.Chamber.Replay.Gap15Run14Part1.closed s1
private def p23 : Plan := ⟨[((0,9),f10),((1,9),f0),((1,8),f12),((2,8),f10),((4,8),f0),((4,7),f10),((4,5),f10)],5,f19⟩
private def d24 : Dual := (1,[(1,1)])
private def d25 : Dual := (1,[(0,1)])
private def v26 : List Dual := [d24,d25,d24]
private def f27 : F := ⟨0,1,0,0,0,0⟩
private def f28 : F := ⟨1,0,1,0,0,0⟩
private def f29 : F := ⟨1,1,0,0,0,0⟩
private def r30 : List F := [f10,f27,f10,f16,f28,f14,f16,f10,f29,f11]
private theorem s3 : Safe r22 r30 r20 4 := safeMove p23 v26 (by decide +kernel) s2
private def r31 : List F := [f2,f1,f0]
private theorem s4 : Safe r31 r30 r20 4 := safeCut f3 FiveCert.Chamber.Replay.Gap15Run14Part0.closed s3
private def r32 : List F := [f1,f0]
private theorem s5 : Safe r32 r30 r20 4 := safeCut f2 s4 FiveCert.Chamber.Replay.Gap15Run14Part5.closed
private def r33 : List F := [f0]
private theorem s6 : Safe r33 r30 r20 4 := safeCut f1 s5 FiveCert.Chamber.Replay.Gap15Run14Part6.closed
private def r34 : List F := []
theorem closed : Safe r34 r30 r20 4 := safeCut f0 s6 FiveCert.Chamber.Replay.Gap15Run14Part7.closed
end FiveCert.Chamber.Replay.Gap15Run14

namespace FiveCert.Chamber.Replay.Gap15Run15
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,1,0,0,0,0⟩
private def f1 : F := ⟨-1,0,1,0,0,0⟩
private def f2 : F := ⟨0,-1,1,0,0,0⟩
private def f3 : F := ⟨-1,-1,1,0,0,0⟩
private def f4 : F := ⟨-3,0,1,0,0,0⟩
private def f5 : F := ⟨-2,-1,1,0,0,0⟩
private def f6 : F := ⟨-3,-1,1,0,0,0⟩
private def f7 : F := ⟨-4,-1,1,0,0,0⟩
private def f8 : F := ⟨-5,-1,1,0,0,0⟩
private def f9 : F := ⟨1,0,0,0,0,0⟩
private def f10 : F := ⟨0,1,0,0,0,0⟩
private def f11 : F := ⟨2,0,0,0,0,0⟩
private def f12 : F := ⟨2,1,0,0,0,0⟩
private def p13 : Plan := ⟨[((0,9),f9),((1,9),f10),((2,9),f11),((4,9),f7),((4,8),f12),((4,7),f9),((4,5),f9)],5,f1⟩
private def d14 : Dual := (1,[(8,1)])
private def d15 : Dual := (1,[(0,1)])
private def d16 : Dual := (1,[(7,1)])
private def v17 : List Dual := [d14,d15,d16]
private def f18 : F := ⟨-6,-1,1,0,0,0⟩
private def f19 : F := ⟨1,1,0,0,0,0⟩
private def p20 : Plan := ⟨[((0,9),f9),((1,9),f19),((2,9),f11),((3,9),f9),((4,9),f8),((4,8),f19),((4,7),f11),((5,6),f9)],5,f4⟩
private def d21 : Dual := (1,[(5,1)])
private def v22 : List Dual := [d15,d21]
private def d23 : Dual := (1,[(18,1)])
private def p24 : Plan := ⟨[((0,9),f9),((1,9),f19),((2,9),f11),((3,9),f9),((4,8),f19),((4,7),f6),((5,6),f9)],5,f4⟩
private def d25 : Dual := (1,[(2,1)])
private def d26 : Dual := (1,[(1,1)])
private def v27 : List Dual := [d25,d21,d15,d26,d26,d15]
private def f28 : F := ⟨3,1,0,0,0,0⟩
private def p29 : Plan := ⟨[((0,9),f9),((1,9),f10),((2,9),f11),((4,8),f12),((4,7),f9),((4,5),f6)],5,f28⟩
private def v30 : List Dual := [d14,d26,d26,d15]
private def f31 : F := ⟨-4,0,1,0,0,0⟩
private def f32 : F := ⟨6,1,-1,0,0,0⟩
private def p33 : Plan := ⟨[((0,9),f9),((1,9),f4),((2,9),f11),((3,8),f9),((4,8),f31),((4,7),f32),((5,6),f9)],5,f19⟩
private def d34 : Dual := (1,[(2,1),(8,1)])
private def d35 : Dual := (1,[(1,1),(8,1)])
private def v36 : List Dual := [d34,d35,d15,d26,d15,d15,d26]
private def t0 : Tree := (.cut f8 (.step p13 v17 (.cut f18 (.step p20 v22 (.endAt d23)) (.step p24 v27 (.endAt d23)))) (.step p29 v30 (.step p33 v36 (.endAt d23))))
private def r37 : List F := [f7,f6,f5,f4,f3,f2,f1,f0]
private def f38 : F := ⟨0,0,0,0,0,0⟩
private def f39 : F := ⟨0,0,1,0,0,0⟩
private def r40 : List F := [f9,f10,f11,f38,f39,f39,f38,f9,f12,f1]
private def f41 : F := ⟨2,1,1,0,0,0⟩
private def f42 : F := ⟨1,0,1,0,0,0⟩
private def r43 : List F := [f38,f38,f38,f38,f41,f41,f38,f38,f38,f42]
private theorem s0 : Safe r37 r40 r43 2 := checks_sound t0 (by decide +kernel)
private def f44 : F := ⟨4,1,-1,0,0,0⟩
private def f45 : F := ⟨-2,0,1,0,0,0⟩
private def p46 : Plan := ⟨[((0,9),f9),((1,9),f10),((2,9),f5),((2,8),f44),((4,8),f45),((4,7),f9),((4,5),f9)],5,f1⟩
private def d47 : Dual := (1,[(3,1)])
private def d48 : Dual := (1,[(6,1)])
private def v49 : List Dual := [d16,d26,d15,d47,d48]
private def f50 : F := ⟨-5,0,1,0,0,0⟩
private def f51 : F := ⟨5,1,-1,0,0,0⟩
private def p52 : Plan := ⟨[((0,9),f9),((1,9),f19),((2,9),f5),((3,8),f51),((4,8),f31),((4,7),f5),((4,6),f44),((5,6),f9)],5,f4⟩
private def d53 : Dual := (1,[(4,1)])
private def v54 : List Dual := [d25,d26,d15,d25,d26,d53]
private def f55 : F := ⟨5,0,-1,0,0,0⟩
private def f56 : F := ⟨-7,0,2,0,0,0⟩
private def p57 : Plan := ⟨[((0,9),f9),((1,9),f19),((2,9),f5),((3,8),f51),((4,7),f5),((4,6),f10),((5,6),f55)],5,f56⟩
private def d58 : Dual := (1,[(2,1),(4,1),(8,1)])
private def v59 : List Dual := [d25,d26,d25,d14,d15,d58,d34,d15]
private def t1 : Tree := (.step p46 v49 (.cut f50 (.step p52 v54 (.endAt d23)) (.step p57 v59 (.endAt d23))))
private def f60 : F := ⟨3,1,-1,0,0,0⟩
private def r61 : List F := [f60,f6,f5,f4,f3,f2,f1,f0]
private theorem s1 : Safe r61 r40 r43 2 := checks_sound t1 (by decide +kernel)
private def r62 : List F := [f6,f5,f4,f3,f2,f1,f0]
private theorem s2 : Safe r62 r40 r43 2 := safeCut f7 s0 s1
private def p63 : Plan := ⟨[((0,9),f9),((1,9),f10),((2,8),f11),((4,8),f10),((4,7),f9),((4,5),f3)],5,f19⟩
private def v64 : List Dual := [d48,d48,d26,d26,d15]
private def f65 : F := ⟨3,0,0,0,0,0⟩
private def f66 : F := ⟨1,2,-1,0,0,0⟩
private def p67 : Plan := ⟨[((0,9),f9),((1,9),f1),((3,8),f65),((4,8),f31),((4,6),f44),((5,6),f3)],5,f66⟩
private def d68 : Dual := (1,[(5,1),(8,1)])
private def v69 : List Dual := [d68,d15,d25,d47,d34,d25,d47]
private def f70 : F := ⟨3,-1,0,0,0,0⟩
private def f71 : F := ⟨-3,2,0,0,0,0⟩
private def p72 : Plan := ⟨[((0,9),f9),((1,9),f1),((3,8),f65),((4,6),f10),((5,6),f70)],5,f71⟩
private def d73 : Dual := (1,[(0,1),(3,1)])
private def d74 : Dual := (1,[(1,1),(2,1),(8,1)])
private def v75 : List Dual := [d68,d14,d73,d74,d26,d15,d25,d47]
private def f76 : F := ⟨4,0,-1,0,0,0⟩
private def f77 : F := ⟨-1,-2,1,0,0,0⟩
private def p78 : Plan := ⟨[((0,9),f9),((1,9),f1),((3,8),f1),((3,6),f76),((4,6),f10),((5,6),f10)],6,f77⟩
private def d79 : Dual := (1,[(4,1),(7,1)])
private def d80 : Dual := (1,[(0,1),(2,2)])
private def v81 : List Dual := [d79,d79,d15,d16,d16,d80,d26,d25]
private def t3 : Tree := (.step p63 v64 (.cut f31 (.cut f50 (.step p67 v69 (.endAt d23)) (.step p72 v75 (.endAt d23))) (.step p78 v81 (.endAt d23))))
private def f82 : F := ⟨2,1,-1,0,0,0⟩
private def r83 : List F := [f82,f5,f4,f3,f2,f1,f0]
private theorem s3 : Safe r83 r40 r43 2 := checks_sound t3 (by decide +kernel)
private def r84 : List F := [f5,f4,f3,f2,f1,f0]
private theorem s4 : Safe r84 r40 r43 2 := safeCut f6 s2 s3
private def p85 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f82),((2,8),f11),((4,8),f45),((4,7),f9),((4,5),f9)],5,f1⟩
private def v86 : List Dual := [d26,d15,d26,d53]
private def f87 : F := ⟨-6,-1,2,0,0,0⟩
private def f88 : F := ⟨-7,-1,2,0,0,0⟩
private def p89 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f82),((3,8),f65),((4,8),f87),((4,7),f82),((4,6),f11),((5,6),f9)],5,f4⟩
private def v90 : List Dual := [d79,d25,d15,d25,d47]
private def f91 : F := ⟨-4,-1,2,0,0,0⟩
private def f92 : F := ⟨7,1,-2,0,0,0⟩
private def f93 : F := ⟨-9,-1,3,0,0,0⟩
private def p94 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f82),((3,8),f65),((4,7),f82),((4,6),f91),((5,6),f92)],5,f93⟩
private def d95 : Dual := (2,[(1,1),(3,1),(4,1)])
private def d96 : Dual := (1,[(1,1),(3,1)])
private def v97 : List Dual := [d79,d25,d25,d95,d15,d96,d26,d15]
private def f98 : F := ⟨-3,-1,2,0,0,0⟩
private def f99 : F := ⟨6,1,-2,0,0,0⟩
private def p100 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f82),((3,8),f98),((3,7),f99),((4,6),f45),((5,6),f55)],5,f56⟩
private def d101 : Dual := (1,[(3,1),(4,1)])
private def d102 : Dual := (1,[(1,1),(4,1)])
private def v103 : List Dual := [d79,d25,d101,d26,d47,d102,d73,d15,d102]
private def f104 : F := ⟨3,0,-1,0,0,0⟩
private def p105 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f82),((3,8),f98),((3,7),f82),((3,6),f76),((4,6),f45),((5,6),f45)],6,f104⟩
private def v106 : List Dual := [d79,d25,d101,d25,d15,d47,d47,d15]
private def t5 : Tree := (.step p85 v86 (.cut f87 (.cut f88 (.step p89 v90 (.endAt d23)) (.step p94 v97 (.endAt d23))) (.cut f31 (.step p100 v103 (.endAt d23)) (.step p105 v106 (.endAt d23)))))
private def f107 : F := ⟨1,1,-1,0,0,0⟩
private def r108 : List F := [f107,f4,f3,f2,f1,f0]
private theorem s5 : Safe r108 r40 r43 2 := checks_sound t5 (by decide +kernel)
private def r109 : List F := [f4,f3,f2,f1,f0]
private theorem s6 : Safe r109 r40 r43 2 := safeCut f5 s4 s5
private def p110 : Plan := ⟨[((0,9),f9),((1,8),f10),((2,8),f11),((4,7),f9),((4,5),f1)],5,f9⟩
private def v111 : List Dual := [d53,d102,d102,d15]
private def p112 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f10),((3,7),f10),((3,6),f70)],6,f10⟩
private def d113 : Dual := (1,[(0,1),(2,1)])
private def d114 : Dual := (1,[(0,1),(4,1)])
private def v115 : List Dual := [d102,d53,d53,d113,d26,d114,d15,d102]
private def d116 : Dual := (2,[(16,1),(21,1),(24,1)])
private def t7 : Tree := (.step p110 v111 (.step p112 v115 (.endAt d116)))
private def f117 : F := ⟨2,0,-1,0,0,0⟩
private def r118 : List F := [f117,f3,f2,f1,f0]
private theorem s7 : Safe r118 r40 r43 2 := checks_sound t7 (by decide +kernel)
private def r119 : List F := [f3,f2,f1,f0]
private theorem s8 : Safe r119 r40 r43 2 := safeCut f4 s6 s7
private def p120 : Plan := ⟨[((1,9),f19),((2,9),f9),((4,9),f2),((4,8),f10),((5,6),f9)],5,f1⟩
private def v121 : List Dual := [d15,d47,d25]
private def f122 : F := ⟨2,0,1,0,0,0⟩
private def r123 : List F := [f38,f19,f9,f38,f39,f39,f9,f38,f10,f122]
private theorem s9 : Safe r119 r123 r43 3 := safeMove p120 v121 (by decide +kernel) s8
private def p124 : Plan := ⟨[((0,9),f9),((1,9),f10),((4,9),f2),((4,8),f10),((5,8),f9)],5,f42⟩
private def v125 : List Dual := [d47,d15,d47]
private def r126 : List F := [f9,f10,f38,f38,f39,f122,f38,f38,f19,f42]
private theorem s10 : Safe r119 r126 r43 4 := safeMove p124 v125 (by decide +kernel) s9
private def f127 : F := ⟨1,1,-2,0,0,0⟩
private def p128 : Plan := ⟨[((1,9),f19),((2,9),f9),((4,8),f39),((5,6),f39)],6,f127⟩
private def d129 : Dual := (1,[(2,2)])
private def d130 : Dual := (1,[(1,2)])
private def v131 : List Dual := [d47,d47,d15,d26,d25,d26,d25,d129,d130]
private def f132 : F := ⟨-1,1,1,0,0,0⟩
private def p133 : Plan := ⟨[((0,8),f9),((1,8),f132),((2,8),f9),((2,7),f9),((4,5),f39)],5,f38⟩
private def d134 : Dual := (1,[(2,1),(3,1)])
private def v135 : List Dual := [d101,d47,d15,d134]
private def p136 : Plan := ⟨[((0,8),f9),((2,8),f39),((2,7),f10),((3,6),f9),((4,5),f9)],5,f38⟩
private def v137 : List Dual := [d47,d53,d47,d113,d47,d113]
private def d138 : Dual := (1,[(14,1)])
private def t11 : Tree := (.step p128 v131 (.step p133 v135 (.step p136 v137 (.endAt d138))))
private def f139 : F := ⟨0,1,-1,0,0,0⟩
private def r140 : List F := [f127,f139,f2,f1,f0]
private def f141 : F := ⟨2,-1,2,0,0,0⟩
private def r142 : List F := [f38,f19,f9,f139,f39,f39,f107,f38,f10,f141]
private theorem s11 : Safe r140 r142 r43 3 := checks_sound t11 (by decide +kernel)
private def f143 : F := ⟨-2,-1,2,0,0,0⟩
private def f144 : F := ⟨2,3,-3,0,0,0⟩
private def f145 : F := ⟨-1,-1,2,0,0,0⟩
private def p146 : Plan := ⟨[((0,9),f9),((1,9),f143),((1,8),f144),((2,8),f11),((4,8),f143),((4,7),f9),((4,5),f107)],5,f145⟩
private def d147 : Dual := (1,[(2,3)])
private def v148 : List Dual := [d15,d147,d15,d25,d101]
private def f149 : F := ⟨-4,-3,4,0,0,0⟩
private def f150 : F := ⟨-6,-3,4,0,0,0⟩
private def f151 : F := ⟨-7,-3,4,0,0,0⟩
private def f152 : F := ⟨2,-1,1,0,0,0⟩
private def f153 : F := ⟨-3,-2,3,0,0,0⟩
private def p154 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f144),((3,8),f65),((4,8),f150),((4,7),f144),((4,6),f152),((5,6),f107)],5,f153⟩
private def d155 : Dual := (1,[(4,1),(5,1)])
private def d156 : Dual := (1,[(5,3)])
private def d157 : Dual := (1,[(3,1),(6,1)])
private def v158 : List Dual := [d155,d156,d15,d156,d48,d21,d157,d48,d21]
private def f159 : F := ⟨-4,-4,5,0,0,0⟩
private def f160 : F := ⟨7,4,-5,0,0,0⟩
private def f161 : F := ⟨-9,-5,7,0,0,0⟩
private def p162 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f144),((3,8),f65),((4,7),f144),((4,6),f159),((5,6),f160)],5,f161⟩
private def d163 : Dual := (2,[(1,1),(2,1),(6,2)])
private def d164 : Dual := (1,[(0,1),(5,1)])
private def d165 : Dual := (2,[(1,1),(2,3),(5,2)])
private def v166 : List Dual := [d155,d156,d156,d163,d164,d165,d26,d15,d48,d21]
private def f167 : F := ⟨-3,-3,4,0,0,0⟩
private def f168 : F := ⟨6,3,-4,0,0,0⟩
private def p169 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f144),((3,8),f167),((3,7),f168),((4,7),f31),((4,6),f152),((5,6),f107)],5,f153⟩
private def v170 : List Dual := [d155,d156,d25,d26,d15,d48,d21,d157,d48,d21]
private def f171 : F := ⟨5,1,-2,0,0,0⟩
private def f172 : F := ⟨-7,-2,4,0,0,0⟩
private def p173 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f144),((3,8),f167),((3,7),f168),((4,6),f143),((5,6),f171)],5,f172⟩
private def d174 : Dual := (1,[(2,1),(3,1),(5,2)])
private def d175 : Dual := (1,[(2,1),(5,3)])
private def v176 : List Dual := [d155,d156,d25,d26,d47,d164,d174,d175,d15,d48,d21]
private def f177 : F := ⟨1,-3,3,0,0,0⟩
private def f178 : F := ⟨6,5,-7,0,0,0⟩
private def p179 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f144),((3,7),f144),((3,6),f177),((4,6),f143),((5,6),f143)],6,f178⟩
private def d180 : Dual := (1,[(3,3)])
private def d181 : Dual := (1,[(4,3)])
private def d182 : Dual := (1,[(0,2),(4,1)])
private def d183 : Dual := (1,[(1,1),(4,2)])
private def v184 : List Dual := [d134,d180,d180,d181,d26,d26,d182,d183,d15,d53,d47]
private def t12 : Tree := (.step p146 v148 (.cut f149 (.cut f150 (.cut f151 (.step p154 v158 (.endAt d23)) (.step p162 v166 (.endAt d23))) (.cut f50 (.step p169 v170 (.endAt d23)) (.step p173 v176 (.endAt d23)))) (.step p179 v184 (.endAt d23))))
private def r185 : List F := [f98,f143,f139,f2,f1,f0]
private def f186 : F := ⟨0,2,-1,0,0,0⟩
private def f187 : F := ⟨2,2,-1,0,0,0⟩
private def r188 : List F := [f9,f186,f11,f38,f39,f39,f38,f9,f187,f145]
private theorem s12 : Safe r185 r188 r43 2 := checks_sound t12 (by decide +kernel)
private def p189 : Plan := ⟨[((0,9),f9),((1,8),f186),((2,8),f11),((4,7),f9),((4,5),f1)],5,f9⟩
private def d190 : Dual := (1,[(2,1),(5,1)])
private def d191 : Dual := (1,[(1,1),(2,1)])
private def v192 : List Dual := [d190,d191,d26,d15]
private def f193 : F := ⟨1,2,-2,0,0,0⟩
private def p194 : Plan := ⟨[((0,9),f9),((1,9),f1),((2,8),f1),((2,7),f193),((3,7),f1),((3,6),f76)],6,f1⟩
private def v195 : List Dual := [d191,d191,d129,d191,d73,d53,d73,d191]
private def d196 : Dual := (2,[(16,1),(21,1),(22,1)])
private def t13 : Tree := (.step p189 v192 (.step p194 v195 (.endAt d196)))
private def f197 : F := ⟨2,1,-2,0,0,0⟩
private def r198 : List F := [f197,f143,f139,f2,f1,f0]
private theorem s13 : Safe r198 r188 r43 2 := checks_sound t13 (by decide +kernel)
private def r199 : List F := [f143,f139,f2,f1,f0]
private theorem s14 : Safe r199 r188 r43 2 := safeCut f98 s12 s13
private def p200 : Plan := ⟨[((1,9),f19),((2,9),f9),((4,8),f39),((5,6),f107)],5,f145⟩
private def v201 : List Dual := [d47,d26,d134,d26,d25,d26,d25,d129,d130]
private theorem s15 : Safe r199 r142 r43 3 := safeMove p200 v201 (by decide +kernel) s14
private def r202 : List F := [f139,f2,f1,f0]
private theorem s16 : Safe r202 r142 r43 3 := safeCut f127 s11 s15
private def f203 : F := ⟨1,-1,2,0,0,0⟩
private def p204 : Plan := ⟨[((0,9),f9),((1,9),f10),((4,8),f39),((5,8),f107)],5,f203⟩
private def v205 : List Dual := [d47,d25,d15,d26,d26,d15]
private theorem s17 : Safe r202 r126 r43 4 := safeMove p204 v205 (by decide +kernel) s16
private def r206 : List F := [f2,f1,f0]
private theorem s18 : Safe r206 r126 r43 4 := safeCut f3 s10 s17
private def f207 : F := ⟨0,-1,2,0,0,0⟩
private def f208 : F := ⟨-2,-2,3,0,0,0⟩
private def f209 : F := ⟨-2,1,-1,0,0,0⟩
private def f210 : F := ⟨0,2,-2,0,0,0⟩
private def f211 : F := ⟨-1,1,-1,0,0,0⟩
private def f212 : F := ⟨1,-2,3,0,0,0⟩
private def p213 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f210),((4,8),f208),((4,7),f9),((4,6),f107),((5,6),f211)],5,f212⟩
private def d214 : Dual := (1,[(6,2)])
private def v215 : List Dual := [d47,d214,d26,d48,d15,d25]
private def f216 : F := ⟨-2,-3,4,0,0,0⟩
private def f217 : F := ⟨-5,-3,4,0,0,0⟩
private def f218 : F := ⟨-4,3,-3,0,0,0⟩
private def f219 : F := ⟨-3,2,-2,0,0,0⟩
private def p220 : Plan := ⟨[((0,9),f9),((1,9),f212),((1,8),f218),((2,8),f60),((3,8),f65),((4,8),f217),((4,7),f60),((4,6),f65),((4,5),f219)],5,f212⟩
private def d221 : Dual := (1,[(4,2),(10,1)])
private def d222 : Dual := (1,[(10,1)])
private def d223 : Dual := (1,[(4,2)])
private def v224 : List Dual := [d48,d221,d222,d15,d222,d223,d48]
private def f225 : F := ⟨-8,-1,2,0,0,0⟩
private def p226 : Plan := ⟨[((0,9),f9),((1,9),f212),((1,8),f218),((2,8),f60),((3,8),f65),((4,7),f60),((4,6),f65),((4,5),f225)],5,f32⟩
private def v227 : List Dual := [d48,d221,d222,d222,d183,d222,d26,d15]
private def f228 : F := ⟨5,3,-4,0,0,0⟩
private def p229 : Plan := ⟨[((0,9),f9),((1,9),f212),((1,8),f218),((2,8),f60),((3,8),f216),((3,7),f228),((4,7),f208),((4,6),f65),((4,5),f219)],5,f212⟩
private def d230 : Dual := (1,[(3,2),(9,1)])
private def d231 : Dual := (1,[(9,1)])
private def d232 : Dual := (1,[(3,2)])
private def v233 : List Dual := [d21,d230,d231,d26,d15,d53,d232,d21]
private def f234 : F := ⟨-5,-1,2,0,0,0⟩
private def p235 : Plan := ⟨[((0,9),f9),((1,9),f212),((1,8),f218),((2,8),f60),((3,7),f65),((4,7),f139),((4,6),f65),((4,5),f234)],5,f60⟩
private def d236 : Dual := (1,[(2,2),(8,1)])
private def d237 : Dual := (1,[(1,1),(2,2)])
private def v238 : List Dual := [d53,d236,d14,d14,d237,d14,d26,d15]
private def f239 : F := ⟨2,3,-4,0,0,0⟩
private def p240 : Plan := ⟨[((0,9),f9),((1,9),f212),((1,8),f218),((2,8),f212),((2,7),f239),((3,7),f65),((4,7),f208),((4,6),f65),((4,5),f219)],5,f212⟩
private def d241 : Dual := (1,[(1,2),(7,1)])
private def v242 : List Dual := [d47,d241,d47,d15,d25,d130,d47]
private def t19 : Tree := (.step p213 v215 (.cut f216 (.cut f167 (.cut f217 (.cut f150 (.step p220 v224 (.endAt d23)) (.step p226 v227 (.endAt d23))) (.step p229 v233 (.endAt d23))) (.step p235 v238 (.endAt d23))) (.step p240 v242 (.endAt d23))))
private def r243 : List F := [f209,f153,f208,f4,f145,f207,f211,f1,f0]
private def r244 : List F := [f9,f39,f11,f210,f207,f207,f210,f9,f122,f1]
private theorem s19 : Safe r243 r244 r43 2 := checks_sound t19 (by decide +kernel)
private def p245 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f210),((4,8),f208),((4,7),f9),((4,6),f107)],5,f207⟩
private def v246 : List Dual := [d47,d214,d26,d48,d21,d48,d15]
private def p247 : Plan := ⟨[((1,9),f39),((2,8),f82),((3,8),f65),((4,8),f88),((4,7),f60),((4,6),f11),((5,6),f9)],5,f4⟩
private def v248 : List Dual := [d222,d231,d15,d231,d48,d47,d231]
private def f249 : F := ⟨8,1,-2,0,0,0⟩
private def f250 : F := ⟨-10,-1,3,0,0,0⟩
private def p251 : Plan := ⟨[((1,9),f39),((2,8),f82),((3,8),f65),((4,7),f60),((4,6),f234),((5,6),f249)],5,f250⟩
private def d252 : Dual := (2,[(1,1),(2,1)])
private def d253 : Dual := (1,[(2,1),(4,1),(9,2)])
private def v254 : List Dual := [d222,d231,d231,d252,d15,d253,d26,d15,d47,d231]
private def p255 : Plan := ⟨[((1,9),f39),((2,8),f82),((3,8),f91),((3,7),f92),((4,7),f31),((4,6),f11),((5,6),f9)],5,f4⟩
private def d256 : Dual := (1,[(3,1),(8,2)])
private def v257 : List Dual := [d231,d14,d26,d15,d256,d21,d25,d14]
private def f258 : F := ⟨-7,-1,3,0,0,0⟩
private def p259 : Plan := ⟨[((1,9),f39),((2,8),f82),((3,7),f65),((4,7),f139),((4,6),f143),((5,6),f171)],5,f258⟩
private def d260 : Dual := (1,[(3,1),(7,1)])
private def d261 : Dual := (1,[(3,2),(7,3)])
private def d262 : Dual := (1,[(2,1),(7,1)])
private def v263 : List Dual := [d14,d16,d16,d260,d15,d261,d262,d15,d26,d16]
private def t20 : Tree := (.step p245 v246 (.cut f234 (.cut f88 (.cut f225 (.step p247 v248 (.endAt d23)) (.step p251 v254 (.endAt d23))) (.step p255 v257 (.endAt d23))) (.step p259 v263 (.endAt d23))))
private def f264 : F := ⟨1,-1,1,0,0,0⟩
private def r265 : List F := [f264,f153,f208,f4,f145,f207,f211,f1,f0]
private theorem s20 : Safe r265 r244 r43 2 := checks_sound t20 (by decide +kernel)
private def r266 : List F := [f153,f208,f4,f145,f207,f211,f1,f0]
private theorem s21 : Safe r266 r244 r43 2 := safeCut f209 s19 s20
private def f267 : F := ⟨0,3,-4,0,0,0⟩
private def f268 : F := ⟨1,3,-4,0,0,0⟩
private def f269 : F := ⟨-1,-4,6,0,0,0⟩
private def p270 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f210),((4,7),f9),((4,6),f145),((5,6),f268)],5,f269⟩
private def d271 : Dual := (3,[(2,1),(3,1),(4,1)])
private def v272 : List Dual := [d47,d214,d271,d15,d129,d25,d26]
private def f273 : F := ⟨0,7,-9,0,0,0⟩
private def p274 : Plan := ⟨[((0,9),f9),((1,9),f269),((1,8),f273),((2,8),f269),((2,7),f239),((3,7),f65),((4,6),f65),((4,5),f219)],5,f65⟩
private def d275 : Dual := (1,[(0,2),(6,1)])
private def d276 : Dual := (1,[(1,1),(6,1)])
private def d277 : Dual := (1,[(0,2),(2,2)])
private def v278 : List Dual := [d129,d275,d129,d276,d277,d129,d130]
private def p279 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f210),((4,7),f9),((4,6),f145)],5,f207⟩
private def v280 : List Dual := [d47,d214,d271,d21,d276,d15,d25,d26]
private def f281 : F := ⟨3,-2,2,0,0,0⟩
private def f282 : F := ⟨-3,4,-4,0,0,0⟩
private def p283 : Plan := ⟨[((1,9),f39),((2,8),f45),((2,7),f152),((3,7),f65),((4,6),f210),((5,6),f281)],5,f282⟩
private def d284 : Dual := (1,[(0,1),(1,1)])
private def d285 : Dual := (1,[(0,2),(1,2)])
private def d286 : Dual := (1,[(6,4)])
private def d287 : Dual := (1,[(2,1),(6,2)])
private def d288 : Dual := (1,[(0,2),(1,3)])
private def v289 : List Dual := [d16,d47,d284,d214,d285,d286,d287,d288,d284,d48]
private def t22 : Tree := (.cut f267 (.step p270 v272 (.step p274 v278 (.endAt d23))) (.step p279 v280 (.step p283 v289 (.endAt d23))))
private def f290 : F := ⟨2,2,-3,0,0,0⟩
private def r291 : List F := [f290,f208,f4,f145,f207,f211,f1,f0]
private theorem s22 : Safe r291 r244 r43 2 := checks_sound t22 (by decide +kernel)
private def r292 : List F := [f208,f4,f145,f207,f211,f1,f0]
private theorem s23 : Safe r292 r244 r43 2 := safeCut f153 s21 s22
private def f293 : F := ⟨-1,-2,3,0,0,0⟩
private def f294 : F := ⟨-1,3,-4,0,0,0⟩
private def f295 : F := ⟨0,-4,6,0,0,0⟩
private def p296 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f45),((3,7),f290),((4,6),f207),((5,6),f267)],5,f295⟩
private def v297 : List Dual := [d47,d47,d25,d53,d15,d130,d26,d25]
private def f298 : F := ⟨-2,7,-9,0,0,0⟩
private def f299 : F := ⟨-2,2,-2,0,0,0⟩
private def p300 : Plan := ⟨[((0,9),f9),((1,9),f295),((1,8),f298),((2,8),f295),((2,7),f239),((3,7),f11),((4,6),f11),((4,5),f299)],5,f11⟩
private def d301 : Dual := (1,[(2,1),(6,1)])
private def d302 : Dual := (2,[(0,2),(1,1),(3,1)])
private def v303 : List Dual := [d130,d275,d130,d301,d302,d130,d129]
private def p304 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f45),((3,7),f290),((4,6),f207)],5,f207⟩
private def v305 : List Dual := [d47,d47,d25,d53,d21,d301,d15,d26,d25]
private def f306 : F := ⟨3,-1,1,0,0,0⟩
private def p307 : Plan := ⟨[((1,9),f39),((2,8),f45),((2,7),f306),((3,7),f11),((4,6),f210)],5,f210⟩
private def d308 : Dual := (1,[(0,2),(2,3)])
private def v309 : List Dual := [d16,d47,d113,d214,d214,d277,d214,d47,d308,d113,d48]
private def d310 : Dual := (3,[(2,1),(23,1)])
private def t24 : Tree := (.cut f294 (.step p296 v297 (.step p300 v303 (.endAt d23))) (.step p304 v305 (.step p307 v309 (.endAt d310))))
private def f311 : F := ⟨1,2,-3,0,0,0⟩
private def r312 : List F := [f293,f311,f4,f145,f207,f211,f1,f0]
private theorem s24 : Safe r312 r244 r43 2 := checks_sound t24 (by decide +kernel)
private def f313 : F := ⟨-1,2,-3,0,0,0⟩
private def p314 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f45),((3,7),f9),((3,6),f311),((4,6),f207),((5,6),f207)],6,f313⟩
private def v315 : List Dual := [d53,d53,d25,d21,d21,d15]
private def f316 : F := ⟨-2,2,-3,0,0,0⟩
private def f317 : F := ⟨-3,3,-5,0,0,0⟩
private def f318 : F := ⟨-4,3,-5,0,0,0⟩
private def f319 : F := ⟨-1,-3,6,0,0,0⟩
private def f320 : F := ⟨4,0,0,0,0,0⟩
private def f321 : F := ⟨0,-2,4,0,0,0⟩
private def p322 : Plan := ⟨[((0,9),f9),((1,9),f313),((1,8),f319),((2,8),f141),((3,8),f317),((3,7),f141),((3,6),f320),((4,6),f313),((4,5),f321)],5,f313⟩
private def d323 : Dual := (1,[(8,2),(9,1)])
private def d324 : Dual := (1,[(8,1),(9,1)])
private def v325 : List Dual := [d25,d323,d231,d15,d231,d25,d324,d47]
private def f326 : F := ⟨1,3,-5,0,0,0⟩
private def f327 : F := ⟨-3,1,-1,0,0,0⟩
private def p328 : Plan := ⟨[((0,9),f9),((1,9),f313),((1,8),f319),((2,8),f141),((3,7),f141),((3,6),f326),((4,6),f141),((4,5),f327)],5,f141⟩
private def d329 : Dual := (2,[(1,1),(2,1),(8,3)])
private def v330 : List Dual := [d25,d323,d231,d231,d26,d231,d329,d231,d26,d15]
private def f331 : F := ⟨3,-3,5,0,0,0⟩
private def p332 : Plan := ⟨[((0,9),f9),((1,9),f313),((1,8),f319),((2,8),f313),((2,7),f331),((3,7),f313),((3,6),f320),((4,6),f313),((4,5),f321)],5,f313⟩
private def d333 : Dual := (1,[(7,2),(8,1)])
private def d334 : Dual := (1,[(7,1),(8,1)])
private def v335 : List Dual := [d26,d333,d26,d15,d26,d26,d334,d25]
private def f336 : F := ⟨-2,-1,3,0,0,0⟩
private def f337 : F := ⟨3,2,-3,0,0,0⟩
private def p338 : Plan := ⟨[((0,9),f9),((1,8),f336),((2,7),f141),((3,6),f337),((4,5),f1)],5,f38⟩
private def d339 : Dual := (1,[(6,2),(8,1)])
private def d340 : Dual := (1,[(6,1),(8,1)])
private def v341 : List Dual := [d339,d16,d53,d340,d26,d15]
private def p342 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f45),((3,7),f9),((3,6),f311),((4,6),f207),((5,6),f211)],5,f212⟩
private def v343 : List Dual := [d53,d53,d25,d21,d26,d15]
private def f344 : F := ⟨2,4,-6,0,0,0⟩
private def p345 : Plan := ⟨[((0,9),f9),((1,9),f212),((1,8),f218),((2,8),f212),((2,7),f107),((3,7),f212),((3,6),f344),((4,6),f212),((4,5),f299)],5,f212⟩
private def d346 : Dual := (1,[(1,1),(2,1),(4,1)])
private def d347 : Dual := (1,[(2,1),(4,1)])
private def v348 : List Dual := [d15,d346,d15,d16,d15,d134,d15,d347,d15]
private def t25 : Tree := (.cut f313 (.step p314 v315 (.cut f316 (.cut f317 (.cut f318 (.step p322 v325 (.endAt d23)) (.step p328 v330 (.endAt d23))) (.step p332 v335 (.endAt d23))) (.step p338 v341 (.endAt d23)))) (.step p342 v343 (.step p345 v348 (.endAt d23))))
private def f349 : F := ⟨0,2,-3,0,0,0⟩
private def r350 : List F := [f209,f349,f311,f4,f145,f207,f211,f1,f0]
private theorem s25 : Safe r350 r244 r43 2 := checks_sound t25 (by decide +kernel)
private def d351 : Dual := (1,[(0,2),(1,1),(3,1)])
private def t26 : Tree := (.bad d351)
private def r352 : List F := [f264,f349,f311,f4,f145,f207,f211,f1,f0]
private theorem s26 : Safe r352 r244 r43 2 := checks_sound t26 (by decide +kernel)
private def r353 : List F := [f349,f311,f4,f145,f207,f211,f1,f0]
private theorem s27 : Safe r353 r244 r43 2 := safeCut f209 s25 s26
private def r354 : List F := [f311,f4,f145,f207,f211,f1,f0]
private theorem s28 : Safe r354 r244 r43 2 := safeCut f293 s24 s27
private def r355 : List F := [f4,f145,f207,f211,f1,f0]
private theorem s29 : Safe r355 r244 r43 2 := safeCut f208 s23 s28
private def f356 : F := ⟨-1,2,-2,0,0,0⟩
private def p357 : Plan := ⟨[((0,9),f9),((1,8),f39),((2,8),f11),((3,7),f9),((3,6),f356),((4,6),f207)],5,f207⟩
private def v358 : List Dual := [d53,d232,d26,d25,d73,d26,d96,d15]
private def f359 : F := ⟨-1,-1,3,0,0,0⟩
private def p360 : Plan := ⟨[((1,9),f11),((2,7),f359),((3,7),f9),((3,6),f210),((4,6),f9)],5,f9⟩
private def v361 : List Dual := [d102,d232,d26,d73]
private def d362 : Dual := (2,[(2,1)])
private def t30 : Tree := (.step p357 v358 (.step p360 v361 (.endAt d362)))
private def r363 : List F := [f117,f145,f207,f211,f1,f0]
private theorem s30 : Safe r363 r244 r43 2 := checks_sound t30 (by decide +kernel)
private def r364 : List F := [f145,f207,f211,f1,f0]
private theorem s31 : Safe r364 r244 r43 2 := safeCut f4 s29 s30
private def p365 : Plan := ⟨[((1,9),f42),((2,9),f9),((2,8),f139),((4,8),f207),((4,7),f139),((5,6),f9)],5,f1⟩
private def v366 : List Dual := [d25,d15,d25,d47]
private def r367 : List F := [f38,f42,f107,f38,f39,f39,f9,f139,f39,f122]
private theorem s32 : Safe r364 r367 r43 3 := safeMove p365 v366 (by decide +kernel) s31
private def f368 : F := ⟨1,0,-1,0,0,0⟩
private def p369 : Plan := ⟨[((1,9),f42),((2,9),f9),((2,8),f139),((4,7),f39),((5,6),f39)],6,f368⟩
private def v370 : List Dual := [d47,d53,d53,d15,d26,d25,d25,d26]
private def f371 : F := ⟨-1,0,2,0,0,0⟩
private def p372 : Plan := ⟨[((0,8),f9),((1,8),f371),((2,8),f9),((2,7),f9),((3,6),f10)],6,f38⟩
private def v373 : List Dual := [d223,d21,d15,d53]
private def p374 : Plan := ⟨[((2,8),f9),((2,7),f371),((2,6),f9),((3,6),f10),((4,5),f9)],5,f38⟩
private def v375 : List Dual := [d223,d21]
private def t33 : Tree := (.step p369 v370 (.step p372 v373 (.step p374 v375 (.endAt d25))))
private def f376 : F := ⟨0,1,-2,0,0,0⟩
private def r377 : List F := [f368,f376,f207,f211,f1,f0]
private theorem s33 : Safe r377 r367 r43 3 := checks_sound t33 (by decide +kernel)
private def p378 : Plan := ⟨[((1,9),f42),((2,9),f9),((2,8),f139),((4,7),f39),((5,6),f9)],5,f1⟩
private def v379 : List Dual := [d47,d53,d53,d26,d25,d25,d26]
private def p380 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f45),((3,7),f9),((3,6),f107)],6,f1⟩
private def v381 : List Dual := [d15,d15,d53,d21]
private def f382 : F := ⟨4,1,-2,0,0,0⟩
private def p383 : Plan := ⟨[((1,9),f1),((2,9),f9),((2,8),f11),((3,8),f31),((3,7),f11),((3,6),f382),((4,6),f1)],5,f1⟩
private def v384 : List Dual := [d47,d15,d53,d47,d16]
private def d385 : Dual := (4,[(2,1),(20,1)])
private def p386 : Plan := ⟨[((1,9),f1),((2,9),f9),((2,8),f11),((3,7),f11),((3,6),f139),((4,6),f1)],5,f1⟩
private def v387 : List Dual := [d47,d48,d47,d16,d15,d26,d26,d15]
private def d388 : Dual := (3,[(2,1),(21,1)])
private def p389 : Plan := ⟨[((1,9),f1),((2,9),f9),((2,8),f45),((2,7),f76),((3,7),f45),((3,6),f382),((4,6),f1)],5,f1⟩
private def v390 : List Dual := [d25,d26,d15,d26,d47,d25,d48]
private def d391 : Dual := (2,[(2,1),(21,1)])
private def p392 : Plan := ⟨[((0,9),f9),((1,8),f39),((2,8),f11),((3,7),f9),((3,6),f0)],6,f9⟩
private def v393 : List Dual := [d21,d155,d26,d15]
private def p394 : Plan := ⟨[((1,9),f9),((2,9),f9),((2,7),f39),((3,6),f10),((4,6),f9)],5,f9⟩
private def v395 : List Dual := [d21,d48]
private def t34 : Tree := (.step p378 v379 (.cut f4 (.step p380 v381 (.cut f31 (.cut f50 (.step p383 v384 (.endAt d385)) (.step p386 v387 (.endAt d388))) (.step p389 v390 (.endAt d391)))) (.step p392 v393 (.step p394 v395 (.endAt d25)))))
private def r396 : List F := [f45,f376,f207,f211,f1,f0]
private theorem s34 : Safe r396 r367 r43 3 := checks_sound t34 (by decide +kernel)
private def r397 : List F := [f376,f207,f211,f1,f0]
private theorem s35 : Safe r397 r367 r43 3 := safeCut f368 s33 s34
private def r398 : List F := [f207,f211,f1,f0]
private theorem s36 : Safe r398 r367 r43 3 := safeCut f145 s32 s35
private def p399 : Plan := ⟨[((1,9),f42),((2,9),f9),((2,8),f39),((2,7),f376),((4,7),f39),((5,6),f39)],6,f368⟩
private def v400 : List Dual := [d47,d26,d47,d47,d15]
private def f401 : F := ⟨0,0,2,0,0,0⟩
private def p402 : Plan := ⟨[((0,8),f9),((1,8),f371),((2,8),f9),((2,7),f9),((3,6),f401),((4,5),f376)],5,f38⟩
private def v403 : List Dual := [d232,d47,d26,d15,d47]
private def f404 : F := ⟨-2,1,-2,0,0,0⟩
private def f405 : F := ⟨-1,1,-2,0,0,0⟩
private def f406 : F := ⟨1,0,2,0,0,0⟩
private def p407 : Plan := ⟨[((0,8),f9),((1,8),f405),((2,8),f9),((2,7),f371),((3,6),f406),((4,5),f9)],5,f38⟩
private def v408 : List Dual := [d15,d223]
private def f409 : F := ⟨0,-1,4,0,0,0⟩
private def p410 : Plan := ⟨[((0,8),f9),((2,8),f376),((2,7),f409),((3,6),f406),((4,5),f9)],5,f38⟩
private def d411 : Dual := (1,[(0,1),(4,2)])
private def v412 : List Dual := [d25,d411,d25,d15,d25,d15]
private def t37 : Tree := (.step p399 v400 (.step p402 v403 (.cut f404 (.step p407 v408 (.endAt d23)) (.step p410 v412 (.endAt d138)))))
private def r413 : List F := [f368,f405,f211,f1,f0]
private theorem s37 : Safe r413 r367 r43 3 := checks_sound t37 (by decide +kernel)
private def f414 : F := ⟨-1,-2,5,0,0,0⟩
private def p415 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f45),((3,7),f9),((3,6),f42),((4,6),f376),((5,6),f376)],6,f414⟩
private def v416 : List Dual := [d47,d47,d21,d21,d15]
private def f417 : F := ⟨-2,-2,5,0,0,0⟩
private def f418 : F := ⟨-3,-3,7,0,0,0⟩
private def f419 : F := ⟨-4,-3,7,0,0,0⟩
private def f420 : F := ⟨-1,3,-6,0,0,0⟩
private def f421 : F := ⟨4,2,-4,0,0,0⟩
private def f422 : F := ⟨0,2,-4,0,0,0⟩
private def p423 : Plan := ⟨[((0,9),f9),((1,9),f414),((1,8),f420),((2,8),f197),((3,8),f418),((3,7),f197),((3,6),f421),((4,6),f414),((4,5),f422)],5,f414⟩
private def d424 : Dual := (1,[(8,3)])
private def d425 : Dual := (1,[(8,2)])
private def v426 : List Dual := [d25,d424,d14,d15,d14,d425,d25,d425,d47]
private def f427 : F := ⟨1,-1,3,0,0,0⟩
private def f428 : F := ⟨-3,-1,3,0,0,0⟩
private def p429 : Plan := ⟨[((0,9),f9),((1,9),f414),((1,8),f420),((2,8),f197),((3,7),f197),((3,6),f427),((4,6),f197),((4,5),f428)],5,f197⟩
private def v430 : List Dual := [d25,d424,d14,d14,d21,d14,d329,d14,d26,d15]
private def f431 : F := ⟨3,3,-7,0,0,0⟩
private def p432 : Plan := ⟨[((0,9),f9),((1,9),f414),((1,8),f420),((2,8),f414),((2,7),f431),((3,7),f414),((3,6),f421),((4,6),f414),((4,5),f422)],5,f414⟩
private def d433 : Dual := (1,[(7,3)])
private def d434 : Dual := (1,[(7,2)])
private def v435 : List Dual := [d26,d433,d26,d15,d26,d434,d26,d434,d25]
private def f436 : F := ⟨3,0,1,0,0,0⟩
private def p437 : Plan := ⟨[((0,9),f9),((1,8),f209),((2,7),f197),((3,6),f436),((4,5),f1)],5,f38⟩
private def d438 : Dual := (1,[(5,1),(6,1)])
private def v439 : List Dual := [d438,d48,d21,d26,d15]
private def f440 : F := ⟨1,2,-5,0,0,0⟩
private def p441 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f45),((3,7),f9),((3,6),f42),((4,6),f376),((5,6),f359)],5,f440⟩
private def v442 : List Dual := [d47,d47,d21,d26,d15]
private def f443 : F := ⟨-4,-3,9,0,0,0⟩
private def f444 : F := ⟨2,-2,6,0,0,0⟩
private def f445 : F := ⟨-2,-2,6,0,0,0⟩
private def p446 : Plan := ⟨[((0,9),f9),((1,9),f440),((1,8),f443),((2,8),f440),((2,7),f427),((3,7),f440),((3,6),f444),((4,6),f440),((4,5),f445)],5,f440⟩
private def d447 : Dual := (1,[(1,2),(2,1)])
private def v448 : List Dual := [d15,d447,d15,d25,d15,d129,d15,d191,d15]
private def t38 : Tree := (.cut f414 (.step p415 v416 (.cut f417 (.cut f418 (.cut f419 (.step p423 v426 (.endAt d23)) (.step p429 v430 (.endAt d23))) (.step p432 v435 (.endAt d23))) (.step p437 v439 (.endAt d23)))) (.step p441 v442 (.step p446 v448 (.endAt d23))))
private def r449 : List F := [f336,f359,f4,f45,f405,f211,f1,f0]
private def r450 : List F := [f9,f39,f11,f401,f376,f376,f401,f9,f122,f1]
private theorem s38 : Safe r449 r450 r43 2 := checks_sound t38 (by decide +kernel)
private def p451 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f45),((3,7),f9),((3,6),f42),((4,6),f376)],5,f376⟩
private def v452 : List Dual := [d25,d25,d53,d53,d26,d15]
private def f453 : F := ⟨3,1,-3,0,0,0⟩
private def p454 : Plan := ⟨[((1,9),f39),((2,8),f45),((2,7),f453),((3,7),f1),((3,6),f320),((4,6),f1)],5,f1⟩
private def v455 : List Dual := [d48,d25,d15,d47,d47,d48,d15,d26]
private def d456 : Dual := (3,[(2,1),(22,1)])
private def t39 : Tree := (.step p451 v452 (.step p454 v455 (.endAt d456)))
private def f457 : F := ⟨1,1,-3,0,0,0⟩
private def r458 : List F := [f457,f359,f4,f45,f405,f211,f1,f0]
private theorem s39 : Safe r458 r450 r43 2 := checks_sound t39 (by decide +kernel)
private def r459 : List F := [f359,f4,f45,f405,f211,f1,f0]
private theorem s40 : Safe r459 r450 r43 2 := safeCut f336 s38 s39
private def p460 : Plan := ⟨[((0,9),f9),((1,9),f45),((1,8),f11),((2,8),f11),((3,8),f45),((3,7),f9),((3,6),f42),((4,6),f1),((4,5),f457)],5,f1⟩
private def v461 : List Dual := [d26,d26,d25,d15,d21]
private def f462 : F := ⟨0,-1,3,0,0,0⟩
private def f463 : F := ⟨2,-1,3,0,0,0⟩
private def f464 : F := ⟨4,-1,3,0,0,0⟩
private def p465 : Plan := ⟨[((0,9),f9),((1,9),f405),((2,8),f405),((2,7),f463),((3,7),f405),((3,6),f464),((4,6),f1)],5,f1⟩
private def d466 : Dual := (2,[(1,1),(2,1),(4,1)])
private def v467 : List Dual := [d466,d466,d15,d466,d15,d47,d48,d26,d15,d15,d26]
private def d468 : Dual := (4,[(16,1),(21,1),(22,1)])
private def f469 : F := ⟨0,1,-3,0,0,0⟩
private def p470 : Plan := ⟨[((0,9),f9),((1,9),f1),((1,8),f469),((2,8),f1),((2,7),f11),((3,7),f1),((3,6),f320),((4,6),f1)],5,f1⟩
private def v471 : List Dual := [d47,d15,d47,d47,d47,d48]
private def d472 : Dual := (4,[(16,1),(22,1)])
private def t41 : Tree := (.step p460 v461 (.cut f462 (.step p465 v467 (.endAt d468)) (.step p470 v471 (.endAt d472))))
private def r473 : List F := [f469,f4,f45,f405,f211,f1,f0]
private theorem s41 : Safe r473 r450 r43 2 := checks_sound t41 (by decide +kernel)
private def r474 : List F := [f4,f45,f405,f211,f1,f0]
private theorem s42 : Safe r474 r450 r43 2 := safeCut f359 s40 s41
private def p475 : Plan := ⟨[((0,9),f9),((1,8),f39),((2,8),f11),((3,7),f9),((3,6),f371),((4,6),f376)],5,f376⟩
private def d476 : Dual := (1,[(5,2)])
private def v477 : List Dual := [d21,d476,d47,d47,d15,d47,d25,d26]
private def p478 : Plan := ⟨[((1,9),f11),((2,7),f211),((3,7),f9),((3,6),f401),((4,6),f9)],5,f9⟩
private def d479 : Dual := (1,[(3,1),(5,1)])
private def v480 : List Dual := [d479,d21,d47,d15]
private def p481 : Plan := ⟨[((0,9),f9),((1,8),f39),((2,8),f11),((3,7),f9),((3,6),f371),((4,6),f9),((4,5),f405)],5,f9⟩
private def v482 : List Dual := [d21,d476,d15,d25,d26]
private def f483 : F := ⟨2,-1,4,0,0,0⟩
private def p484 : Plan := ⟨[((0,9),f9),((1,9),f405),((2,8),f405),((2,7),f463),((3,7),f405),((3,6),f483),((4,6),f9)],5,f9⟩
private def d485 : Dual := (1,[(0,1),(6,1)])
private def v486 : List Dual := [d26,d26,d485,d26,d485,d26,d15,d15,d26]
private def d487 : Dual := (3,[(16,1),(21,1)])
private def p488 : Plan := ⟨[((0,9),f9),((1,9),f9),((1,8),f404),((2,8),f9),((2,7),f39),((3,7),f9),((3,6),f401),((4,6),f9)],5,f9⟩
private def v489 : List Dual := [d15,d48,d48]
private def d490 : Dual := (3,[(16,1)])
private def t43 : Tree := (.cut f203 (.step p475 v477 (.step p478 v480 (.endAt d362))) (.step p481 v482 (.cut f141 (.step p484 v486 (.endAt d487)) (.step p488 v489 (.endAt d490)))))
private def r491 : List F := [f117,f45,f405,f211,f1,f0]
private theorem s43 : Safe r491 r450 r43 2 := checks_sound t43 (by decide +kernel)
private def r492 : List F := [f45,f405,f211,f1,f0]
private theorem s44 : Safe r492 r450 r43 2 := safeCut f4 s42 s43
private def p493 : Plan := ⟨[((1,9),f42),((2,9),f9),((2,8),f39),((2,7),f376),((4,7),f39),((5,6),f9)],5,f1⟩
private def v494 : List Dual := [d47,d26,d47,d47]
private theorem s45 : Safe r492 r367 r43 3 := safeMove p493 v494 (by decide +kernel) s44
private def r495 : List F := [f405,f211,f1,f0]
private theorem s46 : Safe r495 r367 r43 3 := safeCut f368 s37 s45
private def r496 : List F := [f211,f1,f0]
private theorem s47 : Safe r496 r367 r43 3 := safeCut f207 s36 s46
private def p497 : Plan := ⟨[((0,9),f9),((1,9),f39),((1,8),f139),((4,8),f39),((5,8),f9)],5,f42⟩
private def v498 : List Dual := [d26,d15,d26]
private theorem s48 : Safe r496 r126 r43 4 := safeMove p497 v498 (by decide +kernel) s47
private def r499 : List F := [f1,f0]
private theorem s49 : Safe r499 r126 r43 4 := safeCut f2 s18 s48
private def p500 : Plan := ⟨[((0,9),f9),((1,8),f10),((5,8),f9)],5,f42⟩
private def v501 : List Dual := [d26,d15,d15]
private def p502 : Plan := ⟨[((1,9),f9),((2,9),f42),((2,7),f139)],6,f9⟩
private def v503 : List Dual := [d284,d15]
private def p504 : Plan := ⟨[((2,9),f9),((2,8),f42),((4,7),f42),((4,5),f211)],4,f368⟩
private def v505 : List Dual := [d15,d26,d26]
private def p506 : Plan := ⟨[((0,9),f9),((1,8),f209),((3,8),f9),((3,7),f9),((3,6),f406)],6,f9⟩
private def v507 : List Dual := [d15,d25]
private def d508 : Dual := (1,[(16,1)])
private def f509 : F := ⟨3,-1,3,0,0,0⟩
private def p510 : Plan := ⟨[((0,9),f9),((3,8),f211),((3,7),f9),((3,6),f509)],6,f211⟩
private def v511 : List Dual := [d26,d15,d134,d26,d15,d25]
private def p512 : Plan := ⟨[((2,9),f9),((2,8),f42),((4,7),f42)],4,f376⟩
private def v513 : List Dual := [d130,d191,d15,d26]
private def p514 : Plan := ⟨[((2,9),f9),((3,7),f9),((3,6),f406)],6,f9⟩
private def v515 : List Dual := [d447,d15]
private def t50 : Tree := (.step p500 v501 (.step p502 v503 (.cut f209 (.step p504 v505 (.cut f327 (.step p506 v507 (.endAt d508)) (.step p510 v511 (.endAt d138)))) (.step p512 v513 (.step p514 v515 (.endAt d53))))))
private def f516 : F := ⟨0,0,-1,0,0,0⟩
private def r517 : List F := [f516,f0]
private theorem s50 : Safe r517 r126 r43 4 := checks_sound t50 (by decide +kernel)
private def r518 : List F := [f0]
private theorem s51 : Safe r518 r126 r43 4 := safeCut f1 s49 s50
private def p519 : Plan := ⟨[((1,9),f9),((2,9),f9),((4,9),f39),((5,6),f39)],6,f107⟩
private def v520 : List Dual := [d26,d26,d15,d25,d25]
private def p521 : Plan := ⟨[((0,8),f9),((2,8),f39),((2,7),f117),((4,5),f39)],5,f38⟩
private def v522 : List Dual := [d26,d113,d26,d26,d113,d26,d113,d15,d191]
private def p523 : Plan := ⟨[((0,8),f9),((2,8),f9),((3,6),f39),((4,5),f117)],5,f38⟩
private def v524 : List Dual := [d26,d113,d26,d113,d26,d113]
private def t52 : Tree := (.step p519 v520 (.step p521 v522 (.step p523 v524 (.endAt d138))))
private def f525 : F := ⟨0,-1,0,0,0,0⟩
private def r526 : List F := [f107,f1,f525]
private def r527 : List F := [f38,f9,f9,f10,f39,f39,f19,f38,f38,f152]
private theorem s52 : Safe r526 r527 r43 3 := checks_sound t52 (by decide +kernel)
private def p528 : Plan := ⟨[((0,9),f9),((2,9),f11),((4,9),f7),((4,8),f12),((4,7),f9),((4,5),f9)],5,f1⟩
private def v529 : List Dual := [d15,d53,d21]
private def f530 : F := ⟨-6,0,1,0,0,0⟩
private def p531 : Plan := ⟨[((0,9),f9),((1,9),f9),((2,9),f11),((3,9),f9),((4,9),f50),((4,8),f9),((4,7),f11),((5,6),f9)],5,f4⟩
private def v532 : List Dual := [d15,d47]
private def p533 : Plan := ⟨[((0,9),f9),((1,9),f9),((2,9),f11),((3,9),f9),((4,8),f9),((4,7),f4),((5,6),f9)],5,f4⟩
private def v534 : List Dual := [d25,d47,d15,d26,d26,d15]
private def p535 : Plan := ⟨[((0,9),f9),((2,9),f11),((4,8),f12),((4,7),f9),((4,5),f6)],5,f28⟩
private def v536 : List Dual := [d26,d21,d26,d15]
private def p537 : Plan := ⟨[((0,9),f9),((1,9),f6),((2,9),f11),((3,8),f9),((4,7),f12),((5,6),f9)],5,f19⟩
private def d538 : Dual := (1,[(1,1),(5,1)])
private def v539 : List Dual := [d26,d21,d26,d15,d15,d538]
private def p540 : Plan := ⟨[((0,9),f9),((2,9),f5),((2,8),f44),((4,8),f45),((4,7),f9),((4,5),f9)],5,f1⟩
private def v541 : List Dual := [d26,d15,d26,d47,d53]
private def f542 : F := ⟨9,1,-3,0,0,0⟩
private def p543 : Plan := ⟨[((0,9),f9),((1,9),f9),((2,9),f5),((3,8),f9),((3,7),f44),((4,6),f45),((5,6),f45)],6,f542⟩
private def d544 : Dual := (1,[(0,3),(4,2)])
private def d545 : Dual := (1,[(0,2)])
private def v546 : List Dual := [d26,d15,d26,d26,d544,d130,d545,d53]
private def t53 : Tree := (.cut f7 (.cut f8 (.step p528 v529 (.cut f530 (.step p531 v532 (.endAt d23)) (.step p533 v534 (.endAt d23)))) (.step p535 v536 (.step p537 v539 (.endAt d23)))) (.step p540 v541 (.step p543 v546 (.endAt d23))))
private def r547 : List F := [f6,f5,f1,f525]
private def r548 : List F := [f9,f10,f11,f38,f39,f39,f38,f9,f12,f3]
private theorem s53 : Safe r547 r548 r43 2 := checks_sound t53 (by decide +kernel)
private def p549 : Plan := ⟨[((0,9),f9),((2,8),f11),((4,7),f9),((4,5),f1)],5,f9⟩
private def v550 : List Dual := [d26,d47,d47,d26,d15]
private def p551 : Plan := ⟨[((0,9),f9),((1,9),f1),((3,8),f1),((3,6),f76)],6,f1⟩
private def v552 : List Dual := [d26,d26,d73,d25,d73,d26]
private def d553 : Dual := (2,[(16,1),(21,1)])
private def t54 : Tree := (.step p549 v550 (.step p551 v552 (.endAt d553)))
private def r554 : List F := [f82,f5,f1,f525]
private theorem s54 : Safe r554 r548 r43 2 := checks_sound t54 (by decide +kernel)
private def r555 : List F := [f5,f1,f525]
private theorem s55 : Safe r555 r548 r43 2 := safeCut f6 s53 s54
private def p556 : Plan := ⟨[((1,9),f9),((2,9),f9),((4,9),f39),((5,6),f19)],5,f3⟩
private def v557 : List Dual := [d26,d191,d25,d25]
private theorem s56 : Safe r555 r527 r43 3 := safeMove p556 v557 (by decide +kernel) s55
private def r558 : List F := [f1,f525]
private theorem s57 : Safe r558 r527 r43 3 := safeCut f107 s52 s56
private def p559 : Plan := ⟨[((0,9),f9),((4,9),f39),((5,8),f19)],5,f264⟩
private theorem s58 : Safe r558 r126 r43 4 := safeMove p559 v505 (by decide +kernel) s57
private def p560 : Plan := ⟨[((0,9),f9),((5,8),f19)],5,f264⟩
private def v561 : List Dual := [d26,d26,d15,d15]
private def p562 : Plan := ⟨[((1,9),f9),((2,9),f9)],6,f19⟩
private def v563 : List Dual := [d26,d26,d15]
private def f564 : F := ⟨1,-1,0,0,0,0⟩
private def p565 : Plan := ⟨[((2,9),f19),((2,8),f564)],6,f9⟩
private def v566 : List Dual := [d26,d26]
private def p567 : Plan := ⟨[((3,9),f9),((3,7),f564)],5,f9⟩
private def v568 : List Dual := [d26,d26,d26,d130]
private def t59 : Tree := (.step p560 v561 (.step p562 v563 (.step p565 v566 (.step p567 v568 (.endAt d48)))))
private def r569 : List F := [f516,f525]
private theorem s59 : Safe r569 r126 r43 4 := checks_sound t59 (by decide +kernel)
private def r570 : List F := [f525]
private theorem s60 : Safe r570 r126 r43 4 := safeCut f1 s58 s59
private def r571 : List F := []
theorem closed : Safe r571 r126 r43 4 := safeCut f0 s51 s60
end FiveCert.Chamber.Replay.Gap15Run15

namespace FiveCert.Chamber.Replay.Gap15Run16
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,0,1,0,0,0⟩
private def f1 : F := ⟨-2,0,1,0,0,0⟩
private def f2 : F := ⟨-1,-2,1,0,0,0⟩
private def f3 : F := ⟨-2,-2,1,0,0,0⟩
private def f4 : F := ⟨2,0,-1,0,0,0⟩
private def f5 : F := ⟨1,0,0,0,0,0⟩
private def f6 : F := ⟨3,2,0,0,0,0⟩
private def f7 : F := ⟨1,2,0,0,0,0⟩
private def f8 : F := ⟨0,0,1,0,0,0⟩
private def p9 : Plan := ⟨[((0,9),f5),((1,9),f6),((4,9),f2),((4,8),f7),((5,8),f8)],8,f4⟩
private def d10 : Dual := (1,[(1,1)])
private def d11 : Dual := (1,[(4,1)])
private def d12 : Dual := (1,[(0,1)])
private def v13 : List Dual := [d10,d11,d12]
private def f14 : F := ⟨3,0,-1,0,0,0⟩
private def f15 : F := ⟨1,2,1,0,0,0⟩
private def f16 : F := ⟨0,0,0,0,0,0⟩
private def p17 : Plan := ⟨[((1,9),f14),((1,8),f15),((2,6),f5),((3,6),f0),((4,5),f8)],5,f16⟩
private def d18 : Dual := (1,[(3,1)])
private def v19 : List Dual := [d12,d18,d11,d12,d18]
private def p20 : Plan := ⟨[((0,8),f5),((1,8),f5),((2,8),f5),((2,7),f15),((3,6),f0),((4,5),f5)],5,f16⟩
private def v21 : List Dual := [d18]
private def t0 : Tree := (.step p9 v13 (.step p17 v19 (.step p20 v21 (.endAt d11))))
private def r22 : List F := [f4,f3,f2,f1,f0]
private def f23 : F := ⟨3,0,1,0,0,0⟩
private def r24 : List F := [f5,f6,f16,f16,f8,f8,f16,f16,f6,f23]
private def f25 : F := ⟨4,1,1,0,0,0⟩
private def f26 : F := ⟨1,1,1,0,0,0⟩
private def f27 : F := ⟨4,2,1,0,0,0⟩
private def r28 : List F := [f16,f16,f16,f16,f25,f26,f5,f16,f16,f27]
private theorem s0 : Safe r22 r24 r28 3 := checks_sound t0 (by decide +kernel)
private def f29 : F := ⟨-5,-2,1,0,0,0⟩
private def f30 : F := ⟨-6,-2,1,0,0,0⟩
private def f31 : F := ⟨-7,-2,1,0,0,0⟩
private def f32 : F := ⟨-8,-2,1,0,0,0⟩
private def f33 : F := ⟨4,2,0,0,0,0⟩
private def f34 : F := ⟨2,0,0,0,0,0⟩
private def p35 : Plan := ⟨[((1,9),f33),((2,9),f5),((3,9),f5),((4,9),f31),((4,8),f6),((4,6),f34),((4,5),f34)],5,f1⟩
private def d36 : Dual := (1,[(7,1)])
private def v37 : List Dual := [d12,d36]
private def f38 : F := ⟨-11,-2,1,0,0,0⟩
private def f39 : F := ⟨-12,-2,1,0,0,0⟩
private def f40 : F := ⟨-13,-2,1,0,0,0⟩
private def f41 : F := ⟨4,0,0,0,0,0⟩
private def f42 : F := ⟨6,2,0,0,0,0⟩
private def f43 : F := ⟨-6,0,1,0,0,0⟩
private def p44 : Plan := ⟨[((0,9),f5),((1,9),f33),((2,9),f41),((3,9),f5),((4,9),f39),((4,8),f42),((4,7),f34),((5,7),f5),((5,6),f5)],5,f43⟩
private def d45 : Dual := (1,[(5,1)])
private def v46 : List Dual := [d12,d45]
private def d47 : Dual := (1,[(18,1)])
private def f48 : F := ⟨-10,-2,1,0,0,0⟩
private def f49 : F := ⟨13,2,-1,0,0,0⟩
private def f50 : F := ⟨-18,-2,2,0,0,0⟩
private def p51 : Plan := ⟨[((0,9),f5),((1,9),f33),((2,9),f41),((3,9),f5),((4,8),f42),((4,7),f48),((5,7),f49),((5,6),f5)],5,f50⟩
private def d52 : Dual := (1,[(2,1)])
private def d53 : Dual := (3,[(2,2),(3,4)])
private def v54 : List Dual := [d52,d12,d53,d10,d12]
private def f55 : F := ⟨5,2,0,0,0,0⟩
private def f56 : F := ⟨-9,-2,1,0,0,0⟩
private def f57 : F := ⟨12,2,-1,0,0,0⟩
private def f58 : F := ⟨-17,-2,2,0,0,0⟩
private def p59 : Plan := ⟨[((0,9),f5),((1,9),f33),((2,9),f41),((3,8),f5),((4,8),f55),((4,7),f56),((5,7),f57),((5,6),f5)],5,f58⟩
private def d60 : Dual := (3,[(1,2),(2,1)])
private def d61 : Dual := (3,[(1,1),(2,5)])
private def v62 : List Dual := [d60,d12,d61,d10,d12]
private def f63 : F := ⟨11,2,-1,0,0,0⟩
private def p64 : Plan := ⟨[((0,9),f5),((1,9),f33),((2,9),f31),((2,8),f63),((3,8),f5),((4,8),f43),((4,7),f34),((5,7),f5),((5,6),f5)],5,f43⟩
private def v65 : List Dual := [d10,d12,d52,d18]
private def p66 : Plan := ⟨[((1,9),f33),((2,9),f5),((3,9),f5),((4,8),f6),((4,6),f34),((4,5),f29)],5,f55⟩
private def v67 : List Dual := [d52,d10,d12]
private def f68 : F := ⟨-3,0,1,0,0,0⟩
private def f69 : F := ⟨9,2,-1,0,0,0⟩
private def f70 : F := ⟨8,4,-1,0,0,0⟩
private def p71 : Plan := ⟨[((0,9),f5),((1,9),f68),((2,8),f41),((3,8),f5),((4,8),f43),((4,7),f69),((5,7),f30),((5,6),f5)],5,f70⟩
private def d72 : Dual := (2,[(3,1),(4,1)])
private def v73 : List Dual := [d72,d10,d12,d10,d12,d12,d10]
private def t1 : Tree := (.cut f32 (.step p35 v37 (.cut f38 (.cut f39 (.cut f40 (.step p44 v46 (.endAt d47)) (.step p51 v54 (.endAt d47))) (.step p59 v62 (.endAt d47))) (.step p64 v65 (.endAt d47)))) (.step p66 v67 (.step p71 v73 (.endAt d47))))
private def r74 : List F := [f31,f30,f29,f68,f3,f2,f1,f0]
private def r75 : List F := [f16,f33,f5,f5,f8,f8,f34,f16,f6,f0]
private theorem s1 : Safe r74 r75 r28 2 := checks_sound t1 (by decide +kernel)
private def f76 : F := ⟨2,2,0,0,0,0⟩
private def f77 : F := ⟨-4,-2,1,0,0,0⟩
private def p78 : Plan := ⟨[((1,9),f33),((2,9),f5),((3,8),f5),((4,8),f76),((4,6),f34),((4,5),f77)],5,f33⟩
private def p79 : Plan := ⟨[((0,9),f5),((1,9),f6),((1,8),f29),((2,8),f41),((4,8),f7),((4,7),f34),((5,7),f5)],5,f76⟩
private def v80 : List Dual := [d10]
private def d81 : Dual := (5,[(16,1)])
private def t2 : Tree := (.step p78 v67 (.step p79 v80 (.endAt d81)))
private def f82 : F := ⟨6,2,-1,0,0,0⟩
private def r83 : List F := [f82,f30,f29,f68,f3,f2,f1,f0]
private theorem s2 : Safe r83 r75 r28 2 := checks_sound t2 (by decide +kernel)
private def r84 : List F := [f30,f29,f68,f3,f2,f1,f0]
private theorem s3 : Safe r84 r75 r28 2 := safeCut f31 s1 s2
private def f85 : F := ⟨-3,-2,1,0,0,0⟩
private def p86 : Plan := ⟨[((1,9),f33),((2,8),f5),((3,8),f5),((4,8),f7),((4,6),f34),((4,5),f85)],5,f6⟩
private def d87 : Dual := (3,[(1,2),(3,1)])
private def v88 : List Dual := [d87,d10,d12]
private def f89 : F := ⟨-1,2,0,0,0,0⟩
private def f90 : F := ⟨3,0,0,0,0,0⟩
private def f91 : F := ⟨0,2,0,0,0,0⟩
private def p92 : Plan := ⟨[((0,9),f5),((1,9),f76),((1,8),f85),((2,8),f90),((3,8),f5),((4,8),f91),((4,7),f34),((5,6),f5)],5,f7⟩
private def d93 : Dual := (3,[(2,2),(4,1)])
private def v94 : List Dual := [d93,d12]
private def p95 : Plan := ⟨[((0,9),f5),((1,9),f76),((1,8),f85),((2,8),f90),((3,8),f5),((4,7),f76),((5,6),f5)],5,f7⟩
private def v96 : List Dual := [d93,d12,d12]
private def t4 : Tree := (.step p86 v88 (.cut f89 (.step p92 v94 (.endAt d47)) (.step p95 v96 (.endAt d47))))
private def f97 : F := ⟨5,2,-1,0,0,0⟩
private def r98 : List F := [f97,f29,f68,f3,f2,f1,f0]
private theorem s4 : Safe r98 r75 r28 2 := checks_sound t4 (by decide +kernel)
private def r99 : List F := [f29,f68,f3,f2,f1,f0]
private theorem s5 : Safe r99 r75 r28 2 := safeCut f30 s3 s4
private def f100 : F := ⟨-4,0,1,0,0,0⟩
private def f101 : F := ⟨-5,0,1,0,0,0⟩
private def p102 : Plan := ⟨[((1,9),f0),((1,8),f97),((2,8),f5),((3,8),f5),((4,8),f100),((4,6),f34),((4,5),f34)],5,f1⟩
private def d103 : Dual := (1,[(6,1)])
private def v104 : List Dual := [d103,d52,d12,d103]
private def f105 : F := ⟨-9,-2,2,0,0,0⟩
private def f106 : F := ⟨-10,-2,2,0,0,0⟩
private def f107 : F := ⟨-11,-2,2,0,0,0⟩
private def f108 : F := ⟨8,2,-1,0,0,0⟩
private def f109 : F := ⟨7,2,-1,0,0,0⟩
private def p110 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f108),((3,8),f5),((4,8),f106),((4,7),f109),((5,6),f5)],5,f100⟩
private def v111 : List Dual := [d11,d45,d12,d45,d11]
private def p112 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f108),((3,8),f5),((4,7),f68),((5,6),f5)],5,f100⟩
private def v113 : List Dual := [d11,d45,d11,d11,d12,d10,d10,d12]
private def p114 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f108),((3,7),f5),((4,7),f68),((5,6),f5)],5,f100⟩
private def v115 : List Dual := [d18,d11,d18,d18,d12,d10,d10,d12]
private def f116 : F := ⟨9,2,-2,0,0,0⟩
private def p117 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f0),((2,7),f116),((3,7),f5),((4,7),f68),((5,6),f5)],5,f100⟩
private def v118 : List Dual := [d52,d36,d12,d52,d52]
private def p119 : Plan := ⟨[((1,9),f0),((1,8),f97),((2,8),f5),((3,8),f5),((4,6),f34),((4,5),f1)],5,f34⟩
private def v120 : List Dual := [d103,d52,d18,d10,d12]
private def f121 : F := ⟨-6,0,2,0,0,0⟩
private def p122 : Plan := ⟨[((0,9),f5),((1,9),f5),((1,8),f121),((2,8),f90),((2,7),f97),((3,7),f5),((4,7),f5),((5,6),f5)],6,f16⟩
private def d123 : Dual := (1,[(1,1),(3,1)])
private def v124 : List Dual := [d123,d52]
private def t6 : Tree := (.cut f101 (.step p102 v104 (.cut f105 (.cut f106 (.cut f107 (.step p110 v111 (.endAt d47)) (.step p112 v113 (.endAt d47))) (.step p114 v115 (.endAt d47))) (.step p117 v118 (.endAt d47)))) (.step p119 v120 (.step p122 v124 (.endAt d47))))
private def f125 : F := ⟨4,2,-1,0,0,0⟩
private def r126 : List F := [f100,f125,f68,f3,f2,f1,f0]
private theorem s6 : Safe r126 r75 r28 2 := checks_sound t6 (by decide +kernel)
private def p127 : Plan := ⟨[((1,9),f0),((1,8),f97),((2,8),f5),((3,6),f5),((4,6),f5),((4,5),f0)],5,f5⟩
private def v128 : List Dual := [d45,d10,d45,d52,d12]
private def f129 : F := ⟨-4,0,2,0,0,0⟩
private def p130 : Plan := ⟨[((0,9),f5),((1,8),f129),((2,8),f34),((2,7),f97),((3,7),f5),((3,6),f5)],6,f5⟩
private def d131 : Dual := (1,[(2,1),(5,1)])
private def v132 : List Dual := [d131,d10]
private def d133 : Dual := (1,[(16,1)])
private def t7 : Tree := (.step p127 v128 (.step p130 v132 (.endAt d133)))
private def r134 : List F := [f14,f125,f68,f3,f2,f1,f0]
private theorem s7 : Safe r134 r75 r28 2 := checks_sound t7 (by decide +kernel)
private def r135 : List F := [f125,f68,f3,f2,f1,f0]
private theorem s8 : Safe r135 r75 r28 2 := safeCut f100 s6 s7
private def r136 : List F := [f68,f3,f2,f1,f0]
private theorem s9 : Safe r136 r75 r28 2 := safeCut f29 s5 s8
private def p137 : Plan := ⟨[((0,9),f5),((1,9),f6),((4,9),f2),((4,8),f7),((5,8),f34)],5,f1⟩
private def v138 : List Dual := [d10,d18]
private theorem s10 : Safe r136 r24 r28 3 := safeMove p137 v138 (by decide +kernel) s9
private def r139 : List F := [f3,f2,f1,f0]
private theorem s11 : Safe r139 r24 r28 3 := safeCut f4 s0 s10
private def f140 : F := ⟨3,2,-2,0,0,0⟩
private def p141 : Plan := ⟨[((0,9),f5),((1,9),f6),((4,8),f8),((5,8),f8)],8,f140⟩
private def v142 : List Dual := [d11,d11,d12,d52,d10]
private def f143 : F := ⟨4,2,-2,0,0,0⟩
private def f144 : F := ⟨0,0,2,0,0,0⟩
private def p145 : Plan := ⟨[((1,9),f143),((1,8),f144),((2,6),f5),((3,6),f0),((4,5),f8)],5,f16⟩
private def d146 : Dual := (1,[(2,1),(3,1)])
private def v147 : List Dual := [d12,d11,d18,d11,d12,d146]
private def f148 : F := ⟨2,2,-1,0,0,0⟩
private def p149 : Plan := ⟨[((0,8),f5),((1,8),f148),((2,8),f5),((2,7),f144),((3,6),f0),((4,5),f5)],5,f16⟩
private def v150 : List Dual := [d10,d11,d18]
private def t12 : Tree := (.step p141 v142 (.step p145 v147 (.step p149 v150 (.endAt d47))))
private def f151 : F := ⟨1,2,-1,0,0,0⟩
private def r152 : List F := [f140,f151,f2,f1,f0]
private theorem s12 : Safe r152 r24 r28 3 := checks_sound t12 (by decide +kernel)
private def f153 : F := ⟨-5,-2,2,0,0,0⟩
private def f154 : F := ⟨-7,-4,3,0,0,0⟩
private def f155 : F := ⟨-2,-2,2,0,0,0⟩
private def f156 : F := ⟨6,4,-2,0,0,0⟩
private def f157 : F := ⟨-6,-4,3,0,0,0⟩
private def f158 : F := ⟨3,2,-1,0,0,0⟩
private def f159 : F := ⟨-3,-2,2,0,0,0⟩
private def p160 : Plan := ⟨[((1,9),f155),((1,8),f156),((2,8),f5),((3,8),f148),((4,8),f157),((4,6),f158),((4,5),f158)],5,f159⟩
private def d161 : Dual := (1,[(4,1),(5,1)])
private def d162 : Dual := (1,[(3,2)])
private def v163 : List Dual := [d161,d162,d18,d12,d18,d18,d161]
private def f164 : F := ⟨-12,-8,5,0,0,0⟩
private def f165 : F := ⟨-13,-8,5,0,0,0⟩
private def f166 : F := ⟨-14,-8,5,0,0,0⟩
private def f167 : F := ⟨-4,-2,2,0,0,0⟩
private def f168 : F := ⟨10,6,-3,0,0,0⟩
private def f169 : F := ⟨9,6,-3,0,0,0⟩
private def p170 : Plan := ⟨[((0,9),f5),((1,9),f167),((1,8),f158),((2,8),f168),((3,8),f5),((4,8),f165),((4,7),f169),((5,6),f5)],5,f153⟩
private def d171 : Dual := (1,[(6,3)])
private def v172 : List Dual := [d11,d103,d171,d12,d171,d11]
private def p173 : Plan := ⟨[((0,9),f5),((1,9),f167),((1,8),f158),((2,8),f168),((3,8),f5),((4,7),f167),((5,6),f5)],5,f153⟩
private def v174 : List Dual := [d11,d103,d171,d11,d11,d12,d10,d10,d12]
private def p175 : Plan := ⟨[((0,9),f5),((1,9),f167),((1,8),f158),((2,8),f168),((3,7),f5),((4,7),f167),((5,6),f5)],5,f153⟩
private def d176 : Dual := (1,[(5,3)])
private def v177 : List Dual := [d18,d45,d176,d18,d18,d12,d10,d10,d12]
private def f178 : F := ⟨12,8,-5,0,0,0⟩
private def p179 : Plan := ⟨[((0,9),f5),((1,9),f167),((1,8),f158),((2,8),f155),((2,7),f178),((3,7),f5),((4,7),f167),((5,6),f5)],5,f153⟩
private def d180 : Dual := (1,[(5,1),(6,1)])
private def v181 : List Dual := [d52,d11,d180,d12,d52,d52]
private def p182 : Plan := ⟨[((1,9),f155),((1,8),f156),((2,8),f5),((3,8),f148),((4,6),f158),((4,5),f159)],5,f158⟩
private def d183 : Dual := (1,[(1,1),(4,1)])
private def v184 : List Dual := [d161,d162,d18,d18,d52,d18,d183,d12]
private def f185 : F := ⟨-9,-6,5,0,0,0⟩
private def p186 : Plan := ⟨[((0,9),f5),((1,9),f148),((1,8),f185),((2,8),f125),((2,7),f156),((3,7),f5),((4,7),f148),((5,6),f148)],6,f2⟩
private def d187 : Dual := (1,[(1,1),(2,1),(4,1)])
private def v188 : List Dual := [d18,d187,d18,d162,d18,d18,d11]
private def t13 : Tree := (.cut f154 (.step p160 v163 (.cut f164 (.cut f165 (.cut f166 (.step p170 v172 (.endAt d47)) (.step p173 v174 (.endAt d47))) (.step p175 v177 (.endAt d47))) (.step p179 v181 (.endAt d47)))) (.step p182 v184 (.step p186 v188 (.endAt d47))))
private def r189 : List F := [f153,f167,f151,f2,f1,f0]
private def r190 : List F := [f16,f33,f5,f148,f8,f8,f158,f16,f6,f155]
private theorem s13 : Safe r189 r190 r28 2 := checks_sound t13 (by decide +kernel)
private def p191 : Plan := ⟨[((1,9),f155),((1,8),f156),((2,8),f5),((3,6),f148),((4,6),f5),((4,5),f0)],5,f5⟩
private def d192 : Dual := (1,[(3,1),(4,1)])
private def d193 : Dual := (1,[(2,2)])
private def v194 : List Dual := [d192,d193,d52,d11,d10,d12]
private def f195 : F := ⟨-5,-2,3,0,0,0⟩
private def p196 : Plan := ⟨[((0,9),f5),((1,8),f195),((2,8),f34),((2,7),f156),((3,7),f5),((3,6),f148)],6,f5⟩
private def v197 : List Dual := [d183,d193,d52]
private def t14 : Tree := (.step p191 v194 (.step p196 v197 (.endAt d133)))
private def r198 : List F := [f143,f167,f151,f2,f1,f0]
private theorem s14 : Safe r198 r190 r28 2 := checks_sound t14 (by decide +kernel)
private def r199 : List F := [f167,f151,f2,f1,f0]
private theorem s15 : Safe r199 r190 r28 2 := safeCut f153 s13 s14
private def p200 : Plan := ⟨[((0,9),f5),((1,9),f6),((4,8),f8),((5,8),f158)],5,f159⟩
private def v201 : List Dual := [d11,d10,d146,d52,d10]
private theorem s16 : Safe r199 r24 r28 3 := safeMove p200 v201 (by decide +kernel) s15
private def r202 : List F := [f151,f2,f1,f0]
private theorem s17 : Safe r202 r24 r28 3 := safeCut f140 s12 s16
private def r203 : List F := [f2,f1,f0]
private theorem s18 : Safe r203 r24 r28 3 := safeCut f3 s11 s17
private def f204 : F := ⟨2,0,1,0,0,0⟩
private def p205 : Plan := ⟨[((0,9),f5),((1,9),f204),((1,8),f151),((4,8),f8),((5,8),f8)],8,f4⟩
private def v206 : List Dual := [d10,d18,d18,d12]
private def p207 : Plan := ⟨[((1,9),f14),((1,8),f144),((2,7),f151),((2,6),f5),((3,6),f0),((4,5),f8)],5,f16⟩
private def v208 : List Dual := [d12,d18,d10,d52,d18,d12,d52]
private def p209 : Plan := ⟨[((0,8),f5),((1,8),f5),((2,8),f5),((2,7),f144),((3,6),f0),((4,5),f148)],5,f16⟩
private def v210 : List Dual := [d18,d52,d10]
private def t19 : Tree := (.step p205 v206 (.step p207 v208 (.step p209 v210 (.endAt d11))))
private def f211 : F := ⟨0,2,-1,0,0,0⟩
private def r212 : List F := [f4,f211,f1,f0]
private theorem s19 : Safe r212 r24 r28 3 := checks_sound t19 (by decide +kernel)
private def f213 : F := ⟨-6,-2,2,0,0,0⟩
private def f214 : F := ⟨-8,0,1,0,0,0⟩
private def f215 : F := ⟨-9,0,1,0,0,0⟩
private def f216 : F := ⟨-11,-4,3,0,0,0⟩
private def f217 : F := ⟨-12,-4,3,0,0,0⟩
private def f218 : F := ⟨7,0,0,0,0,0⟩
private def f219 : F := ⟨3,4,-2,0,0,0⟩
private def f220 : F := ⟨6,0,0,0,0,0⟩
private def p221 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,8),f219),((4,8),f216),((4,7),f220),((4,6),f151),((5,6),f148)],5,f157⟩
private def d222 : Dual := (1,[(6,1),(8,1)])
private def d223 : Dual := (1,[(8,2)])
private def d224 : Dual := (1,[(8,1)])
private def v225 : List Dual := [d222,d223,d12,d224,d224,d10]
private def f226 : F := ⟨13,6,-4,0,0,0⟩
private def f227 : F := ⟨-17,-8,6,0,0,0⟩
private def p228 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,8),f219),((4,7),f220),((4,6),f106),((5,6),f226)],5,f227⟩
private def d229 : Dual := (1,[(1,1),(8,1)])
private def d230 : Dual := (1,[(0,1),(8,1)])
private def d231 : Dual := (1,[(1,2)])
private def v232 : List Dual := [d222,d223,d229,d230,d231,d10,d12]
private def t20 : Tree := (.cut f217 (.step p221 v225 (.endAt d47)) (.step p228 v232 (.endAt d47)))
private def r233 : List F := [f216,f215,f214,f213,f153,f167,f68,f211,f1,f0]
private def f234 : F := ⟨1,0,1,0,0,0⟩
private def r235 : List F := [f5,f0,f218,f219,f167,f167,f219,f220,f234,f1]
private theorem s20 : Safe r233 r235 r28 1 := checks_sound t20 (by decide +kernel)
private def f236 : F := ⟨-5,-4,3,0,0,0⟩
private def f237 : F := ⟨6,4,-3,0,0,0⟩
private def f238 : F := ⟨11,4,-3,0,0,0⟩
private def p239 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,8),f214),((3,7),f238),((4,7),f236),((4,6),f151),((5,6),f167)],6,f237⟩
private def d240 : Dual := (1,[(8,1),(10,1)])
private def d241 : Dual := (1,[(10,1)])
private def v242 : List Dual := [d240,d11,d18,d10,d241,d36,d12]
private def p243 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,8),f214),((3,7),f238),((4,7),f236),((4,6),f151),((5,6),f148)],5,f157⟩
private def v244 : List Dual := [d240,d11,d18,d10,d241,d241,d10]
private def f245 : F := ⟨11,8,-6,0,0,0⟩
private def p246 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,8),f214),((3,7),f238),((4,6),f167),((5,6),f167)],6,f245⟩
private def d247 : Dual := (1,[(7,1),(9,1)])
private def d248 : Dual := (5,[(0,9),(2,1)])
private def v249 : List Dual := [d247,d18,d52,d103,d103,d248,d10,d12]
private def f250 : F := ⟨5,4,-3,0,0,0⟩
private def p251 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,8),f214),((3,7),f220),((3,6),f250),((4,6),f167),((5,6),f167)],6,f237⟩
private def d252 : Dual := (3,[(0,2),(1,1)])
private def v253 : List Dual := [d222,d52,d12,d45,d45,d252]
private def t21 : Tree := (.cut f236 (.cut f157 (.cut f237 (.step p239 v242 (.endAt d47)) (.step p243 v244 (.endAt d47))) (.step p246 v249 (.endAt d47))) (.step p251 v253 (.endAt d47)))
private def f254 : F := ⟨10,4,-3,0,0,0⟩
private def r255 : List F := [f254,f215,f214,f213,f153,f167,f68,f211,f1,f0]
private theorem s21 : Safe r255 r235 r28 1 := checks_sound t21 (by decide +kernel)
private def r256 : List F := [f215,f214,f213,f153,f167,f68,f211,f1,f0]
private theorem s22 : Safe r256 r235 r28 1 := safeCut f216 s20 s21
private def f257 : F := ⟨3,-4,2,0,0,0⟩
private def f258 : F := ⟨2,-4,2,0,0,0⟩
private def f259 : F := ⟨14,4,-4,0,0,0⟩
private def f260 : F := ⟨-7,2,0,0,0,0⟩
private def p261 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,7),f219),((4,7),f257),((4,6),f260),((5,6),f167)],6,f259⟩
private def d262 : Dual := (1,[(9,2)])
private def d263 : Dual := (1,[(4,1),(9,1)])
private def v264 : List Dual := [d247,d262,d10,d263,d103,d12,d11,d18]
private def f265 : F := ⟨10,2,-2,0,0,0⟩
private def f266 : F := ⟨-14,-4,4,0,0,0⟩
private def p267 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,7),f219),((4,7),f257),((4,6),f260),((5,6),f265)],5,f266⟩
private def d268 : Dual := (1,[(3,1),(9,1)])
private def d269 : Dual := (1,[(1,1),(4,2)])
private def v270 : List Dual := [d247,d262,d10,d263,d268,d269,d11,d18]
private def p271 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,7),f219),((4,6),f167),((5,6),f167)],6,f245⟩
private def d272 : Dual := (3,[(0,5),(2,6),(8,2)])
private def v273 : List Dual := [d222,d223,d45,d45,d272,d10,d12,d18,d52]
private def f274 : F := ⟨-3,4,-2,0,0,0⟩
private def p275 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,7),f220),((3,6),f274),((4,6),f167),((5,6),f167)],6,f259⟩
private def d276 : Dual := (1,[(5,1),(7,1)])
private def d277 : Dual := (2,[(0,1),(1,4),(7,2)])
private def v278 : List Dual := [d276,d12,d11,d11,d277,d52,d10]
private def t23 : Tree := (.cut f257 (.cut f258 (.cut f259 (.step p261 v264 (.endAt d47)) (.step p267 v270 (.endAt d47))) (.step p271 v273 (.endAt d47))) (.step p275 v278 (.endAt d47)))
private def f279 : F := ⟨8,0,-1,0,0,0⟩
private def r280 : List F := [f279,f214,f213,f153,f167,f68,f211,f1,f0]
private theorem s23 : Safe r280 r235 r28 1 := checks_sound t23 (by decide +kernel)
private def r281 : List F := [f214,f213,f153,f167,f68,f211,f1,f0]
private theorem s24 : Safe r281 r235 r28 1 := safeCut f215 s22 s23
private def p282 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f0),((2,7),f279),((3,7),f219),((4,7),f236),((4,6),f151),((5,6),f167)],6,f237⟩
private def d283 : Dual := (1,[(7,2)])
private def v284 : List Dual := [d276,d224,d52,d283,d10,d36,d11,d12]
private def p285 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f0),((2,7),f279),((3,7),f219),((4,7),f236),((4,6),f151),((5,6),f148)],5,f157⟩
private def v286 : List Dual := [d276,d224,d52,d283,d10,d36,d36,d10]
private def p287 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f0),((2,7),f279),((3,7),f219),((4,6),f167),((5,6),f167)],6,f245⟩
private def d288 : Dual := (1,[(4,1),(6,1)])
private def d289 : Dual := (1,[(6,2)])
private def d290 : Dual := (2,[(0,3),(1,1),(6,2)])
private def d291 : Dual := (1,[(1,1),(2,2)])
private def v292 : List Dual := [d288,d36,d10,d289,d18,d18,d290,d291,d12]
private def t25 : Tree := (.cut f157 (.cut f237 (.step p282 v284 (.endAt d47)) (.step p285 v286 (.endAt d47))) (.step p287 v292 (.endAt d47)))
private def f293 : F := ⟨7,0,-1,0,0,0⟩
private def r294 : List F := [f293,f213,f153,f167,f68,f211,f1,f0]
private theorem s25 : Safe r294 r235 r28 1 := checks_sound t25 (by decide +kernel)
private def r295 : List F := [f213,f153,f167,f68,f211,f1,f0]
private theorem s26 : Safe r295 r235 r28 1 := safeCut f214 s24 s25
private def p296 : Plan := ⟨[((1,9),f0),((1,8),f41),((2,8),f148),((3,8),f5),((4,8),f153),((4,7),f151),((4,6),f34),((4,5),f34)],5,f1⟩
private def v297 : List Dual := [d45,d11,d12,d11,d45]
private def r298 : List F := [f16,f23,f148,f5,f8,f8,f34,f151,f204,f0]
private theorem s27 : Safe r295 r298 r28 2 := safeMove p296 v297 (by decide +kernel) s26
private def p299 : Plan := ⟨[((1,9),f0),((1,8),f41),((2,8),f148),((3,8),f5),((4,7),f151),((4,6),f34),((4,5),f159)],5,f158⟩
private def v300 : List Dual := [d45,d11,d11,d52,d11,d10,d12]
private def f301 : F := ⟨-3,2,-1,0,0,0⟩
private def f302 : F := ⟨-4,2,-1,0,0,0⟩
private def f303 : F := ⟨-8,-4,4,0,0,0⟩
private def p304 : Plan := ⟨[((0,9),f5),((1,9),f148),((1,8),f303),((2,8),f218),((3,8),f301),((3,7),f220),((3,6),f211),((4,6),f5),((5,6),f5)],6,f151⟩
private def d305 : Dual := (3,[(1,1),(6,2)])
private def v306 : List Dual := [d103,d192,d12,d305,d103]
private def p307 : Plan := ⟨[((0,9),f5),((1,9),f148),((1,8),f303),((2,8),f218),((3,7),f220),((3,6),f274),((4,6),f5),((5,6),f5)],6,f41⟩
private def d308 : Dual := (3,[(1,4),(6,2)])
private def v309 : List Dual := [d103,d192,d308,d10,d12]
private def f310 : F := ⟨0,-2,1,0,0,0⟩
private def f311 : F := ⟨3,-2,1,0,0,0⟩
private def f312 : F := ⟨1,4,-2,0,0,0⟩
private def p313 : Plan := ⟨[((0,9),f5),((1,9),f148),((1,8),f303),((2,8),f125),((2,7),f311),((3,7),f219),((4,6),f5),((5,6),f5)],6,f312⟩
private def v314 : List Dual := [d103,d192,d103,d10,d289,d289,d12,d103]
private def p315 : Plan := ⟨[((0,9),f5),((1,9),f148),((1,8),f303),((2,8),f125),((2,7),f311),((3,7),f158),((3,6),f211),((4,6),f5),((5,6),f5)],6,f151⟩
private def v316 : List Dual := [d103,d192,d103,d10,d103,d12,d103]
private def t28 : Tree := (.step p299 v300 (.cut f301 (.cut f302 (.step p304 v306 (.endAt d47)) (.step p307 v309 (.endAt d47))) (.cut f310 (.step p313 v314 (.endAt d47)) (.step p315 v316 (.endAt d47)))))
private def f317 : F := ⟨5,2,-2,0,0,0⟩
private def r318 : List F := [f317,f153,f167,f68,f211,f1,f0]
private theorem s28 : Safe r318 r298 r28 2 := checks_sound t28 (by decide +kernel)
private def r319 : List F := [f153,f167,f68,f211,f1,f0]
private theorem s29 : Safe r319 r298 r28 2 := safeCut f213 s27 s28
private def f320 : F := ⟨-1,2,-1,0,0,0⟩
private def p321 : Plan := ⟨[((1,9),f0),((1,8),f41),((2,8),f148),((3,7),f5),((4,7),f211),((4,6),f34),((4,5),f155)],5,f148⟩
private def v322 : List Dual := [d45,d11,d12,d52,d11,d52,d10]
private def f323 : F := ⟨-5,2,-1,0,0,0⟩
private def f324 : F := ⟨-6,-4,4,0,0,0⟩
private def p325 : Plan := ⟨[((0,9),f5),((1,9),f151),((1,8),f324),((2,8),f218),((3,8),f302),((3,7),f220),((3,6),f211),((4,6),f5),((5,6),f5)],6,f211⟩
private def d326 : Dual := (1,[(4,2)])
private def v327 : List Dual := [d103,d326,d12,d52,d103]
private def f328 : F := ⟨-4,4,-2,0,0,0⟩
private def p329 : Plan := ⟨[((0,9),f5),((1,9),f151),((1,8),f324),((2,8),f218),((3,7),f220),((3,6),f328),((4,6),f5),((5,6),f5)],6,f41⟩
private def d330 : Dual := (1,[(1,1),(2,1)])
private def v331 : List Dual := [d103,d326,d330,d10,d12]
private def f332 : F := ⟨4,-2,1,0,0,0⟩
private def p333 : Plan := ⟨[((0,9),f5),((1,9),f151),((1,8),f324),((2,8),f158),((2,7),f332),((3,7),f148),((3,6),f211),((4,6),f5),((5,6),f5)],6,f211⟩
private def v334 : List Dual := [d45,d162,d45,d12,d45,d10,d45]
private def p335 : Plan := ⟨[((1,9),f0),((1,8),f41),((2,8),f148),((3,7),f5),((4,6),f34),((4,5),f1)],5,f34⟩
private def v336 : List Dual := [d45,d11,d18,d11,d12,d52,d10]
private def p337 : Plan := ⟨[((0,9),f5),((1,9),f5),((1,8),f121),((2,8),f90),((2,7),f41),((3,7),f148),((4,6),f5),((5,6),f5)],6,f211⟩
private def d338 : Dual := (1,[(2,1),(3,1),(4,1)])
private def v339 : List Dual := [d338,d11,d11,d12,d11]
private def t30 : Tree := (.cut f320 (.step p321 v322 (.cut f302 (.cut f323 (.step p325 v327 (.endAt d47)) (.step p329 v331 (.endAt d47))) (.step p333 v334 (.endAt d47)))) (.step p335 v336 (.step p337 v339 (.endAt d47))))
private def r340 : List F := [f143,f167,f68,f211,f1,f0]
private theorem s30 : Safe r340 r298 r28 2 := checks_sound t30 (by decide +kernel)
private def r341 : List F := [f167,f68,f211,f1,f0]
private theorem s31 : Safe r341 r298 r28 2 := safeCut f153 s29 s30
private def f342 : F := ⟨-7,-2,3,0,0,0⟩
private def f343 : F := ⟨-8,-2,3,0,0,0⟩
private def f344 : F := ⟨-12,-4,5,0,0,0⟩
private def p345 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,8),f214),((3,7),f220),((3,6),f100),((4,6),f317),((5,6),f317)],6,f344⟩
private def v346 : List Dual := [d103,d18,d45,d36,d36,d12]
private def f347 : F := ⟨12,4,-5,0,0,0⟩
private def p348 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,8),f214),((3,7),f220),((3,6),f100),((4,6),f317),((5,6),f342)],5,f347⟩
private def v349 : List Dual := [d103,d18,d45,d36,d10,d12]
private def p350 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,8),f214),((3,7),f220),((3,6),f100),((4,6),f317)],5,f317⟩
private def v351 : List Dual := [d45,d52,d11,d103,d103,d10,d12]
private def d352 : Dual := (8,[(16,1),(22,1)])
private def f353 : F := ⟨7,2,-3,0,0,0⟩
private def p354 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,8),f214),((3,7),f220),((3,6),f100),((4,6),f1),((4,5),f353)],5,f1⟩
private def v355 : List Dual := [d11,d10,d18,d103,d12,d224]
private def t32 : Tree := (.cut f342 (.cut f343 (.cut f344 (.step p345 v346 (.endAt d47)) (.step p348 v349 (.endAt d47))) (.step p350 v351 (.endAt d352))) (.step p354 v355 (.endAt d47)))
private def r356 : List F := [f215,f214,f101,f100,f140,f68,f211,f1,f0]
private def r357 : List F := [f5,f0,f218,f121,f317,f317,f121,f220,f234,f1]
private theorem s32 : Safe r356 r357 r28 1 := checks_sound t32 (by decide +kernel)
private def f358 : F := ⟨1,-2,2,0,0,0⟩
private def f359 : F := ⟨0,-2,2,0,0,0⟩
private def f360 : F := ⟨-4,-4,4,0,0,0⟩
private def f361 : F := ⟨-12,0,2,0,0,0⟩
private def p362 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,7),f220),((3,6),f361),((4,6),f317),((5,6),f317)],6,f360⟩
private def v363 : List Dual := [d103,d161,d36,d36,d12,d11,d18]
private def f364 : F := ⟨4,4,-4,0,0,0⟩
private def p365 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,7),f220),((3,6),f361),((4,6),f317),((5,6),f358)],5,f364⟩
private def d366 : Dual := (3,[(0,2),(7,2)])
private def v367 : List Dual := [d103,d161,d36,d10,d366,d11,d18]
private def p368 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,7),f220),((3,6),f361),((4,6),f317)],5,f317⟩
private def v369 : List Dual := [d45,d192,d103,d103,d10,d12,d18,d52]
private def d370 : Dual := (7,[(16,1),(23,1)])
private def f371 : F := ⟨-1,2,-2,0,0,0⟩
private def p372 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f218),((3,7),f220),((3,6),f361),((4,6),f220),((4,5),f371)],5,f220⟩
private def v373 : List Dual := [d11,d146,d12,d52,d10]
private def t33 : Tree := (.cut f358 (.cut f359 (.cut f360 (.step p362 v363 (.endAt d47)) (.step p365 v367 (.endAt d47))) (.step p368 v369 (.endAt d370))) (.step p372 v373 (.endAt d47)))
private def r374 : List F := [f279,f214,f101,f100,f140,f68,f211,f1,f0]
private theorem s33 : Safe r374 r357 r28 1 := checks_sound t33 (by decide +kernel)
private def r375 : List F := [f214,f101,f100,f140,f68,f211,f1,f0]
private theorem s34 : Safe r375 r357 r28 1 := safeCut f215 s32 s33
private def p376 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f0),((2,7),f279),((3,7),f1),((3,6),f100),((4,6),f317),((5,6),f317)],6,f344⟩
private def d377 : Dual := (1,[(9,1)])
private def v378 : List Dual := [d45,d377,d18,d36,d11,d103,d103,d12]
private def p379 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f0),((2,7),f279),((3,7),f1),((3,6),f100),((4,6),f317),((5,6),f342)],5,f347⟩
private def d380 : Dual := (2,[(0,1),(3,1),(6,2)])
private def v381 : List Dual := [d45,d377,d18,d36,d11,d103,d10,d380]
private def p382 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f0),((2,7),f279),((3,7),f1),((3,6),f100),((4,6),f317)],5,f317⟩
private def v383 : List Dual := [d11,d224,d52,d103,d18,d45,d45,d10,d12]
private def d384 : Dual := (4,[(16,1),(23,1)])
private def p385 : Plan := ⟨[((0,9),f5),((1,9),f68),((1,8),f34),((2,8),f0),((2,7),f279),((3,7),f1),((3,6),f100),((4,6),f1),((4,5),f353)],5,f1⟩
private def v386 : List Dual := [d18,d36,d10,d45,d52,d45,d12,d36]
private def t35 : Tree := (.cut f342 (.cut f343 (.cut f344 (.step p376 v378 (.endAt d47)) (.step p379 v381 (.endAt d47))) (.step p382 v383 (.endAt d384))) (.step p385 v386 (.endAt d47)))
private def r387 : List F := [f293,f101,f100,f140,f68,f211,f1,f0]
private theorem s35 : Safe r387 r357 r28 1 := checks_sound t35 (by decide +kernel)
private def r388 : List F := [f101,f100,f140,f68,f211,f1,f0]
private theorem s36 : Safe r388 r357 r28 1 := safeCut f214 s34 s35
private def p389 : Plan := ⟨[((1,9),f0),((1,8),f41),((2,8),f1),((2,7),f143),((3,7),f5),((4,7),f100),((4,6),f34),((4,5),f34)],5,f1⟩
private def v390 : List Dual := [d45,d18,d52,d12,d45]
private theorem s37 : Safe r388 r298 r28 2 := safeMove p389 v390 (by decide +kernel) s36
private def p391 : Plan := ⟨[((1,9),f0),((1,8),f41),((2,8),f1),((2,7),f143),((3,7),f5),((4,6),f34),((4,5),f1)],5,f34⟩
private def v392 : List Dual := [d45,d18,d52,d18,d10,d12]
private def p393 : Plan := ⟨[((0,9),f5),((1,9),f5),((1,8),f121),((2,8),f90),((2,7),f41),((3,7),f1),((4,6),f317)],5,f317⟩
private def d394 : Dual := (1,[(2,1),(4,1)])
private def v395 : List Dual := [d394,d11,d18,d18,d12,d123,d10,d52]
private def d396 : Dual := (3,[(12,1)])
private def p397 : Plan := ⟨[((0,9),f5),((1,9),f5),((1,8),f121),((2,8),f90),((2,7),f41),((3,7),f1),((4,6),f1),((4,5),f353)],5,f1⟩
private def v398 : List Dual := [d394,d11,d11,d12,d103,d10,d52]
private def t38 : Tree := (.step p391 v392 (.cut f342 (.step p393 v395 (.endAt d396)) (.step p397 v398 (.endAt d47))))
private def f399 : F := ⟨4,0,-1,0,0,0⟩
private def r400 : List F := [f399,f100,f140,f68,f211,f1,f0]
private theorem s38 : Safe r400 r298 r28 2 := checks_sound t38 (by decide +kernel)
private def r401 : List F := [f100,f140,f68,f211,f1,f0]
private theorem s39 : Safe r401 r298 r28 2 := safeCut f101 s37 s38
private def p402 : Plan := ⟨[((1,9),f0),((1,8),f41),((2,8),f1),((2,7),f143),((3,6),f5),((4,6),f5),((4,5),f0)],5,f5⟩
private def v403 : List Dual := [d11,d52,d10,d11,d52,d12]
private def p404 : Plan := ⟨[((0,9),f5),((1,8),f129),((2,8),f34),((2,7),f41),((3,7),f5),((3,6),f1),((4,6),f143)],5,f143⟩
private def d405 : Dual := (1,[(3,1),(5,1)])
private def v406 : List Dual := [d405,d18,d52,d52,d12,d52]
private def d407 : Dual := (2,[(16,1)])
private def p408 : Plan := ⟨[((0,9),f5),((1,8),f129),((2,8),f34),((2,7),f41),((3,7),f5),((3,6),f1),((4,6),f5),((4,5),f140)],5,f5⟩
private def v409 : List Dual := [d405,d18,d12]
private def t40 : Tree := (.step p402 v403 (.cut f159 (.step p404 v406 (.endAt d407)) (.step p408 v409 (.endAt d47))))
private def r410 : List F := [f14,f140,f68,f211,f1,f0]
private theorem s40 : Safe r410 r298 r28 2 := checks_sound t40 (by decide +kernel)
private def r411 : List F := [f140,f68,f211,f1,f0]
private theorem s41 : Safe r411 r298 r28 2 := safeCut f100 s39 s40
private def r412 : List F := [f68,f211,f1,f0]
private theorem s42 : Safe r412 r298 r28 2 := safeCut f167 s31 s41
private def p413 : Plan := ⟨[((0,9),f5),((1,9),f204),((1,8),f151),((4,8),f8),((5,8),f34)],5,f1⟩
private def v414 : List Dual := [d10,d18,d52]
private theorem s43 : Safe r412 r24 r28 3 := safeMove p413 v414 (by decide +kernel) s42
private def r415 : List F := [f211,f1,f0]
private theorem s44 : Safe r415 r24 r28 3 := safeCut f4 s19 s43
private def r416 : List F := [f1,f0]
private theorem s45 : Safe r416 r24 r28 3 := safeCut f2 s18 s44
private def p417 : Plan := ⟨[((0,9),f5),((4,9),f0),((4,8),f5),((4,5),f6)],5,f204⟩
private def v418 : List Dual := [d12]
private def f419 : F := ⟨3,2,1,0,0,0⟩
private def f420 : F := ⟨5,2,1,0,0,0⟩
private def r421 : List F := [f5,f16,f16,f16,f419,f420,f16,f16,f5,f8]
private theorem s46 : Safe r416 r421 r28 4 := safeMove p417 v418 (by decide +kernel) s45
private def f422 : F := ⟨2,2,1,0,0,0⟩
private def p423 : Plan := ⟨[((0,9),f5),((4,8),f5),((4,5),f422)],5,f90⟩
private def v424 : List Dual := [d10,d12]
private def f425 : F := ⟨1,-2,-1,0,0,0⟩
private def f426 : F := ⟨0,2,1,0,0,0⟩
private def p427 : Plan := ⟨[((0,9),f5),((1,9),f422),((4,8),f5),((5,8),f5)],8,f426⟩
private def v428 : List Dual := [d12,d52]
private def p429 : Plan := ⟨[((1,9),f15),((1,8),f34),((2,8),f5),((4,6),f5)],5,f5⟩
private def v430 : List Dual := [d52,d12]
private def p431 : Plan := ⟨[((1,9),f5),((1,8),f426),((2,8),f5),((2,7),f34),((3,7),f5)],6,f5⟩
private def v432 : List Dual := [d52]
private def d433 : Dual := (2,[(14,1),(22,1)])
private def f434 : F := ⟨-1,2,1,0,0,0⟩
private def p435 : Plan := ⟨[((0,9),f5),((1,9),f90),((1,8),f434),((4,8),f5),((5,8),f5)],8,f5⟩
private def p436 : Plan := ⟨[((1,9),f34),((1,8),f34),((2,8),f5),((2,7),f434),((4,6),f5)],5,f5⟩
private def f437 : F := ⟨2,-2,-1,0,0,0⟩
private def p438 : Plan := ⟨[((1,9),f5),((1,8),f5),((2,8),f5),((2,7),f34),((3,7),f5),((4,6),f434)],5,f434⟩
private def v439 : List Dual := [d10,d18,d12,d10]
private def f440 : F := ⟨-2,2,1,0,0,0⟩
private def p441 : Plan := ⟨[((1,9),f5),((1,8),f5),((2,8),f5),((2,7),f34),((3,7),f5),((4,6),f5),((4,5),f440)],5,f5⟩
private def d442 : Dual := (1,[(12,1)])
private def t47 : Tree := (.step p423 v424 (.cut f425 (.step p427 v428 (.step p429 v430 (.step p431 v432 (.endAt d433)))) (.step p435 v418 (.step p436 v418 (.cut f437 (.step p438 v439 (.endAt d52)) (.step p441 v418 (.endAt d442)))))))
private def f443 : F := ⟨1,0,-1,0,0,0⟩
private def r444 : List F := [f443,f0]
private theorem s47 : Safe r444 r421 r28 4 := checks_sound t47 (by decide +kernel)
private def r445 : List F := [f0]
private theorem s48 : Safe r445 r421 r28 4 := safeCut f1 s46 s47
private def p446 : Plan := ⟨[((0,8),f5),((4,5),f419)],5,f34⟩
private def p447 : Plan := ⟨[((0,9),f5),((1,9),f5),((1,8),f15),((2,8),f5)],8,f34⟩
private def v448 : List Dual := []
private def f449 : F := ⟨0,-2,-1,0,0,0⟩
private def p450 : Plan := ⟨[((1,9),f34),((2,9),f15),((3,8),f5),((5,7),f5)],7,f426⟩
private def p451 : Plan := ⟨[((1,8),f34),((2,7),f422),((4,5),f5)],5,f16⟩
private def p452 : Plan := ⟨[((1,9),f34),((2,9),f5),((2,8),f426),((3,7),f5),((5,7),f5)],7,f434⟩
private def v453 : List Dual := [d10,d10,d12,d10]
private def p454 : Plan := ⟨[((1,8),f34),((2,7),f34),((3,6),f426),((4,5),f5)],5,f16⟩
private def v455 : List Dual := [d10,d10,d12]
private def p456 : Plan := ⟨[((1,9),f34),((2,9),f5),((2,8),f5),((2,7),f434),((3,7),f5),((5,7),f5)],7,f16⟩
private def p457 : Plan := ⟨[((1,8),f34),((2,7),f34),((3,6),f5),((4,5),f426)],5,f16⟩
private def d458 : Dual := (1,[(14,1)])
private def t49 : Tree := (.step p446 v418 (.step p447 v448 (.cut f449 (.step p450 v418 (.step p451 v418 (.endAt d52))) (.cut f425 (.step p452 v453 (.step p454 v455 (.endAt d52))) (.step p456 v418 (.step p457 v80 (.endAt d458)))))))
private def f459 : F := ⟨0,0,-1,0,0,0⟩
private def r460 : List F := [f459]
private theorem s49 : Safe r460 r421 r28 4 := checks_sound t49 (by decide +kernel)
private def r461 : List F := []
theorem closed : Safe r461 r421 r28 4 := safeCut f0 s48 s49
end FiveCert.Chamber.Replay.Gap15Run16

namespace FiveCert.Chamber.Replay.Gap15Run17
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨1,0,0,0,0,0⟩
private def f1 : F := ⟨3,1,2,0,0,0⟩
private def f2 : F := ⟨2,0,0,0,0,0⟩
private def p3 : Plan := ⟨[((0,8),f0),((4,5),f1)],5,f2⟩
private def d4 : Dual := (1,[(0,1)])
private def v5 : List Dual := [d4,d4,d4]
private def f6 : F := ⟨1,1,2,0,0,0⟩
private def p7 : Plan := ⟨[((0,9),f0),((1,9),f0),((1,8),f6),((2,8),f0)],8,f2⟩
private def v8 : List Dual := []
private def f9 : F := ⟨0,-1,-2,0,0,0⟩
private def f10 : F := ⟨0,1,2,0,0,0⟩
private def p11 : Plan := ⟨[((1,9),f2),((2,9),f6),((3,8),f0),((5,7),f0)],7,f10⟩
private def v12 : List Dual := [d4]
private def f13 : F := ⟨2,1,2,0,0,0⟩
private def f14 : F := ⟨0,0,0,0,0,0⟩
private def p15 : Plan := ⟨[((1,8),f2),((2,7),f13),((4,5),f0)],5,f14⟩
private def d16 : Dual := (1,[(2,1)])
private def f17 : F := ⟨1,-1,-2,0,0,0⟩
private def f18 : F := ⟨-1,1,2,0,0,0⟩
private def p19 : Plan := ⟨[((1,9),f2),((2,9),f0),((2,8),f10),((3,7),f0),((5,7),f0)],7,f18⟩
private def d20 : Dual := (1,[(1,1)])
private def v21 : List Dual := [d20,d20,d4,d20]
private def p22 : Plan := ⟨[((1,8),f2),((2,7),f2),((3,6),f10),((4,5),f0)],5,f14⟩
private def v23 : List Dual := [d20,d20,d4]
private def p24 : Plan := ⟨[((1,9),f2),((2,9),f0),((2,8),f0),((2,7),f18),((3,7),f0),((5,7),f0)],7,f14⟩
private def p25 : Plan := ⟨[((1,8),f2),((2,7),f2),((3,6),f0),((4,5),f10)],5,f14⟩
private def v26 : List Dual := [d20]
private def d27 : Dual := (1,[(14,1)])
private def t0 : Tree := (.step p3 v5 (.step p7 v8 (.cut f9 (.step p11 v12 (.step p15 v12 (.endAt d16))) (.cut f17 (.step p19 v21 (.step p22 v23 (.endAt d16))) (.step p24 v12 (.step p25 v26 (.endAt d27)))))))
private def f28 : F := ⟨0,-1,0,0,0,0⟩
private def r29 : List F := [f28]
private def f30 : F := ⟨0,1,0,0,0,0⟩
private def f31 : F := ⟨5,1,2,0,0,0⟩
private def f32 : F := ⟨1,1,0,0,0,0⟩
private def r33 : List F := [f0,f30,f14,f14,f1,f31,f14,f14,f32,f28]
private def f34 : F := ⟨4,1,1,0,0,0⟩
private def f35 : F := ⟨1,1,1,0,0,0⟩
private def f36 : F := ⟨4,1,2,0,0,0⟩
private def r37 : List F := [f14,f14,f14,f14,f34,f35,f0,f14,f14,f36]
theorem closed : Safe r29 r33 r37 4 := checks_sound t0 (by decide +kernel)
end FiveCert.Chamber.Replay.Gap15Run17

namespace FiveCert.Chamber.Replay.Gap15Run18
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,0,1,0,0,0⟩
private def f1 : F := ⟨-2,0,1,0,0,0⟩
private def f2 : F := ⟨2,0,-1,0,0,0⟩
private def f3 : F := ⟨1,0,0,0,0,0⟩
private def f4 : F := ⟨3,1,0,0,0,0⟩
private def f5 : F := ⟨-1,-1,1,0,0,0⟩
private def f6 : F := ⟨1,1,0,0,0,0⟩
private def f7 : F := ⟨0,0,1,0,0,0⟩
private def p8 : Plan := ⟨[((0,9),f3),((1,9),f4),((4,9),f5),((4,8),f6),((5,8),f7)],8,f2⟩
private def d9 : Dual := (1,[(1,1),(3,1)])
private def d10 : Dual := (1,[(2,1)])
private def d11 : Dual := (1,[(0,1)])
private def v12 : List Dual := [d9,d10,d11]
private def f13 : F := ⟨3,0,-1,0,0,0⟩
private def f14 : F := ⟨1,1,1,0,0,0⟩
private def f15 : F := ⟨0,0,0,0,0,0⟩
private def p16 : Plan := ⟨[((1,9),f13),((1,8),f14),((2,6),f3),((3,6),f0),((4,5),f7)],5,f15⟩
private def d17 : Dual := (1,[(1,1)])
private def v18 : List Dual := [d11,d17,d10,d11,d17]
private def p19 : Plan := ⟨[((0,8),f3),((1,8),f3),((2,8),f3),((2,7),f14),((3,6),f0),((4,5),f3)],5,f15⟩
private def v20 : List Dual := [d17]
private def d21 : Dual := (1,[(4,1)])
private def t0 : Tree := (.step p8 v12 (.step p16 v18 (.step p19 v20 (.endAt d21))))
private def f22 : F := ⟨0,-1,0,0,0,0⟩
private def r23 : List F := [f2,f1,f0,f22]
private def f24 : F := ⟨3,0,1,0,0,0⟩
private def r25 : List F := [f3,f4,f15,f15,f7,f7,f15,f15,f4,f24]
private def f26 : F := ⟨4,1,1,0,0,0⟩
private def f27 : F := ⟨4,2,1,0,0,0⟩
private def r28 : List F := [f15,f15,f15,f15,f26,f14,f3,f15,f15,f27]
private theorem s0 : Safe r23 r25 r28 3 := checks_sound t0 (by decide +kernel)
private def f29 : F := ⟨-5,-1,1,0,0,0⟩
private def f30 : F := ⟨-6,-1,1,0,0,0⟩
private def f31 : F := ⟨-7,-1,1,0,0,0⟩
private def f32 : F := ⟨-8,-1,1,0,0,0⟩
private def f33 : F := ⟨4,1,0,0,0,0⟩
private def f34 : F := ⟨2,0,0,0,0,0⟩
private def p35 : Plan := ⟨[((1,9),f33),((2,9),f3),((3,9),f3),((4,9),f31),((4,8),f4),((4,6),f34),((4,5),f34)],5,f1⟩
private def d36 : Dual := (1,[(5,1)])
private def v37 : List Dual := [d11,d36]
private def f38 : F := ⟨-11,-1,1,0,0,0⟩
private def f39 : F := ⟨-12,-1,1,0,0,0⟩
private def f40 : F := ⟨-13,-1,1,0,0,0⟩
private def f41 : F := ⟨4,0,0,0,0,0⟩
private def f42 : F := ⟨6,1,0,0,0,0⟩
private def f43 : F := ⟨-6,0,1,0,0,0⟩
private def p44 : Plan := ⟨[((0,9),f3),((1,9),f33),((2,9),f41),((3,9),f3),((4,9),f39),((4,8),f42),((4,7),f34),((5,7),f3),((5,6),f3)],5,f43⟩
private def d45 : Dual := (1,[(18,1)])
private def f46 : F := ⟨-10,-1,1,0,0,0⟩
private def f47 : F := ⟨13,1,-1,0,0,0⟩
private def f48 : F := ⟨-18,-1,2,0,0,0⟩
private def p49 : Plan := ⟨[((0,9),f3),((1,9),f33),((2,9),f41),((3,9),f3),((4,8),f42),((4,7),f46),((5,7),f47),((5,6),f3)],5,f48⟩
private def d50 : Dual := (3,[(2,2),(3,4)])
private def v51 : List Dual := [d10,d11,d50,d17,d11]
private def f52 : F := ⟨5,1,0,0,0,0⟩
private def f53 : F := ⟨-9,-1,1,0,0,0⟩
private def f54 : F := ⟨12,1,-1,0,0,0⟩
private def f55 : F := ⟨-17,-1,2,0,0,0⟩
private def p56 : Plan := ⟨[((0,9),f3),((1,9),f33),((2,9),f41),((3,8),f3),((4,8),f52),((4,7),f53),((5,7),f54),((5,6),f3)],5,f55⟩
private def d57 : Dual := (3,[(1,2),(2,1)])
private def d58 : Dual := (3,[(1,1),(2,5)])
private def v59 : List Dual := [d57,d11,d58,d17,d11]
private def f60 : F := ⟨11,1,-1,0,0,0⟩
private def p61 : Plan := ⟨[((0,9),f3),((1,9),f33),((2,9),f31),((2,8),f60),((3,8),f3),((4,8),f43),((4,7),f34),((5,7),f3),((5,6),f3)],5,f43⟩
private def d62 : Dual := (1,[(3,1)])
private def v63 : List Dual := [d17,d11,d10,d62]
private def p64 : Plan := ⟨[((1,9),f33),((2,9),f3),((3,9),f3),((4,8),f4),((4,6),f34),((4,5),f29)],5,f52⟩
private def v65 : List Dual := [d10,d17,d11]
private def f66 : F := ⟨-3,0,1,0,0,0⟩
private def f67 : F := ⟨9,1,-1,0,0,0⟩
private def f68 : F := ⟨8,2,-1,0,0,0⟩
private def p69 : Plan := ⟨[((0,9),f3),((1,9),f66),((2,8),f41),((3,8),f3),((4,8),f43),((4,7),f67),((5,7),f30),((5,6),f3)],5,f68⟩
private def d70 : Dual := (2,[(3,1),(4,1)])
private def v71 : List Dual := [d70,d17,d11,d17,d11,d11,d17]
private def t1 : Tree := (.cut f32 (.step p35 v37 (.cut f38 (.cut f39 (.cut f40 (.step p44 v37 (.endAt d45)) (.step p49 v51 (.endAt d45))) (.step p56 v59 (.endAt d45))) (.step p61 v63 (.endAt d45)))) (.step p64 v65 (.step p69 v71 (.endAt d45))))
private def r72 : List F := [f31,f30,f29,f66,f1,f0,f22]
private def r73 : List F := [f15,f33,f3,f3,f7,f7,f34,f15,f4,f0]
private theorem s1 : Safe r72 r73 r28 2 := checks_sound t1 (by decide +kernel)
private def f74 : F := ⟨2,1,0,0,0,0⟩
private def f75 : F := ⟨-4,-1,1,0,0,0⟩
private def p76 : Plan := ⟨[((1,9),f33),((2,9),f3),((3,8),f3),((4,8),f74),((4,6),f34),((4,5),f75)],5,f33⟩
private def p77 : Plan := ⟨[((0,9),f3),((1,9),f4),((1,8),f29),((2,8),f41),((4,8),f6),((4,7),f34),((5,7),f3)],5,f74⟩
private def d78 : Dual := (5,[(16,1)])
private def t2 : Tree := (.step p76 v65 (.step p77 v20 (.endAt d78)))
private def f79 : F := ⟨6,1,-1,0,0,0⟩
private def r80 : List F := [f79,f30,f29,f66,f1,f0,f22]
private theorem s2 : Safe r80 r73 r28 2 := checks_sound t2 (by decide +kernel)
private def r81 : List F := [f30,f29,f66,f1,f0,f22]
private theorem s3 : Safe r81 r73 r28 2 := safeCut f31 s1 s2
private def f82 : F := ⟨-3,-1,1,0,0,0⟩
private def p83 : Plan := ⟨[((1,9),f33),((2,8),f3),((3,8),f3),((4,8),f6),((4,6),f34),((4,5),f82)],5,f4⟩
private def d84 : Dual := (2,[(1,1),(2,1),(5,1)])
private def v85 : List Dual := [d84,d17,d11]
private def f86 : F := ⟨3,0,0,0,0,0⟩
private def p87 : Plan := ⟨[((0,9),f3),((1,9),f74),((1,8),f82),((2,8),f86),((3,8),f3),((4,7),f74),((5,6),f3)],5,f6⟩
private def v88 : List Dual := [d84,d36,d36]
private def t4 : Tree := (.step p83 v85 (.step p87 v88 (.endAt d45)))
private def f89 : F := ⟨5,1,-1,0,0,0⟩
private def r90 : List F := [f89,f29,f66,f1,f0,f22]
private theorem s4 : Safe r90 r73 r28 2 := checks_sound t4 (by decide +kernel)
private def r91 : List F := [f29,f66,f1,f0,f22]
private theorem s5 : Safe r91 r73 r28 2 := safeCut f30 s3 s4
private def f92 : F := ⟨-4,0,1,0,0,0⟩
private def p93 : Plan := ⟨[((1,9),f0),((1,8),f89),((2,8),f3),((3,8),f3),((4,6),f34),((4,5),f1)],5,f34⟩
private def d94 : Dual := (1,[(1,1),(5,1)])
private def v95 : List Dual := [d62,d17,d10,d11,d94]
private def f96 : F := ⟨-6,0,2,0,0,0⟩
private def p97 : Plan := ⟨[((0,9),f3),((1,9),f3),((1,8),f96),((2,8),f86),((2,7),f89),((3,7),f3),((4,7),f3),((5,6),f3)],6,f15⟩
private def d98 : Dual := (1,[(0,1),(2,1)])
private def v99 : List Dual := [d98,d17]
private def p100 : Plan := ⟨[((1,9),f0),((1,8),f89),((2,8),f3),((3,6),f3),((4,6),f3),((4,5),f0)],5,f3⟩
private def v101 : List Dual := [d62,d17,d62,d10,d11]
private def f102 : F := ⟨-4,0,2,0,0,0⟩
private def p103 : Plan := ⟨[((0,9),f3),((1,8),f102),((2,8),f34),((2,7),f89),((3,7),f3),((3,6),f3)],6,f3⟩
private def d104 : Dual := (1,[(2,1),(3,1)])
private def v105 : List Dual := [d104,d17]
private def d106 : Dual := (1,[(16,1)])
private def t6 : Tree := (.cut f92 (.step p93 v95 (.step p97 v99 (.endAt d45))) (.step p100 v101 (.step p103 v105 (.endAt d106))))
private def f107 : F := ⟨4,1,-1,0,0,0⟩
private def r108 : List F := [f107,f66,f1,f0,f22]
private theorem s6 : Safe r108 r73 r28 2 := checks_sound t6 (by decide +kernel)
private def r109 : List F := [f66,f1,f0,f22]
private theorem s7 : Safe r109 r73 r28 2 := safeCut f29 s5 s6
private def p110 : Plan := ⟨[((0,9),f3),((1,9),f4),((4,9),f5),((4,8),f6),((5,8),f34)],5,f1⟩
private def v111 : List Dual := [d9,d17]
private theorem s8 : Safe r109 r25 r28 3 := safeMove p110 v111 (by decide +kernel) s7
private def r112 : List F := [f1,f0,f22]
private theorem s9 : Safe r112 r25 r28 3 := safeCut f2 s0 s8
private def f113 : F := ⟨2,0,1,0,0,0⟩
private def p114 : Plan := ⟨[((0,9),f3),((4,9),f0),((4,8),f3),((4,5),f4)],5,f113⟩
private def v115 : List Dual := [d11,d10,d10]
private def f116 : F := ⟨0,1,0,0,0,0⟩
private def f117 : F := ⟨3,1,1,0,0,0⟩
private def f118 : F := ⟨5,1,1,0,0,0⟩
private def r119 : List F := [f3,f15,f15,f116,f117,f118,f116,f15,f3,f7]
private theorem s10 : Safe r112 r119 r28 4 := safeMove p114 v115 (by decide +kernel) s9
private def f120 : F := ⟨2,1,1,0,0,0⟩
private def p121 : Plan := ⟨[((0,9),f3),((4,8),f3),((4,5),f120)],5,f86⟩
private def v122 : List Dual := [d10,d10,d17,d11]
private def f123 : F := ⟨0,1,1,0,0,0⟩
private def p124 : Plan := ⟨[((0,9),f3),((1,9),f120),((4,8),f3),((5,8),f3)],8,f123⟩
private def p125 : Plan := ⟨[((1,9),f14),((1,8),f34),((2,8),f3),((4,6),f3)],5,f3⟩
private def v126 : List Dual := [d17,d98]
private def p127 : Plan := ⟨[((1,9),f3),((1,8),f123),((2,8),f3),((2,7),f34),((3,7),f3)],6,f3⟩
private def d128 : Dual := (2,[(14,1),(21,1)])
private def t11 : Tree := (.step p121 v122 (.step p124 v99 (.step p125 v126 (.step p127 v20 (.endAt d128)))))
private def f129 : F := ⟨1,0,-1,0,0,0⟩
private def r130 : List F := [f129,f0,f22]
private theorem s11 : Safe r130 r119 r28 4 := checks_sound t11 (by decide +kernel)
private def r131 : List F := [f0,f22]
private theorem s12 : Safe r131 r119 r28 4 := safeCut f1 s10 s11
private def p132 : Plan := ⟨[((0,8),f3),((4,5),f117)],5,f34⟩
private def v133 : List Dual := [d17,d17,d11]
private def p134 : Plan := ⟨[((0,9),f3),((1,9),f3),((1,8),f14),((2,8),f3)],8,f34⟩
private def v135 : List Dual := []
private def p136 : Plan := ⟨[((1,9),f34),((2,9),f14),((3,8),f3),((5,7),f3)],7,f123⟩
private def d137 : Dual := (1,[(0,1),(1,1)])
private def v138 : List Dual := [d137]
private def p139 : Plan := ⟨[((1,8),f34),((2,7),f120),((4,5),f3)],5,f15⟩
private def t13 : Tree := (.step p132 v133 (.step p134 v135 (.step p136 v138 (.step p139 v138 (.endAt d10)))))
private def f140 : F := ⟨0,0,-1,0,0,0⟩
private def r141 : List F := [f140,f22]
private theorem s13 : Safe r141 r119 r28 4 := checks_sound t13 (by decide +kernel)
private def r142 : List F := [f22]
theorem closed : Safe r142 r119 r28 4 := safeCut f0 s12 s13
end FiveCert.Chamber.Replay.Gap15Run18

namespace FiveCert.Chamber.Replay.Gap15Run19
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨1,0,0,0,0,0⟩
private def f1 : F := ⟨3,1,1,0,0,0⟩
private def f2 : F := ⟨2,0,0,0,0,0⟩
private def p3 : Plan := ⟨[((0,8),f0),((4,5),f1)],5,f2⟩
private def d4 : Dual := (1,[(0,1)])
private def d5 : Dual := (1,[(1,1)])
private def v6 : List Dual := [d4,d5,d5,d4,d4]
private def f7 : F := ⟨1,1,1,0,0,0⟩
private def p8 : Plan := ⟨[((0,9),f0),((1,9),f0),((1,8),f7),((2,8),f0)],8,f2⟩
private def v9 : List Dual := []
private def f10 : F := ⟨0,1,1,0,0,0⟩
private def p11 : Plan := ⟨[((1,9),f2),((2,9),f7),((3,8),f0),((5,7),f0)],7,f10⟩
private def d12 : Dual := (1,[(0,1),(1,1)])
private def v13 : List Dual := [d12]
private def f14 : F := ⟨2,1,1,0,0,0⟩
private def f15 : F := ⟨0,0,0,0,0,0⟩
private def p16 : Plan := ⟨[((1,8),f2),((2,7),f14),((4,5),f0)],5,f15⟩
private def d17 : Dual := (1,[(2,1)])
private def t0 : Tree := (.step p3 v6 (.step p8 v9 (.step p11 v13 (.step p16 v13 (.endAt d17)))))
private def f18 : F := ⟨0,-1,0,0,0,0⟩
private def f19 : F := ⟨0,0,-1,0,0,0⟩
private def r20 : List F := [f18,f19]
private def f21 : F := ⟨0,1,0,0,0,0⟩
private def f22 : F := ⟨0,0,1,0,0,0⟩
private def f23 : F := ⟨5,1,1,0,0,0⟩
private def f24 : F := ⟨1,1,0,0,0,0⟩
private def r25 : List F := [f0,f21,f15,f22,f1,f23,f22,f15,f24,f18]
private def f26 : F := ⟨4,1,1,0,0,0⟩
private def f27 : F := ⟨4,1,2,0,0,0⟩
private def r28 : List F := [f15,f15,f15,f15,f26,f7,f0,f15,f15,f27]
theorem closed : Safe r20 r25 r28 4 := checks_sound t0 (by decide +kernel)
end FiveCert.Chamber.Replay.Gap15Run19

namespace FiveCert.Chamber.Replay.Gap15Run20
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,0,1,0,0,0⟩
private def f1 : F := ⟨-2,0,1,0,0,0⟩
private def f2 : F := ⟨2,0,-1,0,0,0⟩
private def f3 : F := ⟨1,0,0,0,0,0⟩
private def f4 : F := ⟨3,2,0,0,0,0⟩
private def f5 : F := ⟨-1,-2,1,0,0,0⟩
private def f6 : F := ⟨1,2,0,0,0,0⟩
private def f7 : F := ⟨0,0,1,0,0,0⟩
private def p8 : Plan := ⟨[((0,9),f3),((1,9),f4),((4,9),f5),((4,8),f6),((5,8),f7)],8,f2⟩
private def d9 : Dual := (1,[(1,1),(3,2)])
private def d10 : Dual := (1,[(2,1)])
private def d11 : Dual := (1,[(0,1)])
private def v12 : List Dual := [d9,d10,d11]
private def f13 : F := ⟨3,0,-1,0,0,0⟩
private def f14 : F := ⟨1,2,1,0,0,0⟩
private def f15 : F := ⟨0,0,0,0,0,0⟩
private def p16 : Plan := ⟨[((1,9),f13),((1,8),f14),((2,6),f3),((3,6),f0),((4,5),f7)],5,f15⟩
private def d17 : Dual := (1,[(1,1)])
private def v18 : List Dual := [d11,d17,d10,d11,d17]
private def p19 : Plan := ⟨[((0,8),f3),((1,8),f3),((2,8),f3),((2,7),f14),((3,6),f0),((4,5),f3)],5,f15⟩
private def v20 : List Dual := [d17]
private def d21 : Dual := (1,[(4,1)])
private def t0 : Tree := (.step p8 v12 (.step p16 v18 (.step p19 v20 (.endAt d21))))
private def f22 : F := ⟨0,-1,0,0,0,0⟩
private def r23 : List F := [f2,f1,f0,f22]
private def f24 : F := ⟨3,0,1,0,0,0⟩
private def r25 : List F := [f3,f4,f15,f15,f7,f7,f15,f15,f4,f24]
private def f26 : F := ⟨4,1,1,0,0,0⟩
private def f27 : F := ⟨1,1,1,0,0,0⟩
private def f28 : F := ⟨4,2,1,0,0,0⟩
private def r29 : List F := [f15,f15,f15,f15,f26,f27,f3,f15,f15,f28]
private theorem s0 : Safe r23 r25 r29 3 := checks_sound t0 (by decide +kernel)
private def f30 : F := ⟨-5,-2,1,0,0,0⟩
private def f31 : F := ⟨-6,-2,1,0,0,0⟩
private def f32 : F := ⟨-7,-2,1,0,0,0⟩
private def f33 : F := ⟨-8,-2,1,0,0,0⟩
private def f34 : F := ⟨4,2,0,0,0,0⟩
private def f35 : F := ⟨2,0,0,0,0,0⟩
private def p36 : Plan := ⟨[((1,9),f34),((2,9),f3),((3,9),f3),((4,9),f32),((4,8),f4),((4,6),f35),((4,5),f35)],5,f1⟩
private def d37 : Dual := (1,[(5,1)])
private def v38 : List Dual := [d11,d37]
private def f39 : F := ⟨-11,-2,1,0,0,0⟩
private def f40 : F := ⟨-12,-2,1,0,0,0⟩
private def f41 : F := ⟨-13,-2,1,0,0,0⟩
private def f42 : F := ⟨4,0,0,0,0,0⟩
private def f43 : F := ⟨6,2,0,0,0,0⟩
private def f44 : F := ⟨-6,0,1,0,0,0⟩
private def p45 : Plan := ⟨[((0,9),f3),((1,9),f34),((2,9),f42),((3,9),f3),((4,9),f40),((4,8),f43),((4,7),f35),((5,7),f3),((5,6),f3)],5,f44⟩
private def d46 : Dual := (1,[(18,1)])
private def f47 : F := ⟨-10,-2,1,0,0,0⟩
private def f48 : F := ⟨13,2,-1,0,0,0⟩
private def f49 : F := ⟨-18,-2,2,0,0,0⟩
private def p50 : Plan := ⟨[((0,9),f3),((1,9),f34),((2,9),f42),((3,9),f3),((4,8),f43),((4,7),f47),((5,7),f48),((5,6),f3)],5,f49⟩
private def d51 : Dual := (3,[(2,2),(3,4)])
private def v52 : List Dual := [d10,d11,d51,d17,d11]
private def f53 : F := ⟨5,2,0,0,0,0⟩
private def f54 : F := ⟨-9,-2,1,0,0,0⟩
private def f55 : F := ⟨12,2,-1,0,0,0⟩
private def f56 : F := ⟨-17,-2,2,0,0,0⟩
private def p57 : Plan := ⟨[((0,9),f3),((1,9),f34),((2,9),f42),((3,8),f3),((4,8),f53),((4,7),f54),((5,7),f55),((5,6),f3)],5,f56⟩
private def d58 : Dual := (3,[(1,2),(2,1)])
private def d59 : Dual := (3,[(1,1),(2,5)])
private def v60 : List Dual := [d58,d11,d59,d17,d11]
private def f61 : F := ⟨11,2,-1,0,0,0⟩
private def p62 : Plan := ⟨[((0,9),f3),((1,9),f34),((2,9),f32),((2,8),f61),((3,8),f3),((4,8),f44),((4,7),f35),((5,7),f3),((5,6),f3)],5,f44⟩
private def d63 : Dual := (1,[(3,1)])
private def v64 : List Dual := [d17,d11,d10,d63]
private def p65 : Plan := ⟨[((1,9),f34),((2,9),f3),((3,9),f3),((4,8),f4),((4,6),f35),((4,5),f30)],5,f53⟩
private def v66 : List Dual := [d10,d17,d11]
private def f67 : F := ⟨-3,0,1,0,0,0⟩
private def f68 : F := ⟨9,2,-1,0,0,0⟩
private def f69 : F := ⟨8,4,-1,0,0,0⟩
private def p70 : Plan := ⟨[((0,9),f3),((1,9),f67),((2,8),f42),((3,8),f3),((4,8),f44),((4,7),f68),((5,7),f31),((5,6),f3)],5,f69⟩
private def d71 : Dual := (2,[(3,1),(4,1)])
private def v72 : List Dual := [d71,d17,d11,d17,d11,d11,d17]
private def t1 : Tree := (.cut f33 (.step p36 v38 (.cut f39 (.cut f40 (.cut f41 (.step p45 v38 (.endAt d46)) (.step p50 v52 (.endAt d46))) (.step p57 v60 (.endAt d46))) (.step p62 v64 (.endAt d46)))) (.step p65 v66 (.step p70 v72 (.endAt d46))))
private def r73 : List F := [f32,f31,f30,f67,f1,f0,f22]
private def r74 : List F := [f15,f34,f3,f3,f7,f7,f35,f15,f4,f0]
private theorem s1 : Safe r73 r74 r29 2 := checks_sound t1 (by decide +kernel)
private def f75 : F := ⟨2,2,0,0,0,0⟩
private def f76 : F := ⟨-4,-2,1,0,0,0⟩
private def p77 : Plan := ⟨[((1,9),f34),((2,9),f3),((3,8),f3),((4,8),f75),((4,6),f35),((4,5),f76)],5,f34⟩
private def p78 : Plan := ⟨[((0,9),f3),((1,9),f4),((1,8),f30),((2,8),f42),((4,8),f6),((4,7),f35),((5,7),f3)],5,f75⟩
private def d79 : Dual := (5,[(16,1)])
private def t2 : Tree := (.step p77 v66 (.step p78 v20 (.endAt d79)))
private def f80 : F := ⟨6,2,-1,0,0,0⟩
private def r81 : List F := [f80,f31,f30,f67,f1,f0,f22]
private theorem s2 : Safe r81 r74 r29 2 := checks_sound t2 (by decide +kernel)
private def r82 : List F := [f31,f30,f67,f1,f0,f22]
private theorem s3 : Safe r82 r74 r29 2 := safeCut f32 s1 s2
private def f83 : F := ⟨-3,-2,1,0,0,0⟩
private def p84 : Plan := ⟨[((1,9),f34),((2,8),f3),((3,8),f3),((4,8),f6),((4,6),f35),((4,5),f83)],5,f4⟩
private def d85 : Dual := (2,[(1,1),(2,1),(5,2)])
private def v86 : List Dual := [d85,d17,d11]
private def f87 : F := ⟨3,0,0,0,0,0⟩
private def p88 : Plan := ⟨[((0,9),f3),((1,9),f75),((1,8),f83),((2,8),f87),((3,8),f3),((4,7),f75),((5,6),f3)],5,f6⟩
private def d89 : Dual := (1,[(5,2)])
private def v90 : List Dual := [d85,d89,d89]
private def t4 : Tree := (.step p84 v86 (.step p88 v90 (.endAt d46)))
private def f91 : F := ⟨5,2,-1,0,0,0⟩
private def r92 : List F := [f91,f30,f67,f1,f0,f22]
private theorem s4 : Safe r92 r74 r29 2 := checks_sound t4 (by decide +kernel)
private def r93 : List F := [f30,f67,f1,f0,f22]
private theorem s5 : Safe r93 r74 r29 2 := safeCut f31 s3 s4
private def f94 : F := ⟨-4,0,1,0,0,0⟩
private def p95 : Plan := ⟨[((1,9),f0),((1,8),f91),((2,8),f3),((3,8),f3),((4,6),f35),((4,5),f1)],5,f35⟩
private def d96 : Dual := (1,[(1,1),(5,2)])
private def v97 : List Dual := [d63,d17,d10,d11,d96]
private def f98 : F := ⟨-6,0,2,0,0,0⟩
private def p99 : Plan := ⟨[((0,9),f3),((1,9),f3),((1,8),f98),((2,8),f87),((2,7),f91),((3,7),f3),((4,7),f3),((5,6),f3)],6,f15⟩
private def d100 : Dual := (1,[(0,1),(2,1)])
private def v101 : List Dual := [d100,d17]
private def p102 : Plan := ⟨[((1,9),f0),((1,8),f91),((2,8),f3),((3,6),f3),((4,6),f3),((4,5),f0)],5,f3⟩
private def v103 : List Dual := [d63,d17,d63,d10,d11]
private def f104 : F := ⟨-4,0,2,0,0,0⟩
private def p105 : Plan := ⟨[((0,9),f3),((1,8),f104),((2,8),f35),((2,7),f91),((3,7),f3),((3,6),f3)],6,f3⟩
private def d106 : Dual := (1,[(2,1),(3,1)])
private def v107 : List Dual := [d106,d17]
private def d108 : Dual := (1,[(16,1)])
private def t6 : Tree := (.cut f94 (.step p95 v97 (.step p99 v101 (.endAt d46))) (.step p102 v103 (.step p105 v107 (.endAt d108))))
private def f109 : F := ⟨4,2,-1,0,0,0⟩
private def r110 : List F := [f109,f67,f1,f0,f22]
private theorem s6 : Safe r110 r74 r29 2 := checks_sound t6 (by decide +kernel)
private def r111 : List F := [f67,f1,f0,f22]
private theorem s7 : Safe r111 r74 r29 2 := safeCut f30 s5 s6
private def p112 : Plan := ⟨[((0,9),f3),((1,9),f4),((4,9),f5),((4,8),f6),((5,8),f35)],5,f1⟩
private def v113 : List Dual := [d9,d17]
private theorem s8 : Safe r111 r25 r29 3 := safeMove p112 v113 (by decide +kernel) s7
private def r114 : List F := [f1,f0,f22]
private theorem s9 : Safe r114 r25 r29 3 := safeCut f2 s0 s8
private def f115 : F := ⟨2,0,1,0,0,0⟩
private def p116 : Plan := ⟨[((0,9),f3),((4,9),f0),((4,8),f3),((4,5),f4)],5,f115⟩
private def v117 : List Dual := [d11,d10,d10,d10,d10]
private def f118 : F := ⟨0,1,0,0,0,0⟩
private def f119 : F := ⟨3,2,1,0,0,0⟩
private def f120 : F := ⟨5,2,1,0,0,0⟩
private def r121 : List F := [f3,f15,f118,f22,f119,f120,f22,f118,f3,f7]
private theorem s10 : Safe r114 r121 r29 4 := safeMove p116 v117 (by decide +kernel) s9
private def f122 : F := ⟨2,2,1,0,0,0⟩
private def p123 : Plan := ⟨[((0,9),f3),((4,8),f3),((4,5),f122)],5,f87⟩
private def v124 : List Dual := [d10,d10,d10,d10,d17,d11]
private def f125 : F := ⟨0,2,1,0,0,0⟩
private def p126 : Plan := ⟨[((0,9),f3),((1,9),f122),((4,8),f3),((5,8),f3)],8,f125⟩
private def d127 : Dual := (1,[(0,1),(2,2)])
private def v128 : List Dual := [d127,d17]
private def p129 : Plan := ⟨[((1,9),f14),((1,8),f35),((2,8),f3),((4,6),f3)],5,f3⟩
private def v130 : List Dual := [d17,d127]
private def p131 : Plan := ⟨[((1,9),f3),((1,8),f125),((2,8),f3),((2,7),f35),((3,7),f3)],6,f3⟩
private def d132 : Dual := (2,[(14,1),(21,1)])
private def t11 : Tree := (.step p123 v124 (.step p126 v128 (.step p129 v130 (.step p131 v20 (.endAt d132)))))
private def f133 : F := ⟨1,0,-1,0,0,0⟩
private def r134 : List F := [f133,f0,f22]
private theorem s11 : Safe r134 r121 r29 4 := checks_sound t11 (by decide +kernel)
private def r135 : List F := [f0,f22]
private theorem s12 : Safe r135 r121 r29 4 := safeCut f1 s10 s11
private def p136 : Plan := ⟨[((0,8),f3),((4,5),f119)],5,f35⟩
private def v137 : List Dual := [d17,d17,d17,d17,d11]
private def p138 : Plan := ⟨[((0,9),f3),((1,9),f3),((1,8),f14),((2,8),f3)],8,f35⟩
private def v139 : List Dual := []
private def p140 : Plan := ⟨[((1,9),f35),((2,9),f14),((3,8),f3),((5,7),f3)],7,f125⟩
private def d141 : Dual := (1,[(0,1),(1,2)])
private def v142 : List Dual := [d141]
private def p143 : Plan := ⟨[((1,8),f35),((2,7),f122),((4,5),f3)],5,f15⟩
private def t13 : Tree := (.step p136 v137 (.step p138 v139 (.step p140 v142 (.step p143 v142 (.endAt d10)))))
private def f144 : F := ⟨0,0,-1,0,0,0⟩
private def r145 : List F := [f144,f22]
private theorem s13 : Safe r145 r121 r29 4 := checks_sound t13 (by decide +kernel)
private def r146 : List F := [f22]
theorem closed : Safe r146 r121 r29 4 := safeCut f0 s12 s13
end FiveCert.Chamber.Replay.Gap15Run20

namespace FiveCert.Chamber.Replay.Gap15Run21
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨1,0,0,0,0,0⟩
private def f1 : F := ⟨3,1,2,0,0,0⟩
private def f2 : F := ⟨2,0,0,0,0,0⟩
private def p3 : Plan := ⟨[((0,8),f0),((4,5),f1)],5,f2⟩
private def d4 : Dual := (1,[(0,1)])
private def d5 : Dual := (1,[(1,1)])
private def v6 : List Dual := [d4,d5,d5,d5,d5,d4,d4]
private def f7 : F := ⟨1,1,2,0,0,0⟩
private def p8 : Plan := ⟨[((0,9),f0),((1,9),f0),((1,8),f7),((2,8),f0)],8,f2⟩
private def v9 : List Dual := []
private def f10 : F := ⟨0,1,2,0,0,0⟩
private def p11 : Plan := ⟨[((1,9),f2),((2,9),f7),((3,8),f0),((5,7),f0)],7,f10⟩
private def d12 : Dual := (1,[(0,1),(1,2)])
private def v13 : List Dual := [d12]
private def f14 : F := ⟨2,1,2,0,0,0⟩
private def f15 : F := ⟨0,0,0,0,0,0⟩
private def p16 : Plan := ⟨[((1,8),f2),((2,7),f14),((4,5),f0)],5,f15⟩
private def d17 : Dual := (1,[(2,1)])
private def t0 : Tree := (.step p3 v6 (.step p8 v9 (.step p11 v13 (.step p16 v13 (.endAt d17)))))
private def f18 : F := ⟨0,-1,0,0,0,0⟩
private def f19 : F := ⟨0,0,-1,0,0,0⟩
private def r20 : List F := [f18,f19]
private def f21 : F := ⟨0,1,0,0,0,0⟩
private def f22 : F := ⟨0,0,1,0,0,0⟩
private def f23 : F := ⟨5,1,2,0,0,0⟩
private def f24 : F := ⟨1,1,0,0,0,0⟩
private def r25 : List F := [f0,f21,f22,f19,f1,f23,f19,f22,f24,f18]
private def f26 : F := ⟨4,1,1,0,0,0⟩
private def f27 : F := ⟨1,1,1,0,0,0⟩
private def f28 : F := ⟨4,1,2,0,0,0⟩
private def r29 : List F := [f15,f15,f15,f15,f26,f27,f0,f15,f15,f28]
theorem closed : Safe r20 r25 r29 4 := checks_sound t0 (by decide +kernel)
end FiveCert.Chamber.Replay.Gap15Run21

namespace FiveCert.Chamber.Replay.Gap15Run22
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨-1,0,1,0,0,0⟩
private def f1 : F := ⟨-2,0,1,0,0,0⟩
private def f2 : F := ⟨2,-1,-1,0,0,0⟩
private def f3 : F := ⟨1,0,0,0,0,0⟩
private def f4 : F := ⟨3,1,0,0,0,0⟩
private def f5 : F := ⟨1,1,0,0,0,0⟩
private def f6 : F := ⟨0,1,1,0,0,0⟩
private def p7 : Plan := ⟨[((0,9),f3),((1,9),f4),((4,9),f0),((4,8),f5),((5,8),f6)],8,f2⟩
private def d8 : Dual := (1,[(1,1)])
private def d9 : Dual := (1,[(2,1)])
private def d10 : Dual := (1,[(0,1)])
private def v11 : List Dual := [d8,d9,d10]
private def f12 : F := ⟨3,-1,-1,0,0,0⟩
private def f13 : F := ⟨1,2,1,0,0,0⟩
private def f14 : F := ⟨-1,1,1,0,0,0⟩
private def f15 : F := ⟨0,0,0,0,0,0⟩
private def p16 : Plan := ⟨[((1,9),f12),((1,8),f13),((2,6),f3),((3,6),f14),((4,5),f6)],5,f15⟩
private def v17 : List Dual := [d10,d8,d9,d10,d8]
private def p18 : Plan := ⟨[((0,8),f3),((1,8),f3),((2,8),f3),((2,7),f13),((3,6),f14),((4,5),f3)],5,f15⟩
private def v19 : List Dual := [d8]
private def d20 : Dual := (1,[(4,1)])
private def t0 : Tree := (.step p7 v11 (.step p16 v17 (.step p18 v19 (.endAt d20))))
private def f21 : F := ⟨0,-1,0,0,0,0⟩
private def r22 : List F := [f2,f1,f0,f21]
private def f23 : F := ⟨3,1,1,0,0,0⟩
private def r24 : List F := [f3,f4,f15,f15,f6,f6,f15,f15,f4,f23]
private def f25 : F := ⟨4,1,1,0,0,0⟩
private def f26 : F := ⟨1,1,1,0,0,0⟩
private def f27 : F := ⟨4,2,1,0,0,0⟩
private def r28 : List F := [f15,f15,f15,f15,f25,f26,f3,f15,f15,f27]
private theorem s0 : Safe r22 r24 r28 3 := checks_sound t0 (by decide +kernel)
private def f29 : F := ⟨-5,0,1,0,0,0⟩
private def f30 : F := ⟨-6,0,1,0,0,0⟩
private def f31 : F := ⟨-7,0,1,0,0,0⟩
private def f32 : F := ⟨-8,0,1,0,0,0⟩
private def f33 : F := ⟨4,1,0,0,0,0⟩
private def f34 : F := ⟨2,0,0,0,0,0⟩
private def f35 : F := ⟨-2,1,1,0,0,0⟩
private def p36 : Plan := ⟨[((1,9),f33),((2,9),f3),((3,9),f3),((4,9),f31),((4,8),f4),((4,6),f34),((4,5),f34)],5,f35⟩
private def d37 : Dual := (1,[(5,1)])
private def v38 : List Dual := [d10,d37]
private def f39 : F := ⟨-11,0,1,0,0,0⟩
private def f40 : F := ⟨-12,0,1,0,0,0⟩
private def f41 : F := ⟨-13,0,1,0,0,0⟩
private def f42 : F := ⟨4,0,0,0,0,0⟩
private def f43 : F := ⟨6,1,0,0,0,0⟩
private def f44 : F := ⟨-6,1,1,0,0,0⟩
private def p45 : Plan := ⟨[((0,9),f3),((1,9),f33),((2,9),f42),((3,9),f3),((4,9),f40),((4,8),f43),((4,7),f34),((5,7),f3),((5,6),f3)],5,f44⟩
private def d46 : Dual := (1,[(18,1)])
private def f47 : F := ⟨-10,0,1,0,0,0⟩
private def f48 : F := ⟨13,0,-1,0,0,0⟩
private def f49 : F := ⟨-18,1,2,0,0,0⟩
private def p50 : Plan := ⟨[((0,9),f3),((1,9),f33),((2,9),f42),((3,9),f3),((4,8),f43),((4,7),f47),((5,7),f48),((5,6),f3)],5,f49⟩
private def d51 : Dual := (3,[(2,2),(3,4)])
private def v52 : List Dual := [d9,d10,d51,d8,d10]
private def f53 : F := ⟨5,1,0,0,0,0⟩
private def f54 : F := ⟨-9,0,1,0,0,0⟩
private def f55 : F := ⟨12,0,-1,0,0,0⟩
private def f56 : F := ⟨-17,1,2,0,0,0⟩
private def p57 : Plan := ⟨[((0,9),f3),((1,9),f33),((2,9),f42),((3,8),f3),((4,8),f53),((4,7),f54),((5,7),f55),((5,6),f3)],5,f56⟩
private def d58 : Dual := (3,[(1,2),(2,1)])
private def d59 : Dual := (3,[(1,1),(2,5)])
private def v60 : List Dual := [d58,d10,d59,d8,d10]
private def f61 : F := ⟨11,0,-1,0,0,0⟩
private def p62 : Plan := ⟨[((0,9),f3),((1,9),f33),((2,9),f31),((2,8),f61),((3,8),f3),((4,8),f44),((4,7),f34),((5,7),f3),((5,6),f3)],5,f44⟩
private def d63 : Dual := (1,[(3,1)])
private def v64 : List Dual := [d8,d10,d9,d63]
private def p65 : Plan := ⟨[((1,9),f33),((2,9),f3),((3,9),f3),((4,8),f4),((4,6),f34),((4,5),f29)],5,f53⟩
private def v66 : List Dual := [d9,d8,d10]
private def f67 : F := ⟨-3,1,1,0,0,0⟩
private def f68 : F := ⟨9,0,-1,0,0,0⟩
private def f69 : F := ⟨8,1,-1,0,0,0⟩
private def p70 : Plan := ⟨[((0,9),f3),((1,9),f67),((2,8),f42),((3,8),f3),((4,8),f44),((4,7),f68),((5,7),f30),((5,6),f3)],5,f69⟩
private def d71 : Dual := (2,[(3,1),(4,1)])
private def v72 : List Dual := [d71,d8,d10,d8,d10,d10,d8]
private def t1 : Tree := (.cut f32 (.step p36 v38 (.cut f39 (.cut f40 (.cut f41 (.step p45 v38 (.endAt d46)) (.step p50 v52 (.endAt d46))) (.step p57 v60 (.endAt d46))) (.step p62 v64 (.endAt d46)))) (.step p65 v66 (.step p70 v72 (.endAt d46))))
private def r73 : List F := [f31,f30,f29,f67,f1,f0,f21]
private def r74 : List F := [f15,f33,f3,f3,f6,f6,f34,f15,f4,f14]
private theorem s1 : Safe r73 r74 r28 2 := checks_sound t1 (by decide +kernel)
private def f75 : F := ⟨2,1,0,0,0,0⟩
private def f76 : F := ⟨-4,0,1,0,0,0⟩
private def p77 : Plan := ⟨[((1,9),f33),((2,9),f3),((3,8),f3),((4,8),f75),((4,6),f34),((4,5),f76)],5,f33⟩
private def p78 : Plan := ⟨[((0,9),f3),((1,9),f4),((1,8),f29),((2,8),f42),((4,8),f5),((4,7),f34),((5,7),f3)],5,f75⟩
private def d79 : Dual := (5,[(16,1)])
private def t2 : Tree := (.step p77 v66 (.step p78 v19 (.endAt d79)))
private def f80 : F := ⟨6,0,-1,0,0,0⟩
private def r81 : List F := [f80,f30,f29,f67,f1,f0,f21]
private theorem s2 : Safe r81 r74 r28 2 := checks_sound t2 (by decide +kernel)
private def r82 : List F := [f30,f29,f67,f1,f0,f21]
private theorem s3 : Safe r82 r74 r28 2 := safeCut f31 s1 s2
private def f83 : F := ⟨-3,0,1,0,0,0⟩
private def p84 : Plan := ⟨[((1,9),f33),((2,8),f3),((3,8),f3),((4,8),f5),((4,6),f34),((4,5),f83)],5,f4⟩
private def d85 : Dual := (2,[(1,1),(2,1),(5,1)])
private def v86 : List Dual := [d85,d8,d10]
private def f87 : F := ⟨3,0,0,0,0,0⟩
private def p88 : Plan := ⟨[((0,9),f3),((1,9),f75),((1,8),f83),((2,8),f87),((3,8),f3),((4,7),f75),((5,6),f3)],5,f5⟩
private def v89 : List Dual := [d85,d37,d37]
private def t4 : Tree := (.step p84 v86 (.step p88 v89 (.endAt d46)))
private def f90 : F := ⟨5,0,-1,0,0,0⟩
private def r91 : List F := [f90,f29,f67,f1,f0,f21]
private theorem s4 : Safe r91 r74 r28 2 := checks_sound t4 (by decide +kernel)
private def r92 : List F := [f29,f67,f1,f0,f21]
private theorem s5 : Safe r92 r74 r28 2 := safeCut f30 s3 s4
private def f93 : F := ⟨-4,1,1,0,0,0⟩
private def p94 : Plan := ⟨[((1,9),f14),((1,8),f90),((2,8),f3),((3,8),f3),((4,6),f34),((4,5),f35)],5,f34⟩
private def d95 : Dual := (1,[(1,1),(5,1)])
private def v96 : List Dual := [d63,d8,d9,d10,d95]
private def f97 : F := ⟨-6,2,2,0,0,0⟩
private def p98 : Plan := ⟨[((0,9),f3),((1,9),f3),((1,8),f97),((2,8),f87),((2,7),f90),((3,7),f3),((4,7),f3),((5,6),f3)],6,f15⟩
private def d99 : Dual := (1,[(0,1),(2,1)])
private def v100 : List Dual := [d99,d8]
private def p101 : Plan := ⟨[((1,9),f14),((1,8),f90),((2,8),f3),((3,6),f3),((4,6),f3),((4,5),f14)],5,f3⟩
private def v102 : List Dual := [d63,d8,d63,d9,d10]
private def f103 : F := ⟨-4,2,2,0,0,0⟩
private def p104 : Plan := ⟨[((0,9),f3),((1,8),f103),((2,8),f34),((2,7),f90),((3,7),f3),((3,6),f3)],6,f3⟩
private def d105 : Dual := (1,[(2,1),(3,1)])
private def v106 : List Dual := [d105,d8]
private def d107 : Dual := (1,[(16,1)])
private def t6 : Tree := (.cut f93 (.step p94 v96 (.step p98 v100 (.endAt d46))) (.step p101 v102 (.step p104 v106 (.endAt d107))))
private def f108 : F := ⟨4,0,-1,0,0,0⟩
private def r109 : List F := [f108,f67,f1,f0,f21]
private theorem s6 : Safe r109 r74 r28 2 := checks_sound t6 (by decide +kernel)
private def r110 : List F := [f67,f1,f0,f21]
private theorem s7 : Safe r110 r74 r28 2 := safeCut f29 s5 s6
private def p111 : Plan := ⟨[((0,9),f3),((1,9),f4),((4,9),f0),((4,8),f5),((5,8),f34)],5,f35⟩
private def v112 : List Dual := [d8,d8]
private theorem s8 : Safe r110 r24 r28 3 := safeMove p111 v112 (by decide +kernel) s7
private def r113 : List F := [f1,f0,f21]
private theorem s9 : Safe r113 r24 r28 3 := safeCut f2 s0 s8
private def f114 : F := ⟨2,1,1,0,0,0⟩
private def p115 : Plan := ⟨[((0,9),f3),((4,9),f0),((4,8),f5),((4,5),f4)],5,f114⟩
private def v116 : List Dual := [d10,d9,d9,d9]
private def f117 : F := ⟨0,1,0,0,0,0⟩
private def f118 : F := ⟨3,2,1,0,0,0⟩
private def f119 : F := ⟨5,2,1,0,0,0⟩
private def f120 : F := ⟨0,0,1,0,0,0⟩
private def r121 : List F := [f3,f117,f21,f15,f118,f119,f15,f21,f5,f120]
private theorem s10 : Safe r113 r121 r28 4 := safeMove p115 v116 (by decide +kernel) s9
private def p122 : Plan := ⟨[((0,9),f3),((4,8),f5),((4,5),f114)],5,f4⟩
private def v123 : List Dual := [d9,d9,d9,d8,d10]
private def f124 : F := ⟨0,-1,1,0,0,0⟩
private def p125 : Plan := ⟨[((0,9),f3),((1,9),f114),((4,8),f5),((5,8),f5)],8,f124⟩
private def v126 : List Dual := [d9,d10,d8]
private def f127 : F := ⟨1,-1,1,0,0,0⟩
private def f128 : F := ⟨2,2,0,0,0,0⟩
private def p129 : Plan := ⟨[((1,9),f127),((1,8),f128),((2,8),f3),((4,6),f5)],5,f5⟩
private def d130 : Dual := (1,[(1,1),(2,1)])
private def v131 : List Dual := [d9,d9,d130,d10]
private def f132 : F := ⟨0,-2,1,0,0,0⟩
private def p133 : Plan := ⟨[((1,9),f5),((1,8),f132),((2,8),f5),((2,7),f128),((3,7),f3)],6,f3⟩
private def d134 : Dual := (1,[(1,1),(2,2)])
private def v135 : List Dual := [d134,d9]
private def d136 : Dual := (2,[(6,2),(14,1),(21,1)])
private def t11 : Tree := (.step p122 v123 (.step p125 v126 (.step p129 v131 (.step p133 v135 (.endAt d136)))))
private def f137 : F := ⟨1,0,-1,0,0,0⟩
private def r138 : List F := [f137,f0,f21]
private theorem s11 : Safe r138 r121 r28 4 := checks_sound t11 (by decide +kernel)
private def r139 : List F := [f0,f21]
private theorem s12 : Safe r139 r121 r28 4 := safeCut f1 s10 s11
private def p140 : Plan := ⟨[((0,8),f3),((4,5),f118)],5,f34⟩
private def v141 : List Dual := [d8,d8,d8,d8,d10]
private def p142 : Plan := ⟨[((0,9),f3),((1,9),f3),((1,8),f13),((2,8),f3)],8,f34⟩
private def v143 : List Dual := []
private def f144 : F := ⟨0,2,1,0,0,0⟩
private def p145 : Plan := ⟨[((1,9),f34),((2,9),f13),((3,8),f3),((5,7),f3)],7,f144⟩
private def d146 : Dual := (1,[(0,1),(1,2)])
private def v147 : List Dual := [d146]
private def f148 : F := ⟨2,2,1,0,0,0⟩
private def p149 : Plan := ⟨[((1,8),f34),((2,7),f148),((4,5),f3)],5,f15⟩
private def t13 : Tree := (.step p140 v141 (.step p142 v143 (.step p145 v147 (.step p149 v147 (.endAt d9)))))
private def f150 : F := ⟨0,0,-1,0,0,0⟩
private def r151 : List F := [f150,f21]
private theorem s13 : Safe r151 r121 r28 4 := checks_sound t13 (by decide +kernel)
private def r152 : List F := [f21]
theorem closed : Safe r152 r121 r28 4 := safeCut f0 s12 s13
end FiveCert.Chamber.Replay.Gap15Run22

namespace FiveCert.Chamber.Replay.Gap15Run23
open FiveCert.Chamber
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

private def f0 : F := ⟨1,0,0,0,0,0⟩
private def f1 : F := ⟨3,2,1,0,0,0⟩
private def f2 : F := ⟨2,0,0,0,0,0⟩
private def p3 : Plan := ⟨[((0,8),f0),((4,5),f1)],5,f2⟩
private def d4 : Dual := (1,[(0,1)])
private def v5 : List Dual := [d4,d4,d4,d4,d4]
private def f6 : F := ⟨1,2,1,0,0,0⟩
private def p7 : Plan := ⟨[((0,9),f0),((1,9),f0),((1,8),f6),((2,8),f0)],8,f2⟩
private def v8 : List Dual := []
private def f9 : F := ⟨0,2,1,0,0,0⟩
private def p10 : Plan := ⟨[((1,9),f2),((2,9),f6),((3,8),f0),((5,7),f0)],7,f9⟩
private def d11 : Dual := (1,[(0,2)])
private def v12 : List Dual := [d11]
private def f13 : F := ⟨2,2,1,0,0,0⟩
private def f14 : F := ⟨0,0,0,0,0,0⟩
private def p15 : Plan := ⟨[((1,8),f2),((2,7),f13),((4,5),f0)],5,f14⟩
private def d16 : Dual := (1,[(2,1)])
private def t0 : Tree := (.step p3 v5 (.step p7 v8 (.step p10 v12 (.step p15 v12 (.endAt d16)))))
private def f17 : F := ⟨0,-1,-1,0,0,0⟩
private def r18 : List F := [f17]
private def f19 : F := ⟨0,1,0,0,0,0⟩
private def f20 : F := ⟨5,2,1,0,0,0⟩
private def f21 : F := ⟨1,1,0,0,0,0⟩
private def f22 : F := ⟨0,0,1,0,0,0⟩
private def r23 : List F := [f0,f19,f17,f14,f1,f20,f14,f17,f21,f22]
private def f24 : F := ⟨4,1,0,0,0,0⟩
private def f25 : F := ⟨4,2,1,0,0,0⟩
private def r26 : List F := [f14,f14,f14,f14,f24,f21,f0,f14,f14,f25]
theorem closed : Safe r18 r23 r26 4 := checks_sound t0 (by decide +kernel)
end FiveCert.Chamber.Replay.Gap15Run23

namespace FiveCert.Gap15.Attach
open KaprekarColumns Chamber
open FiveCert.Gap35 (matched matched_digit masked previous)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
theorem case0 : Chamber.CaseClosed (⟨2,5,1,[true,true,false,false],4⟩,(5,7)) :=
  use15 rfl rfl w0 s0 b0 (@fit0) FiveCert.Chamber.Replay.Gap15Run00.closed
theorem case1 : Chamber.CaseClosed (⟨2,5,1,[true,false,true,false],4⟩,(5,7)) :=
  use15 rfl rfl w1 s1 b1 (@fit1) FiveCert.Chamber.Replay.Gap15Run01.closed
theorem case2 : Chamber.CaseClosed (⟨2,5,1,[true,false,true,false],4⟩,(3,7)) :=
  use15 rfl rfl w2 s2 b2 (@fit2) FiveCert.Chamber.Replay.Gap15Run02.closed
theorem case3 : Chamber.CaseClosed (⟨2,5,1,[true,false,true,false],5⟩,(3,7)) :=
  use15 rfl rfl w3 s3 b3 (@fit3) FiveCert.Chamber.Replay.Gap15Run02.closed
theorem case4 : Chamber.CaseClosed (⟨2,5,1,[false,true,true,false],4⟩,(3,7)) :=
  use15 rfl rfl w4 s4 b4 (@fit4) FiveCert.Chamber.Replay.Gap15Run02.closed
theorem case5 : Chamber.CaseClosed (⟨2,5,1,[false,true,true,false],5⟩,(3,7)) :=
  use15 rfl rfl w5 s5 b5 (@fit5) FiveCert.Chamber.Replay.Gap15Run02.closed
end FiveCert.Gap15.Attach

namespace FiveCert.Gap15.Attach
open KaprekarColumns Chamber
open FiveCert.Gap35 (matched matched_digit masked previous)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
theorem case6 : Chamber.CaseClosed (⟨2,5,1,[true,false,false,true],4⟩,(5,7)) :=
  use15 rfl rfl w6 s6 b6 (@fit6) FiveCert.Chamber.Replay.Gap15Run01.closed
theorem case7 : Chamber.CaseClosed (⟨2,5,1,[true,false,false,true],4⟩,(4,7)) :=
  use15 rfl rfl w7 s7 b7 (@fit7) FiveCert.Chamber.Replay.Gap15Run07.closed
theorem case8 : Chamber.CaseClosed (⟨2,5,1,[true,false,false,true],4⟩,(3,7)) :=
  use15 rfl rfl w8 s8 b8 (@fit8) FiveCert.Chamber.Replay.Gap15Run02.closed
theorem case9 : Chamber.CaseClosed (⟨2,5,1,[true,false,false,true],5⟩,(4,7)) :=
  use15 rfl rfl w9 s9 b9 (@fit9) FiveCert.Chamber.Replay.Gap15Run07.closed
theorem case10 : Chamber.CaseClosed (⟨2,5,1,[true,false,false,true],5⟩,(3,7)) :=
  use15 rfl rfl w10 s10 b10 (@fit10) FiveCert.Chamber.Replay.Gap15Run02.closed
theorem case11 : Chamber.CaseClosed (⟨2,5,1,[false,true,false,true],4⟩,(3,7)) :=
  use15 rfl rfl w11 s11 b11 (@fit11) FiveCert.Chamber.Replay.Gap15Run02.closed
end FiveCert.Gap15.Attach

namespace FiveCert.Gap15.Attach
open KaprekarColumns Chamber
open FiveCert.Gap35 (matched matched_digit masked previous)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
theorem case12 : Chamber.CaseClosed (⟨2,5,1,[false,true,false,true],5⟩,(3,7)) :=
  use15 rfl rfl w12 s12 b12 (@fit12) FiveCert.Chamber.Replay.Gap15Run02.closed
theorem case13 : Chamber.CaseClosed (⟨4,5,1,[false,false,false,false],4⟩,(5,6)) :=
  use15 rfl rfl w13 s13 b13 (@fit13) FiveCert.Chamber.Replay.Gap15Run13.closed
theorem case14 : Chamber.CaseClosed (⟨4,5,1,[false,false,false,false],5⟩,(5,6)) :=
  use15 rfl rfl w14 s14 b14 (@fit14) FiveCert.Chamber.Replay.Gap15Run14.closed
theorem case15 : Chamber.CaseClosed (⟨4,5,1,[false,false,false,false],5⟩,(5,5)) :=
  use15 rfl rfl w15 s15 b15 (@fit15) FiveCert.Chamber.Replay.Gap15Run15.closed
theorem case16 : Chamber.CaseClosed (⟨4,5,1,[true,false,false,false],5⟩,(5,6)) :=
  use15 rfl rfl w16 s16 b16 (@fit16) FiveCert.Chamber.Replay.Gap15Run16.closed
theorem case17 : Chamber.CaseClosed (⟨4,5,1,[true,false,false,false],6⟩,(5,6)) :=
  use15 rfl rfl w17 s17 b17 (@fit17) FiveCert.Chamber.Replay.Gap15Run17.closed
end FiveCert.Gap15.Attach

namespace FiveCert.Gap15.Attach
open KaprekarColumns Chamber
open FiveCert.Gap35 (matched matched_digit masked previous)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
theorem case18 : Chamber.CaseClosed (⟨4,5,1,[false,true,false,false],5⟩,(5,6)) :=
  use15 rfl rfl w18 s18 b18 (@fit18) FiveCert.Chamber.Replay.Gap15Run18.closed
theorem case19 : Chamber.CaseClosed (⟨4,5,1,[false,true,false,false],6⟩,(5,6)) :=
  use15 rfl rfl w19 s19 b19 (@fit19) FiveCert.Chamber.Replay.Gap15Run19.closed
theorem case20 : Chamber.CaseClosed (⟨4,5,1,[false,false,true,false],5⟩,(5,6)) :=
  use15 rfl rfl w20 s20 b20 (@fit20) FiveCert.Chamber.Replay.Gap15Run20.closed
theorem case21 : Chamber.CaseClosed (⟨4,5,1,[false,false,true,false],6⟩,(5,6)) :=
  use15 rfl rfl w21 s21 b21 (@fit21) FiveCert.Chamber.Replay.Gap15Run21.closed
theorem case22 : Chamber.CaseClosed (⟨4,5,1,[false,false,false,true],5⟩,(5,6)) :=
  use15 rfl rfl w22 s22 b22 (@fit22) FiveCert.Chamber.Replay.Gap15Run22.closed
theorem case23 : Chamber.CaseClosed (⟨4,5,1,[false,false,false,true],6⟩,(5,6)) :=
  use15 rfl rfl w23 s23 b23 (@fit23) FiveCert.Chamber.Replay.Gap15Run23.closed
end FiveCert.Gap15.Attach

namespace FiveCert.Gap15
open KaprekarColumns OMA.S_oeis_a164736
open Chamber (CaseClosed)
open Gap35 (Cell matched)
open Gap57 (before occursInFive previous_listed)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
theorem preceding_gap_counts :
    (raw.filter (fun c => decide (c.2=(5,6)))).length=10 ∧
    (raw.filter (fun c => decide (c.2=(5,7)))).length=3 ∧
    (candidates.filter (fun c => decide (c.2=(3,7)))).length=8 ∧
    (candidates.filter (fun c => decide (c.2=(4,7)))).length=2 ∧
    (candidates.filter (fun c => decide (c.2=(5,5)))).length=1 := by decide +kernel
private def extra : List Cell := raw.filter fun c => decide (c.2=(5,6) ∨ c.2=(5,7))
private theorem extra_eq : extra=[(⟨2,5,1,[true,true,false,false],4⟩,(5,7)),(⟨2,5,1,[true,false,true,false],4⟩,(5,7)),(⟨2,5,1,[true,false,false,true],4⟩,(5,7)),(⟨4,5,1,[false,false,false,false],4⟩,(5,6)),(⟨4,5,1,[false,false,false,false],5⟩,(5,6)),(⟨4,5,1,[true,false,false,false],5⟩,(5,6)),(⟨4,5,1,[true,false,false,false],6⟩,(5,6)),(⟨4,5,1,[false,true,false,false],5⟩,(5,6)),(⟨4,5,1,[false,true,false,false],6⟩,(5,6)),(⟨4,5,1,[false,false,true,false],5⟩,(5,6)),(⟨4,5,1,[false,false,true,false],6⟩,(5,6)),(⟨4,5,1,[false,false,false,true],5⟩,(5,6)),(⟨4,5,1,[false,false,false,true],6⟩,(5,6))] := by decide +kernel
private theorem extra_closed {c : Cell} (h : c∈extra) : CaseClosed c := by
  rw [extra_eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Attach.case0
  · exact Attach.case1
  · exact Attach.case6
  · exact Attach.case13
  · exact Attach.case14
  · exact Attach.case16
  · exact Attach.case17
  · exact Attach.case18
  · exact Attach.case19
  · exact Attach.case20
  · exact Attach.case21
  · exact Attach.case22
  · exact Attach.case23
private theorem listed_closed {c : Cell} (h : c∈candidates) : CaseClosed c := by
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Attach.case2
  · exact Attach.case3
  · exact Attach.case4
  · exact Attach.case5
  · exact Attach.case8
  · exact Attach.case7
  · exact Attach.case10
  · exact Attach.case9
  · exact Attach.case11
  · exact Attach.case12
  · exact Attach.case15

/-- Among genuine consecutive phases of a five-cycle, the 11 catalogue keys cover gap (1,5).
This uses only the 13 separate return exclusions for the two exceptional predecessor gaps. -/
theorem eleven_cover {n x : ℕ} (hx : x∈pts n) {l p : Layout} {u v : Counts}
    (hl : l∈catalogue) (hp : p∈catalogue) (step : l.models x (K x) u)
    (prev : observed x=p.output.value v) (enabled : ∀ j,0<v j → p.enabled j)
    (lo : l.innerWidth=1) (hi : l.outerWidth=5) : (l,gapID p)∈candidates := by
  have h : matched (l,gapID p) u v :=
    ⟨fun j pos => decide_eq_true (step.1 j pos),fun j pos => decide_eq_true (enabled j pos),
      (funext step.2.1).symm.trans prev⟩
  have mem := restrict_match hl lo hi (previous_listed hp) h
  have listed : (l,gapID p)∈candidates ∨ gapID p=(5,6) ∨ gapID p=(5,7) :=
    of_decide_eq_true (List.all_eq_true.mp filter_test.1 _ mem)
  rcases listed with done|otherwise
  · exact done
  · exact (extra_closed (List.mem_filter.mpr ⟨mem,decide_eq_true otherwise⟩) hx h step).elim

/-- No equal-width decimal Kaprekar five-cycle has a phase whose innermost positive
paired-digit difference is 1 and whose outermost difference is 5. -/
theorem no_one_five_phase {n x : ℕ} (hx : x∈pts n) {l : Layout} {u : Counts}
    (hl : l∈catalogue) (step : l.models x (K x) u) (lo : l.innerWidth=1) (hi : l.outerWidth=5) : False := by
  obtain ⟨z,_,p,hp,v,_,prev⟩ := Gap25.preceding_step hx
  have out : observed x=p.output.value v := funext prev.2.2
  have h : matched (l,gapID p) u v :=
    ⟨fun j pos => decide_eq_true (step.1 j pos),fun j pos => decide_eq_true (prev.1 j pos),
      (funext step.2.1).symm.trans out⟩
  exact listed_closed (eleven_cover hx hl hp step out prev.1 lo hi) hx h step

/-- Each recorded candidate is attained by two consecutive ordinary decimal subtractions.
None of the eleven occurs on a period-five orbit at any width. -/
theorem candidate_verdict {c : Cell} (record : c∈decoded) :
    (∃ z u v, before c.2∈catalogue ∧ c.1∈catalogue ∧
      (before c.2).models z (K z) v ∧ c.1.models (K z) (K (K z)) u) ∧ ¬occursInFive c := by
  rw [archive_exact.2.2] at record
  have checks : candidates.all (fun q => decide (q.1.innerWidth=1 ∧ q.1.outerWidth=5))=true := by decide +kernel
  have ends : c.1.innerWidth=1 ∧ c.1.outerWidth=5 := of_decide_eq_true (List.all_eq_true.mp checks c record)
  refine ⟨two_actual_steps (regular_exact.mp record).1,?_⟩
  rintro ⟨n,z,p,v,u,hz,_,_,_,listed,step⟩
  exact no_one_five_phase (orbit_mem hz 1) listed step ends.1 ends.2

end FiveCert.Gap15

namespace FiveCert.Gap15
open KaprekarColumns OMA.S_oeis_a164736

/-- Formulated entirely with ordinary digits and the registered equal-width orbit.
No decimal width has a period-five point with minimum positive mirror difference 1
and maximum mirror difference 5. -/
theorem no_mirror_gap_one_five {n x : ℕ} (hx : x∈pts n) :
    ¬((positiveMirrorGaps x).min?=some 1 ∧ (positiveMirrorGaps x).max?=some 5) := by
  rintro ⟨hmin,hmax⟩
  have width : Width x := (periodic_widths_of_points hx).2 0 (by decide)
  have hnx : OMA.S_oeis_a164734.kap x≠0 := by
    intro eq
    have one := orbit_mem hx 1
    change K x∈pts n at one
    rw [five_map_eq,eq] at one
    have hp := (mem_pts_iff.mp one).2.1
    have zeroFixed : Function.IsFixedPt K 0 := by rw [Function.IsFixedPt,five_map_eq];decide
    have per := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr zeroFixed
    omega
  obtain ⟨l,hl,u,lo,hi,hm⟩ := model_of_mirror_gaps (x:=x) width hnx hmin hmax
  exact no_one_five_phase (u:=u) hx hl (by simpa only [five_map_eq] using hm) lo hi

end FiveCert.Gap15
#print axioms FiveCert.Gap15.census
#print axioms FiveCert.Gap15.archive_exact
#print axioms FiveCert.Gap15.exact_raw
#print axioms FiveCert.Gap15.regular_exact
#print axioms FiveCert.Gap15.two_actual_steps
#print axioms FiveCert.Gap15.eleven_cover
#print axioms FiveCert.Gap15.no_one_five_phase
#print axioms FiveCert.Gap15.candidate_verdict
#print axioms FiveCert.Gap15.no_mirror_gap_one_five
