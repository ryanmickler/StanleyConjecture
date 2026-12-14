import StanleyConj.MacdonaldFlowEndpoint
import StanleyConj.MacdonaldFlowPieri

/-!
# Reduction of the edge and block formula to two identities for each word

This module defines the edge and block formula `MacdonaldFlow.flowPairing` for
the integral Macdonald pairing G_T = ⟨J_μ J_ν, J_λ⟩_{q,t} of a triple
T = (μ, ν; λ). It reduces the equality of G_T with this formula to two
identities for each word κ of the first-column expansion of `MacdonaldFlowInput`.
It also proves that both sides are zero at excess overlap. The two identities are
proved for every word in other modules, and the resulting theorem for every
triple is `MacdonaldFlow.macPair_eq_flowPairing` in
`MacdonaldFlowLatticeFormula`.

## Notation

* s := μ′₂ is the length of the second column of μ and R := |μ| − ℓ(μ).
  Columns are numbered from zero, so λ′_b is the length of column b of λ.
* The triple has excess overlap at level s (`MacdonaldFlow.ExcessOverlap ν lam s`)
  if ν′_b + s < λ′_{b+1} for some b, that is, if the cells of λ/ν in columns b and
  b + 1 have more than s rows in common.
* E_s = (B/A) C_{h,s} is the endpoint factor (`MacdonaldFlow.endpointFactor`), with B/A
  the ratio of the reversed-hook product and the interaction.
* For a word κ, the cleared numerator of κ (`MacdonaldFlow.wordSum`) is the sum,
  over the integer points of the flow polytope, of the edge and block weight of
  κ times the monomial Z^r X^c in the margins at the physical nodes. The Pieri
  sum of κ (`MacdonaldFlow.pieriSum`) is defined in `MacdonaldFlowPieri`.
* w_{μ,κ} (`MacdonaldFlow.inputCoeff`) is the input weight of κ, the coefficient
  of e_{|μ|−|κ|} g_κ in (−1)^{|μ|} J_μ. The cleared numerator 𝒩_s(T)
  (`MacdonaldFlow.clearedNumerator`) is the sum, over the integer points of the
  flow polytope, of the signed edge and block weight times Z^r X^c at the
  physical nodes. Interchanging the sums writes it as the sum over the words κ
  of w_{μ,κ} times the cleared numerator of κ.
* The shift sum (`MacdonaldFlow.shiftSum`) evaluates the product
  D_{κ_1} ⋯ D_{κ_l} of Macdonald difference operators at the source nodes X on a
  function of shift vectors, starting at the zero shift vector. The cleared
  product and the residual strip product (`MacdonaldFlow.clearedProduct` and
  `MacdonaldFlow.stripProduct`) are the two functions of shift vectors used
  here. They are defined in `MacdonaldFlowEndpoint`.

## Main results

* `MacdonaldFlow.ClearedWordIdentity`: the cleared numerator of κ equals the shift
  sum of the cleared product. `MacdonaldFlow.clearedWordIdentity` in
  `MacdonaldFlowKernelClearing` proves it when |κ| ≤ R and κ has at most s rows.
* `MacdonaldFlow.StripShiftIdentity`: the Pieri sum of κ equals B/A times the
  shift sum of the residual strip product. `MacdonaldFlow.stripShiftIdentity` in
  `MacdonaldFlowStripShift` proves it when ν ⊆ λ, k + |ν| = |λ| and |κ| ≤ k.
* `MacdonaldFlow.word_comparison`: if κ has at most s rows, the two identities
  give Pieri sum = E_s · cleared numerator of κ. The step between them is
  `MacdonaldFlow.path_cancellation`.
* `MacdonaldFlow.endpointFactor_overlap` and `MacdonaldFlow.macPair_overlap`: at
  excess overlap at level s, E_s = 0, and G_T = 0 when s = μ′₂, μ is nonempty
  and P is a Macdonald family. The two proofs are independent: a factor of the
  endpoint correction vanishes, and a horizontal strip adds at most one cell to
  each column.
* `MacdonaldFlow.macPair_eq_flowPairing_of_wordComparisons`: if P is a Macdonald
  family and the two identities hold for all words with nonzero input weight
  (`MacdonaldFlow.WordComparisons`), then G_T equals the flow pairing
  (`MacdonaldFlow.flowPairing`).

## Sources

The comparison word by word follows the note `bdd_triple_kernel.md`, §§2–5, on
the unpushed branch `codex/bdd-circular-lattice` (commit `f8eca6e`). The
formula `MacdonaldFlow.flowPairing` is the Proposition of the note
`bdd_flow_precedents.md`, §1, on the same branch (commit `18994f9`). The note
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, sections "Two
sums over the same polytope" and "From edges to shifts", describes the Lean
proof on this branch.
-/

noncomputable section

open Finset YoungDiagram SymFun UnionCorr.Windowing

namespace MacdonaldFlow

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- Excess overlap at level s: for some column b (numbered from zero),
ν′_b + s < λ′_{b+1}. Equivalently, the cells of λ/ν in columns b and b + 1 have
more than s rows in common. For s = μ′₂ and nonempty μ, it implies G_T = 0
(`MacdonaldFlow.macPair_overlap`) and E_s = 0
(`MacdonaldFlow.endpointFactor_overlap`), by separate arguments. It does not imply
that the cleared numerator vanishes. -/
def ExcessOverlap (ν lam : YoungDiagram) (s : ℕ) : Prop :=
  ∃ b, ν.colLen b + s < lam.colLen (b + 1)

/-- If σ′_j plus the number of entries of the list w is less than λ′_j for some
column j, then the horizontal fibre sum (`MacdonaldFlow.horizontalFibre`) for w
starting at σ is zero for every record, since each horizontal strip adds at most
one cell to column j. -/
private theorem horizontalFibre_height {R s : ℕ} (f : Flow (growingColumns ν lam) R s)
    (w : List ℕ) (σ : YoungDiagram) (D : Record (growingColumns ν lam) s) (j : ℕ)
    (h : σ.colLen j + w.length < lam.colLen j) :
    horizontalFibre ν lam f w σ D = 0 := by
  classical
  induction w generalizing σ D with
  | nil =>
    have hn : σ ≠ lam := by rintro rfl; simp at h
    simp [horizontalFibre, hn]
  | cons d w ih =>
    rw [horizontalFibre]
    refine sum_eq_zero fun ρ hρ => ?_
    have hc : ρ.colLen j ≤ σ.colLen j + 1 :=
      MacDual.colLen_le_succ_of_hstrip (mem_filter.mp hρ).2.2 j
    rw [ih ρ _ (by simp only [List.length_cons] at h; omega), mul_zero]

/-- If there is excess overlap at level s and κ has at most s rows, then the Pieri
sum of κ is zero for all k and R. After the vertical strip, column b + 1 is no
longer than column b of ν, and each of the at most s horizontal strips adds at
most one cell to column b + 1. -/
theorem pieriSum_overlap {s : ℕ} (ho : ExcessOverlap ν lam s) (k R : ℕ)
    (κ : YoungDiagram) (hk : κ.length ≤ s) : pieriSum ν lam k R s κ = 0 := by
  classical
  obtain ⟨b, hb⟩ := ho
  unfold pieriSum latticeSum pieriWeight
  refine sum_eq_zero fun f _ => mul_eq_zero_of_right _ (sum_eq_zero fun σ hσ => ?_)
  have hv : ∀ i, σ.rowLen i ≤ ν.rowLen i + 1 := (mem_filter.mp hσ).2.2
  have hc : σ.colLen (b + 1) ≤ ν.colLen b := by
    by_contra! h
    have hi := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
    have hn : ¬ b < ν.rowLen (ν.colLen b) := fun h' =>
      (lt_irrefl _) (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h'))
    have := hv (ν.colLen b)
    omega
  have ht : σ.colLen (b + 1) + κ.rowLens.length < lam.colLen (b + 1) := by
    rw [length_rowLens]
    unfold YoungDiagram.length at hk
    omega
  rw [horizontalFibre_height _ _ _ _ _ ht, mul_zero]

/-- If P is a Macdonald family, μ is nonempty and there is excess overlap at level
μ′₂, then G_T = 0. -/
theorem macPair_overlap (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.length)
    (ho : ExcessOverlap ν lam (μ.colLen 1)) : macPair macQ macT P μ ν lam = 0 := by
  rw [macPair_eq_sum_pieri hP hm]
  refine sum_eq_zero fun κ hκ => ?_
  rw [pieriSum_overlap ho _ _ _ (mem_words.mp hκ).2, mul_zero]

/-- If ν′_b < λ′_b, then column b meets λ/ν, so it is the i-th such column for
some i. -/
theorem exists_column {b : ℕ} (hb : ν.colLen b < lam.colLen b) :
    ∃ i, column ν lam i = b := by
  change b ∈ Set.range ⇑((colsOf (skew ν lam)).orderEmbOfFin rfl)
  rw [range_orderEmbOfFin]
  exact mem_colsOf_skew.mpr hb

/-- If there is excess overlap at level s, then E_s = 0. With the overlap at
columns b and b + 1, the numerator of the correction at the sink of column b
and the source of column b + 1 has a zero factor at level
λ′_{b+1} − ν′_b − 1. -/
theorem endpointFactor_overlap {s : ℕ} (ho : ExcessOverlap ν lam s) : endpointFactor ν lam s = 0 := by
  obtain ⟨b, hb⟩ := ho
  have hν := ν.colLen_anti b (b + 1) (by omega)
  have hlam := lam.colLen_anti b (b + 1) (by omega)
  obtain ⟨i, hi⟩ := exists_column (ν := ν) (lam := lam) (b := b) (by omega)
  obtain ⟨j, hj⟩ := exists_column (ν := ν) (lam := lam) (b := b + 1) (by omega)
  let p := lam.colLen (b + 1) - ν.colLen b - 1
  have hp : p ∈ Ico s (height ν lam j) := by
    rw [mem_Ico, height, hj]
    unfold p
    omega
  have hz : 1 - u ^ p * (Znode ν lam i * Xnode ν lam j) = 0 := by
    unfold Znode Xnode u
    rw [hi, hj, inv_pow, sub_eq_zero]
    have ht := macT_ne_zero
    have hq := macQ_ne_zero
    rw [show lam.colLen (b + 1) = p + (ν.colLen b + 1) by unfold p; omega, pow_add]
    field_simp
    exact (pow_add macT p _).symm
  unfold endpointFactor
  apply mul_eq_zero_of_right
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
  rw [correction, prod_eq_zero hp hz, zero_div]

/-- If P is a Macdonald family, μ is nonempty and there is excess overlap at level
μ′₂, then G_T equals E_s · 𝒩_s(T) (`MacdonaldFlow.endpointSum`), since both are
zero. -/
theorem macPair_eq_endpointSum_overlap (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.length)
    (ho : ExcessOverlap ν lam (μ.colLen 1)) :
    macPair macQ macT P μ ν lam = endpointSum P μ ν lam := by
  rw [macPair_overlap hP hm ho, endpointSum, endpointFactor_overlap ho, zero_mul]

/-- The cleared word identity for κ: the cleared numerator of κ
(`MacdonaldFlow.wordSum`) equals the shift sum of the cleared product for
capacity s, starting at the zero shift vector. `MacdonaldFlow.clearedWordIdentity`
proves it when |κ| ≤ R and κ has at most s rows. -/
def ClearedWordIdentity (ν lam : YoungDiagram) (R s : ℕ) (κ : YoungDiagram) : Prop :=
  wordSum ν lam R s κ = shiftSum (Xnode ν lam) (clearedProduct ν lam s) κ.rowLens 0

/-- The strip shift identity for κ: the Pieri sum of κ equals B/A times the shift
sum of the residual strip product, starting at the zero shift vector.
`MacdonaldFlow.stripShiftIdentity` proves it when ν ⊆ λ, k + |ν| = |λ| and
|κ| ≤ k, including the empty word. -/
def StripShiftIdentity (ν lam : YoungDiagram) (k R s : ℕ) (κ : YoungDiagram) : Prop :=
  pieriSum ν lam k R s κ =
    endpointB ν lam / endpointA ν lam *
      shiftSum (Xnode ν lam) (stripProduct ν lam) κ.rowLens 0

/-- If κ has at most s rows and both word identities hold for κ, then the Pieri
sum of κ equals E_s times the cleared numerator of κ.
`MacdonaldFlow.path_cancellation` relates the two shift sums, without dividing
by E_s, so the statement includes excess overlap. Both sides are sums over all
integer points of the flow polytope. -/
theorem word_comparison {k R s : ℕ} {κ : YoungDiagram} (hk : κ.length ≤ s)
    (hc : ClearedWordIdentity ν lam R s κ) (hp : StripShiftIdentity ν lam k R s κ) :
    pieriSum ν lam k R s κ = endpointFactor ν lam s * wordSum ν lam R s κ := by
  rw [show pieriSum _ _ _ _ _ _ = _ from hp, show wordSum _ _ _ _ _ = _ from hc,
    path_cancellation ν lam s κ hk]

open Classical in
/-- The edge and block formula for the integral Macdonald pairing. For empty μ it
is j_λ = ⟨J_λ, J_λ⟩ if ν = λ and 0 otherwise. For nonempty μ it is
E_s · 𝒩_s(T), the endpoint factor times the cleared numerator
(`MacdonaldFlow.endpointSum`), if |μ| + |ν| = |λ| and ν ⊆ λ, and 0 otherwise.
The second case includes excess overlap, where E_s = 0. `MacdonaldFlow.macPair_eq_flowPairing`
proves that it equals G_T. -/
def flowPairing (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : QQt :=
  if μ.length = 0 then (if ν = lam then macNorm macQ macT lam else 0)
  else if μ.size + ν.size = lam.size ∧ ν ≤ lam then endpointSum P μ ν lam
  else 0

/-- The word comparisons for the triple and P: if μ is nonempty,
|μ| + |ν| = |λ|, ν ⊆ λ and there is no excess overlap at level μ′₂, then both
word identities hold for every word κ with |κ| ≤ |μ| − ℓ(μ), at most μ′₂ rows
and nonzero input weight w_{μ,κ}. -/
def WordComparisons (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : Prop :=
  0 < μ.length → μ.size + ν.size = lam.size → ν ≤ lam → ¬ ExcessOverlap ν lam (μ.colLen 1) →
    ∀ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ ≠ 0 →
      ClearedWordIdentity ν lam (μ.size - μ.length) (μ.colLen 1) κ ∧
      StripShiftIdentity ν lam μ.size (μ.size - μ.length) (μ.colLen 1) κ

/-- If P is a Macdonald family and the word comparisons hold for the triple, then
G_T equals the flow pairing (`MacdonaldFlow.flowPairing`). Orthogonality, the Pieri containment
condition and the vanishing at excess overlap give the cases not covered by the
word comparisons. This reduces the formula of the note `bdd_flow_precedents.md`,
§1, Proposition, on the unpushed branch `codex/bdd-circular-lattice` (commit
`18994f9`), to the word identities. `MacdonaldFlow.macPair_eq_flowPairing` proves
the formula without the hypothesis. -/
theorem macPair_eq_flowPairing_of_wordComparisons (hP : IsMacdonaldP macQ macT P)
    (hc : WordComparisons P μ ν lam) :
    macPair macQ macT P μ ν lam = flowPairing P μ ν lam := by
  classical
  unfold flowPairing
  by_cases hm : μ.length = 0
  · rw [ite_eq_left hm, macPair_empty hP hm]
  rw [ite_eq_right hm]
  split_ifs with hd
  · have hpos := Nat.pos_of_ne_zero hm
    by_cases ho : ExcessOverlap ν lam (μ.colLen 1)
    · exact macPair_eq_endpointSum_overlap hP hpos ho
    rw [macPair_eq_sum_pieri hP hpos, endpointSum_eq_sum_words]
    refine sum_congr rfl fun κ hκ => ?_
    by_cases hz : inputCoeff P μ κ = 0
    · rw [hz, zero_mul, zero_mul]
    obtain ⟨he, hp⟩ := hc hpos hd.1 hd.2 ho κ hκ hz
    rw [word_comparison (mem_words.mp hκ).2 he hp]
  · by_cases hs : μ.size + ν.size = lam.size
    · rw [macPair_eq_sum_pieri hP (Nat.pos_of_ne_zero hm)]
      refine sum_eq_zero fun κ _ => ?_
      rw [pieriSum_vanish (ν := ν) (lam := lam) (fun h => hd ⟨hs, h⟩), mul_zero]
    · exact macPair_eq_zero_of_size_ne hP hs

end MacdonaldFlow
