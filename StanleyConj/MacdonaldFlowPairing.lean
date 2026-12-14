import StanleyConj.MacdonaldFlowEndpoint
import StanleyConj.MacdonaldFlowPieri

/-!
# Comparison with the cleared flow kernel

In *A lattice sum for every integral Macdonald pairing*,
`f8eca6e:notes/bdd_triple_kernel.md`, §§2–5, the comparison is made
word by word. We isolate two finite identities, the passage from the
edge expansion to the cleared difference operators and the evaluation
of the residual shifts by Pieri. The cancellation between them is
`path_cancellation`. The proofs of the two identities are
`MacdonaldFlow.clearedWordIdentity` in `MacdonaldFlowKernelClearing`
and `MacdonaldFlow.stripShiftIdentity` in `MacdonaldFlowStripShift`.
The resulting all-triples theorem is `MacdonaldFlow.macPair_eq_flowPairing`.

An excessive overlap is treated independently. Each horizontal step can
add at most one box in a column. On the kernel side the physical overlap
makes a numerator in the endpoint correction vanish.
-/

noncomputable section

open Finset YoungDiagram SymFun UnionCorr.Windowing

namespace MacdonaldFlow

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- Two consecutive physical columns overlap in more than s rows.
With zero-based columns, the test at b is `ν.colLen b + s < λ.colLen (b+1)`.
For s = μ′₂ this forces vanishing of the pairing and of the endpoint
factor by separate arguments. It does not justify cancelling that
factor to deduce vanishing of the cleared numerator. -/
def ExcessOverlap (ν lam : YoungDiagram) (s : ℕ) : Prop :=
  ∃ b, ν.colLen b + s < lam.colLen (b + 1)

/-- Each horizontal step can increase a fixed column by at most one. -/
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

/-- After a vertical step, column b+1 cannot be higher than the old
column b. Subsequent horizontal steps can fill at most one row each. -/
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

/-- Excess overlap forces the norm-cleared Macdonald pairing to vanish. -/
theorem macPair_overlap (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.length)
    (ho : ExcessOverlap ν lam (μ.colLen 1)) : macPair macQ macT P μ ν lam = 0 := by
  rw [macPair_eq_sum_pieri hP hm]
  refine sum_eq_zero fun κ hκ => ?_
  rw [pieriSum_overlap ho _ _ _ (mem_words.mp hκ).2, mul_zero]

/-- Every growing column occurs in the sorted list of endpoint labels. -/
theorem exists_column {b : ℕ} (hb : ν.colLen b < lam.colLen b) :
    ∃ i, column ν lam i = b := by
  change b ∈ Set.range ⇑((colsOf (skew ν lam)).orderEmbOfFin rfl)
  rw [range_orderEmbOfFin]
  exact mem_colsOf_skew.mpr hb

/-- For an overlap longer than s, the numerator at the adjacent lattice
box vanishes at level λ'_{b+1} − ν'_b − 1. -/
theorem prefactor_overlap {s : ℕ} (ho : ExcessOverlap ν lam s) : prefactor ν lam s = 0 := by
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
  unfold prefactor
  apply mul_eq_zero_of_right
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
  rw [correction, prod_eq_zero hp hz, zero_div]

/-- The two finite expressions agree without further hypotheses when the
overlap bound fails. Both vanish for independent reasons. -/
theorem macPair_eq_endpointSum_overlap (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.length)
    (ho : ExcessOverlap ν lam (μ.colLen 1)) :
    macPair macQ macT P μ ν lam = endpointSum P μ ν lam := by
  rw [macPair_overlap hP hm ho, endpointSum, prefactor_overlap ho, zero_mul]

/-- Comparison of the cleared edge sum for one word with the finite
difference-operator expansion (6). `MacdonaldFlow.clearedWordIdentity`
proves it for every word whose size and length fit R and s. -/
def ClearedWordIdentity (ν lam : YoungDiagram) (R s : ℕ) (κ : YoungDiagram) : Prop :=
  wordSum ν lam R s κ = pathSum (Xnode ν lam) (clearedProduct ν lam s) κ.rowLens 0

/-- Comparison between the residual strip shift and the mixed Pieri chain.
For nested endpoints of size difference k and words of size at most k,
`MacdonaldFlow.stripShiftIdentity` proves this including the empty word. -/
def StripShiftIdentity (ν lam : YoungDiagram) (k R s : ℕ) (κ : YoungDiagram) : Prop :=
  pieriSum ν lam k R s κ =
    endpointB ν lam / endpointA ν lam *
      pathSum (Xnode ν lam) (stripProduct ν lam) κ.rowLens 0

/-- For κ of length at most s, the two word identities imply that the
Pieri sum equals Eₛ times the edge sum of κ. The common intermediate
object is the shift recursion. `path_cancellation` changes its terminal
factor at the physical nodes and remains valid at excess overlap.
This comparison is after summing over flows of the word. -/
theorem word_comparison {k R s : ℕ} {κ : YoungDiagram} (hk : κ.length ≤ s)
    (hc : ClearedWordIdentity ν lam R s κ) (hp : StripShiftIdentity ν lam k R s κ) :
    pieriSum ν lam k R s κ = prefactor ν lam s * wordSum ν lam R s κ := by
  rw [show pieriSum _ _ _ _ _ _ = _ from hp, show wordSum _ _ _ _ _ = _ from hc,
    path_cancellation ν lam s κ hk]

open Classical in
/-- The edge and block formula for the integral Macdonald pairing.
When μ is empty, orthogonality gives the norm at ν = λ and zero
otherwise. For nonempty μ, use `endpointSum` if |μ| + |ν| = |λ|
and ν ⊆ λ, and zero otherwise. The valid branch includes excess
overlap, where the endpoint factor vanishes. See
`MacdonaldFlow.macPair_eq_flowPairing` for the proof. -/
def flowPairing (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : QQt :=
  if μ.length = 0 then (if ν = lam then macNorm macQ macT lam else 0)
  else if μ.size + ν.size = lam.size ∧ ν ≤ lam then endpointSum P μ ν lam
  else 0

/-- The two comparisons are required only on words of nonzero input
coefficient, at matching sizes with containment and no excess overlap. -/
def WordComparisons (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : Prop :=
  0 < μ.length → μ.size + ν.size = lam.size → ν ≤ lam → ¬ ExcessOverlap ν lam (μ.colLen 1) →
    ∀ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ ≠ 0 →
      ClearedWordIdentity ν lam (μ.size - μ.length) (μ.colLen 1) κ ∧
      StripShiftIdentity ν lam μ.size (μ.size - μ.length) (μ.colLen 1) κ

/-- Reduce the all-triples formula of `18994f9:notes/bdd_flow_precedents.md`,
§1, to the two word comparisons for terms of nonzero input coefficient.
Orthogonality, containment and vanishing at excess overlap handle the
other cases. `MacdonaldFlow.macPair_eq_flowPairing` discharges the word
hypotheses for every Macdonald family. -/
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
