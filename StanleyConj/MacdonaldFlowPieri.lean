import StanleyConj.MacdonaldFlowWeights

/-!
# The Pieri evaluation of the integral Macdonald pairing on the flow polytope

This module writes the integral Macdonald pairing G_T = ⟨J_μ J_ν, J_λ⟩_{q,t} of
every triple T = (μ, ν; λ) as a sum of weights over the integer points of the
flow polytope (`MacdonaldFlow.macPair_eq_pieri_latticeSum`). The weights are
sums over chains of Young diagrams from ν to λ given by the Pieri formulas.
This is the first of the two sums over the flow polytope. The second, the
cleared numerator, uses the edge and block weights of `MacdonaldFlowWeights`
(see `MacdonaldFlow.macPair_eq_flowPairing`).

## Notation

* P is a family of Macdonald polynomials over ℚ(q, t), J_ρ := c_ρ P_ρ is the
  integral form, c_ρ and c′_ρ are the products of the lower hooks 1 − q^a t^{l+1}
  and of the upper hooks 1 − q^{a+1} t^l over the cells of ρ, with arm a and
  leg l, and ⟨·,·⟩ is the Macdonald scalar product.
* n is the number of columns of λ that meet λ/ν, R := |μ| − ℓ(μ) and s := μ′₂,
  the length of the second column of μ.
* For a word κ (a partition with |κ| ≤ R and at most s rows) and k := |μ|, the
  mixed word is e_{k−|κ|} g_κ (`MacdonaldFlow.mixedWord`), as in
  `MacdonaldFlowInput`. The input weight w_{μ,κ} (`MacdonaldFlow.inputCoeff`) is
  the coefficient of e_{k−|κ|} g_κ in (−1)^k J_μ.
* A record D (`MacdonaldFlow.Record n s`) assigns to each column j of λ meeting
  λ/ν and each level a < s a bit D(j, a). Its flow (`MacdonaldFlow.recordFlow`)
  has value 1 on the direct edge from source j to sink j at level a when D(j, a)
  is set, and value 0 on all other edges.
* For a list w of sizes, a diagram σ, a record D and an integer forward vector
  f, the horizontal fibre sum (`MacdonaldFlow.horizontalFibre`) is the sum of
  the products of horizontal Pieri coefficients over the chains of horizontal
  strips of the sizes in w from σ to λ whose completed record has flow f, times
  c′_λ.

## Main results

* `MacdonaldFlow.recordFlow_mem`: the flow of every record is an integer point
  of the flow polytope.
* `MacdonaldFlow.pieriWeight` is the Pieri weight of a mixed word at an integer
  forward vector f. Multiply J_ν by e_{k−|κ|} by the vertical Pieri formula, and
  then by g_{κ_1}, g_{κ_2}, … by the horizontal Pieri formula. Each chain of
  diagrams ending at λ contributes its product of Pieri coefficients times c′_λ,
  c_ν and (−1)^k, at the flow of the record of the columns that grow in its
  horizontal steps.
* `MacdonaldFlow.pieriSum_eq`: if P is a Macdonald family and |κ| < k, the sum
  of the Pieri weights of the mixed word over the flow polytope is
  (−1)^k ⟨e_{k−|κ|} g_κ J_ν, J_λ⟩.
* `MacdonaldFlow.macPair_eq_sum_pieri` and `MacdonaldFlow.macPair_empty`: for a
  Macdonald family P and nonempty μ, G_T is the sum over words κ of the input
  weight w_{μ,κ} times the Pieri sum of κ. For empty μ, G_T is j_λ = ⟨J_λ, J_λ⟩ if ν = λ and 0
  otherwise.
* `MacdonaldFlow.macPair_eq_pieri_latticeSum`: for every triple and every
  Macdonald family, G_T is the sum of the signed Pieri weight
  (`MacdonaldFlow.signedPieriWeight`) over the integer points of the flow
  polytope.
* `MacdonaldFlow.pieriSum_vanish`: if ν ⊄ λ, every Pieri sum is zero.

The Pieri weights are supported on the flows of records, and they depend on ν
and λ. A general integer point of the flow polytope is not the flow of a record.
The equality with the cleared numerator holds only for the total sums.

## Sources

Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995),
VI (6.19), pp. 338–339, for the norm ⟨P_λ, P_λ⟩ = c′_λ/c_λ, and VI (6.24)(i)
and (iv), pp. 340–341, for the horizontal and vertical Pieri formulas, through
`macdonald1995_vi_eq_6_19_norm_formula_holds`,
`macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds` and
`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`. The levels of a record
number the horizontal steps backwards from λ, as in the note `bdd_shifts.md`,
§2, on the unpushed branch `codex/bdd-circular-lattice` (commit `e8b6749`).
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence EnumerativeCombinatorics

namespace MacdonaldFlow

variable {n R s : ℕ}

/-- A record: one bit for each source j and each level a < s. For a chain of
horizontal strips, the bit says whether the j-th column of λ meeting λ/ν grows
at the step with level a. The levels number the steps backwards from the
output. -/
abbrev Record (n s : ℕ) := Fin n → Fin s → Bool

/-- The flow of a record D: value 1 on the direct edge from source j to sink j at
level a if D(j, a) is set, and value 0 on every other forward edge. It uses no
intermediate vertex. `MacdonaldFlow.recordFlow_mem` shows that it is an integer
point of the flow polytope for every record, whether or not the record comes
from a chain of diagrams. -/
def recordFlow (D : Record n s) : Flow n R s
  | .inr (.inr (.inr (j, i, a))) => if j = i ∧ D j a then 1 else 0
  | _ => 0

/-- The return table of a record D: the entry at (sink i, source j) is zero for
i ≠ j, and for i = j it is the number of levels a with D(j, a) set. -/
def recordTable (D : Record n s) (r : Return n) : ℤ :=
  ∑ a : Fin s, if r.2 = r.1 ∧ D r.2 a then 1 else 0

/-- For every record D, the flow of D is an integer point of the flow polytope
(`MacdonaldFlow.flows n R s`). The return table of D
(`MacdonaldFlow.recordTable`) completes it to a feasible circulation, since each
entry of the table is at most s. -/
theorem recordFlow_mem (D : Record n s) : recordFlow D ∈ flows n R s := by
  rw [mem_flows, mem_latticePoints_iff]
  refine ⟨recordTable D, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [Fintype.sum_sum_type]
    have hd (j i : Fin n) :
        (∑ a : Fin s, intVec (Sum.elim (recordFlow D : Flow n R s) (recordTable D))
            (.inl (direct j i a)) *
          (p (.inl j) - p (.inr (.inr i)))) =
        -(↑(recordTable D (i, j)) * (p (.inr (.inr i)) - p (.inl j))) := by
      simp only [intVec, Sum.elim_inl, direct, recordFlow, recordTable, Int.cast_sum,
        ← sum_mul]
      ring
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, graph, intVec, Sum.elim_inl,
      Sum.elim_inr, recordFlow, Int.cast_zero, zero_mul, sum_const_zero, zero_add]
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_eq_zero fun j _ => eq_neg_iff_add_eq_zero.mp (hd j i)
  · rintro ((a | b | c | d) | r)
    · simp [intVec, recordFlow]
    · simp [intVec, recordFlow]
    · simp [intVec, recordFlow]
    · simp [intVec, recordFlow]
      split <;> norm_num
    · simp only [intVec, Sum.elim_inr, recordTable, Int.cast_sum]
      exact sum_nonneg fun _ _ => by split <;> norm_num
  · intro j i a
    simp [intVec, direct, recordFlow]
    split <;> norm_num
  · intro r
    simp only [intVec, Sum.elim_inr, recordTable, Int.cast_sum]
    calc
      _ ≤ ∑ _ : Fin s, (1 : ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
      _ = _ := by simp

/-- Update a record at level a for a horizontal step from σ to ρ. For each j, let
b be the j-th column of λ that meets λ/ν. The bit of j at level a is set exactly
when column b of ρ is longer than column b of σ. Bits at other levels are
unchanged, and if a ≥ s the record is unchanged. -/
def recordStep (ν lam σ ρ : YoungDiagram) (a : ℕ)
    (D : Record (growingColumns ν lam) s) : Record (growingColumns ν lam) s :=
  fun j p => if p.val = a then decide (σ.colLen (column ν lam j) < ρ.colLen (column ν lam j))
    else D j p

/-- The upper hook product c′_λ, the product of 1 − q^{a+1} t^l over the cells of
λ, with arm a and leg l. -/
def upper (lam : YoungDiagram) : QQt := ∏ c ∈ lam.cells, macUpper macQ macT lam c

open Classical in
/-- The horizontal fibre sum: the sum, over chains of horizontal strips of the
sizes in the list w starting at σ, of the product of the horizontal Pieri
coefficients, restricted to chains that end at λ and whose completed record has
flow f. The record starts at D, and the step from σ to ρ with remaining list w′
is recorded at level |w′|. A chain that satisfies both conditions also
contributes the factor c′_λ. -/
def horizontalFibre (ν lam : YoungDiagram) (f : Flow (growingColumns ν lam) R s) :
    List ℕ → YoungDiagram → Record (growingColumns ν lam) s → QQt
  | [], σ, D =>
      if σ = lam then (if recordFlow D = f then upper lam else 0) else 0
  | d :: w, σ, D =>
      ∑ ρ ∈ hStrips σ d, hPieriCoeff σ ρ *
        horizontalFibre ν lam f w ρ (recordStep ν lam σ ρ w.length D)

variable {P : YoungDiagram → SymFun QQt}

/-- ⟨P_σ, J_λ⟩ is c′_λ if σ = λ and 0 otherwise. -/
private theorem pair_monic (hP : IsMacdonaldP macQ macT P) (σ lam : YoungDiagram) :
    macForm macQ macT (P σ) (macJ macQ macT P lam) =
      (by classical exact if σ = lam then upper lam else 0 : QQt) := by
  classical
  rw [macJ, macForm_smul_right]
  by_cases he : σ = lam
  · subst σ
    rw [ite_eq_left rfl, macdonald1995_vi_eq_6_19_norm_formula_holds P hP]
    exact mul_div_cancel₀ _ (macC_ne_zero lam)
  · rw [ite_eq_right he, hP.orthogonal _ _ he, mul_zero]

/-- If every part of w is positive, then for every initial record the sum of the
horizontal fibre sums for w starting at σ over the integer points of the flow
polytope is ⟨P_σ g_w, J_λ⟩, where g_w is the product of the g_m over the parts
m of w. -/
theorem sum_horizontalFibre (hP : IsMacdonaldP macQ macT P)
    (ν lam : YoungDiagram) (R : ℕ) (w : List ℕ) (σ : YoungDiagram)
    (D : Record (growingColumns ν lam) s) (hw : ∀ d ∈ w, 0 < d) :
    ∑ f ∈ flows (growingColumns ν lam) R s, horizontalFibre ν lam f w σ D =
      macForm macQ macT (P σ * horizontal w) (macJ macQ macT P lam) := by
  classical
  induction w generalizing σ D with
  | nil =>
    rw [show horizontal [] = 1 by simp [horizontal], mul_one, pair_monic hP]
    by_cases he : σ = lam
    · simp only [horizontalFibre, he, ite_true, sum_ite_eq, recordFlow_mem]
    · simp [horizontalFibre, he]
  | cons d w ih =>
    have hd := hw d (by simp)
    have hw' : ∀ a ∈ w, 0 < a := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    simp only [horizontalFibre]
    rw [sum_comm, show horizontal (d :: w) = gFun macQ macT d * horizontal w by simp [horizontal],
      ← mul_assoc, macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds P hP σ d hd, sum_mul]
    simp only [smul_mul_assoc, macForm_sum_smul_left']
    refine sum_congr rfl fun ρ _ => ?_
    rw [← mul_sum, ih _ _ hw']

/-- The Pieri weight of the mixed word e_{k−|κ|} g_κ at an integer forward vector
f. Sum over chains that add a vertical strip of size k − |κ| to ν and then
horizontal strips of sizes κ_1, κ_2, …, end at λ, and have record flow f. Each
chain contributes its product of Pieri coefficients times c′_λ. Multiply the
sum by c_ν and (−1)^k. The weight is zero unless f is the flow of a record. -/
def pieriWeight (ν lam : YoungDiagram) (k : ℕ) (κ : YoungDiagram)
    (f : Flow (growingColumns ν lam) R s) : QQt :=
  (-1) ^ k * macC macQ macT ν *
    ∑ σ ∈ vStrips ν (k - κ.size), vPieriCoeff ν σ *
      horizontalFibre ν lam f κ.rowLens σ (fun _ _ => false)

/-- The Pieri sum of one mixed word: the sum of its Pieri weight over the integer
points of the flow polytope. -/
def pieriSum (ν lam : YoungDiagram) (k R s : ℕ) (κ : YoungDiagram) :=
  latticeSum (pieriWeight (R := R) (s := s) ν lam k κ)

/-- If P is a Macdonald family and |κ| < k, then the Pieri sum of the mixed word is
(−1)^k ⟨e_{k−|κ|} g_κ J_ν, J_λ⟩. The proof applies the vertical and horizontal
Pieri formulas. -/
theorem pieriSum_eq (hP : IsMacdonaldP macQ macT P)
    (ν lam : YoungDiagram) (k R s : ℕ) (κ : YoungDiagram) (hk : κ.size < k) :
    pieriSum ν lam k R s κ = (-1) ^ k *
      macForm macQ macT (mixedWord k κ * macJ macQ macT P ν) (macJ macQ macT P lam) := by
  have hmul : mixedWord k κ * macJ macQ macT P ν =
      macC macQ macT ν • ((P ν * eFun (k - κ.size)) * horizontal κ.rowLens) := by
    rw [mixedWord, macJ, mul_smul_comm]
    congr 1
    ring
  rw [hmul, macForm_smul_left, macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds P hP ν _
    (by omega), sum_mul]
  simp only [smul_mul_assoc, macForm_sum_smul_left']
  unfold pieriSum latticeSum pieriWeight
  rw [← mul_sum, sum_comm, ← mul_assoc]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_sum, sum_horizontalFibre hP _ _ _ _ _ _ κ.pos_of_mem_rowLens]

/-- If μ is nonempty and κ has |κ| ≤ |μ| − ℓ(μ) and at most μ′₂ rows, then
|κ| < |μ|. -/
theorem word_size_lt {μ κ : YoungDiagram} (hm : 0 < μ.length)
    (hκ : κ ∈ words (μ.size - μ.length) (μ.colLen 1)) : κ.size < μ.size := by
  have := (mem_words.mp hκ).1
  have := μ.length_le_size
  omega

/-- If P is a Macdonald family and μ is nonempty, then G_T is the sum over words κ
of the input weight w_{μ,κ} (`MacdonaldFlow.inputCoeff`) times the Pieri sum of
the mixed word e_{|μ|−|κ|} g_κ. The proof uses the first-column expansion
`MacdonaldFlow.input_expansion`. -/
theorem macPair_eq_sum_pieri (hP : IsMacdonaldP macQ macT P)
    {μ : YoungDiagram} (hm : 0 < μ.length) (ν lam : YoungDiagram) :
    macPair macQ macT P μ ν lam =
      ∑ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ *
        pieriSum ν lam μ.size (μ.size - μ.length) (μ.colLen 1) κ := by
  have hs : ((-1 : QQt) ^ μ.size) * (-1) ^ μ.size = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have h : macJ macQ macT P μ =
      ((-1 : QQt) ^ μ.size) •
        ∑ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ • mixedWord μ.size κ := by
    rw [← input_expansion hP hm, smul_smul, hs, one_smul]
  rw [macPair, h, smul_mul_assoc, macForm_smul_left, sum_mul]
  simp only [smul_mul_assoc, macForm_sum_smul_left', mul_sum]
  refine sum_congr rfl fun κ hκ => ?_
  rw [pieriSum_eq hP _ _ _ _ _ _ (word_size_lt hm hκ), mul_left_comm]

/-- J_∅ = 1. -/
private theorem empty_J (hP : IsMacdonaldP macQ macT P) {μ : YoungDiagram}
    (hm : μ.length = 0) : macJ macQ macT P μ = 1 := by
  have hz : μ.size = 0 := by rw [size_eq_sum_rowLen, hm]; simp
  have hc : μ.cells = ∅ := card_eq_zero.mp hz
  have hb : μ = ⊥ := YoungDiagram.ext hc
  rw [macJ, macC, hc, prod_empty, one_smul, hb]
  apply toPoly_injective_of_homogeneous (n := 0) (N := 0) le_rfl
  · simpa [size_bot'] using hP.homogeneous ⊥
  · exact MvPolynomial.isWeightedHomogeneous_one QQt _
  · rw [MacPieri.toPoly_P_bot hP, map_one]

open Classical in
/-- If μ is empty, then G_T is j_λ = ⟨J_λ, J_λ⟩ when ν = λ and 0 otherwise. -/
theorem macPair_empty (hP : IsMacdonaldP macQ macT P) {μ : YoungDiagram}
    (hm : μ.length = 0) (ν lam : YoungDiagram) :
    macPair macQ macT P μ ν lam = if ν = lam then macNorm macQ macT lam else 0 := by
  classical
  rw [macPair, empty_J hP hm, one_mul]
  by_cases he : ν = lam
  · subst ν
    rw [ite_eq_left rfl, macJ, macForm_smul_left]
    change macC macQ macT lam * macForm macQ macT (P lam) (macJ macQ macT P lam) = _
    rw [pair_monic hP, ite_eq_left rfl, macNorm, prod_mul_distrib, mul_comm]
    rfl
  · rw [ite_eq_right he, macJ_orthogonal hP he]

open Classical in
/-- The Pieri weight of the triple at an integer forward vector f. For nonempty μ
it is the sum over words κ of w_{μ,κ} times the Pieri weight of the mixed word
e_{|μ|−|κ|} g_κ at f. For empty μ it is j_λ at f = 0 when ν = λ, and 0
otherwise. It includes the normalizations c_ν and c′_λ, so no monomial in the
margins is multiplied in. -/
def signedPieriWeight (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (f : TripleForward μ ν lam → ℤ) : QQt :=
  if μ.length = 0 then
    if f = 0 then (if ν = lam then macNorm macQ macT lam else 0) else 0
  else
    ∑ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ *
      pieriWeight ν lam μ.size κ f

/-- For every Macdonald family P and every triple, G_T is the sum of the signed
Pieri weight (`MacdonaldFlow.signedPieriWeight`) over the integer points of the
flow polytope.
There is no hypothesis on sizes or containment. For nonempty μ this is
`MacdonaldFlow.macPair_eq_sum_pieri`, and for empty μ it is
`MacdonaldFlow.macPair_empty` with the weight placed at the zero flow.
`MacdonaldFlow.macPair_eq_flowPairing` gives a second sum over the same points,
with the edge and block weights. -/
theorem macPair_eq_pieri_latticeSum (hP : IsMacdonaldP macQ macT P) (μ ν lam : YoungDiagram) :
    macPair macQ macT P μ ν lam = latticeSum (signedPieriWeight P μ ν lam) := by
  classical
  unfold latticeSum signedPieriWeight
  by_cases hm : μ.length = 0
  · have hz (n R s : ℕ) : (0 : Flow n R s) ∈ flows n R s := by
      rw [mem_flows]
      change intVec 0 ∈ polytope n R s
      simpa [show intVec (0 : Flow n R s) = 0 by ext i; simp [intVec]] using zero_mem n R s
    rw [macPair_empty hP hm]
    simp only [ite_eq_left hm, sum_ite_eq', hz, ite_true]
  · simp only [ite_eq_right hm]
    rw [macPair_eq_sum_pieri hP (Nat.pos_of_ne_zero hm), sum_comm (s := flows _ _ _)]
    simp only [pieriSum, latticeSum, mul_sum]

/-- If σ ⊄ λ, then the horizontal fibre sum starting at σ vanishes, since every
diagram of a chain of horizontal strips from σ contains σ. -/
private theorem horizontalFibre_vanish (ν lam : YoungDiagram)
    (f : Flow (growingColumns ν lam) R s) (w : List ℕ) (σ : YoungDiagram)
    (D : Record (growingColumns ν lam) s) (hn : ¬ σ ≤ lam) :
    horizontalFibre ν lam f w σ D = 0 := by
  classical
  induction w generalizing σ D with
  | nil => simp [horizontalFibre, show σ ≠ lam from fun h => hn h.le]
  | cons d w ih =>
    rw [horizontalFibre]
    refine sum_eq_zero fun ρ hρ => ?_
    have hle : σ ≤ ρ := (mem_filter.mp hρ).2.1
    rw [ih _ _ (fun h => hn (hle.trans h)), mul_zero]

/-- If ν ⊄ λ, then the Pieri sum of every mixed word is zero. -/
theorem pieriSum_vanish {ν lam : YoungDiagram} (hn : ¬ ν ≤ lam) (k R s : ℕ) (κ : YoungDiagram) :
    pieriSum ν lam k R s κ = 0 := by
  classical
  unfold pieriSum latticeSum pieriWeight
  refine sum_eq_zero fun f _ => ?_
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun σ hσ => ?_
  have hle : ν ≤ σ := (mem_filter.mp hσ).2.1
  rw [horizontalFibre_vanish _ _ _ _ _ _ (fun h => hn (hle.trans h)), mul_zero]

end MacdonaldFlow
