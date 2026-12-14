import StanleyConj.MacdonaldFlowWeights

/-!
# Signed Pieri sums on the direct edges

This module evaluates the first-column words by Macdonald, *Symmetric
Functions and Hall Polynomials*, 2nd ed. (1995), VI (6.19), pp. 338–339,
and (6.24)(i),(iv), pp. 340–341. We apply the vertical generator first,
then the horizontal generators. The order of the latter is reversed when
reading the growing columns backwards from the output, as in
`e8b6749:notes/bdd_shifts.md`, §2.

A horizontal strip uses a subset of growing columns. Record its subset
by the diagonal direct edges of one level. The reverse edges complete
these records to integral circulations. The resulting signed Pieri sum
gives an independent evaluation on the same finite domain as the cleared
kernel. Its weights depend on the two endpoint diagrams.
`MacdonaldFlow.macPair_eq_flowPairing` evaluates the pairing with the
edge and block weights instead. The comparison is between sums. A
general forward flow need not encode a Pieri chain.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence EnumerativeCombinatorics

namespace MacdonaldFlow

variable {n R s : ℕ}

/-- A binary record of columns used at each horizontal step, numbered
backwards from the output. -/
abbrev Record (n s : ℕ) := Fin n → Fin s → Bool

/-- Embed a binary record in the graph by using only diagonal direct edges
(j,j,a). The level a counts horizontal strips backwards from the output.
No intermediate positions are used. `recordFlow_mem` constructs an
integral return table for every such record, whether or not the record
comes from an actual chain of diagrams. -/
def recordFlow (D : Record n s) : Flow n R s
  | .inr (.inr (.inr (j, i, a))) => if j = i ∧ D j a then 1 else 0
  | _ => 0

/-- Return each occupied direct edge in the opposite direction, adding
the contributions of all its levels on the single return edge. -/
def recordTable (D : Record n s) (r : Return n) : ℤ :=
  ∑ a : Fin s, if r.2 = r.1 ∧ D r.2 a then 1 else 0

/-- Every binary record is a projected lattice point. Each direct edge
contributes at most one and its return column has at most s levels. -/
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

/-- Insert the subset of columns used by the transition from σ to ρ.
The algorithm only uses levels below s because the word length is at most s. -/
def recordStep (ν lam σ ρ : YoungDiagram) (a : ℕ)
    (D : Record (growingColumns ν lam) s) : Record (growingColumns ν lam) s :=
  fun j p => if p.val = a then decide (σ.colLen (column ν lam j) < ρ.colLen (column ν lam j))
    else D j p

/-- The upper hook product c' of the output. -/
def upper (lam : YoungDiagram) : QQt := ∏ c ∈ lam.cells, macUpper macQ macT lam c

open Classical in
/-- Sum horizontal Pieri products ending at λ with the indicated record.
The empty word tests equality of diagrams and the completed record. -/
def horizontalFibre (ν lam : YoungDiagram) (f : Flow (growingColumns ν lam) R s) :
    List ℕ → YoungDiagram → Record (growingColumns ν lam) s → QQt
  | [], σ, D =>
      if σ = lam then (if recordFlow D = f then upper lam else 0) else 0
  | d :: w, σ, D =>
      ∑ ρ ∈ hStrips σ d, hPieriCoeff σ ρ *
        horizontalFibre ν lam f w ρ (recordStep ν lam σ ρ w.length D)

variable {P : YoungDiagram → SymFun QQt}

/-- Pairing a monic basis element with the integral output selects the
output diagram and contributes exactly its upper hook product. -/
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

/-- Summing the record fibres restores horizontal Pieri, including the
upper hook factor at the output. -/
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

/-- For the word κ and total degree k, first add a vertical strip of
size k − |κ| to ν. Follow it by horizontal strips of degrees `κ.rowLens`.
Sum over chains ending at λ with record f, including the upper hook
product at λ, the integral factor at ν and the sign (−1)^k. This
word weight can be supported only on the diagonal direct records. -/
def pieriWeight (ν lam : YoungDiagram) (k : ℕ) (κ : YoungDiagram)
    (f : Flow (growingColumns ν lam) R s) : QQt :=
  (-1) ^ k * macC macQ macT ν *
    ∑ σ ∈ vStrips ν (k - κ.size), vPieriCoeff ν σ *
      horizontalFibre ν lam f κ.rowLens σ (fun _ _ => false)

/-- The Pieri evaluation on the projected polytope of one mixed word. -/
def pieriSum (ν lam : YoungDiagram) (k R s : ℕ) (κ : YoungDiagram) :=
  latticeSum (pieriWeight (R := R) (s := s) ν lam k κ)

/-- Applying both Pieri rules computes the pairing of each mixed word
without any endpoint specialization. The large vertical step is positive. -/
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

/-- All word indices in the graph of a nonempty input leave at least one
cell for the vertical generator. -/
theorem word_size_lt {μ κ : YoungDiagram} (hm : 0 < μ.length)
    (hκ : κ ∈ words (μ.size - μ.length) (μ.colLen 1)) : κ.size < μ.size := by
  have := (mem_words.mp hκ).1
  have := μ.length_le_size
  omega

/-- The norm-cleared pairing is a finite signed linear combination of
the mixed Pieri word evaluations. -/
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

/-- The integral Macdonald function of the empty shape is one. -/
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
/-- An empty first input gives the integral norm on the diagonal and
zero elsewhere. This is the separate boundary case in the flow formula. -/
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
/-- The coefficient of a forward vector in the Pieri-chain evaluation.
For nonempty μ, sum `pieriWeight` with the signed first-column
coefficients of μ. For empty μ put the norm at the zero flow if
ν = λ and zero elsewhere. This weight already includes the endpoint
normalizations and requires no separate node monomial. -/
def signedPieriWeight (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (f : TripleForward μ ν lam → ℤ) : QQt :=
  if μ.length = 0 then
    if f = 0 then (if ν = lam then macNorm macQ macT lam else 0) else 0
  else
    ∑ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ *
      pieriWeight ν lam μ.size κ f

/-- For any Macdonald family and every triple, the integral pairing
⟨J_μ J_ν,J_λ⟩ is the lattice sum of `signedPieriWeight`. Each chain
contributes at its recorded forward vector. Summing over the finite
graph therefore recovers the vertical and horizontal Pieri expansion.
For empty μ the zero flow and orthogonality give the same formula.
The edge and block computation of this pairing is proved separately
in `MacdonaldFlow.macPair_eq_flowPairing`. -/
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

/-- A horizontal chain cannot end at a diagram missing a cell of its
initial shape. This also covers the empty horizontal word. -/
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

/-- Failure of containment kills every mixed Pieri evaluation separately. -/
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
