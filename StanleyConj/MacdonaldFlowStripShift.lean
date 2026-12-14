import StanleyConj.MacdonaldFlowShiftIndicator

/-!
# The physical strip shift for every mixed word

We prove the residual comparison of `f8eca6e:notes/bdd_triple_kernel.md`,
§5, in the original orientation. The first step is vertical Pieri.
The remaining generators commute, so the last letter can act first
on symmetric functions and last on the shifts. The argument applies
to every pair of nested diagrams without a restriction on overlaps.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

open Classical MacCongruence

/-- The empty horizontal word picks out the output. In shift
coordinates this is the indicator at the zero vector. -/
theorem empty_indicator {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hν : ν ≤ σ) (lam : YoungDiagram) :
    macForm macQ macT (P σ) (macJ macQ macT P lam) =
      upper lam * (boundary (column ν lam) ν / boundary (column ν lam) lam) *
        indicator ν lam σ 0 := by
  rw [indicator, macJ, macForm_smul_right]
  by_cases he : σ = lam
  · subst σ
    have h0 : State ν lam 0 lam := ⟨hν, le_rfl, fun i => zero_add _⟩
    rw [ite_eq_left h0, macdonald1995_vi_eq_6_19_norm_formula_holds P hP,
      mul_div_cancel₀ _ (macC_ne_zero lam)]
    change upper lam = _
    field_simp [boundary_ne]
  · have hn : ¬ State ν lam 0 σ := fun hs =>
      he (hs.unique ⟨hν.trans hs.upper, le_rfl, fun i => zero_add _⟩)
    rw [ite_eq_right hn, hP.orthogonal _ _ he, mul_zero, mul_zero]

/-- Multiplying by a word of horizontal generators acts by its shifts
on the indicator of the starting diagram, with the normalized output
factor. We use Macdonald, 2nd ed. (1995), VI (6.24)(i), pp. 340–341. -/
theorem horizontal_word {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hν : ν ≤ σ) (lam : YoungDiagram) (w : List ℕ) (hw : ∀ d ∈ w, 0 < d) :
    macForm macQ macT (P σ * horizontal w) (macJ macQ macT P lam) =
      upper lam * (boundary (column ν lam) ν / boundary (column ν lam) lam) *
        pathSum (Xnode ν lam) (indicator ν lam σ) w 0 := by
  induction w using List.reverseRecOn generalizing σ with
  | nil =>
    rw [show horizontal [] = 1 by simp [horizontal], mul_one, pathSum, empty_indicator hP hν]
  | append_singleton w d ih =>
    have hd : 0 < d := hw d (by simp)
    have hw' (e : ℕ) (he : e ∈ w) : 0 < e := hw e (by simp [he])
    have he : horizontal (w ++ [d]) = gFun macQ macT d * horizontal w := by
      simp [horizontal, mul_comm]
    rw [he, ← mul_assoc, macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds P hP σ d hd, sum_mul,
      pathSum_expand _ _ _ _ _ (hStrips σ d) (hPieriCoeff σ) (indicator ν lam)
        (fun a _ => horizontal_indicator hν d a)]
    simp only [smul_mul_assoc, macForm_sum_smul_left']
    rw [mul_sum]
    refine sum_congr rfl fun ρ hr => ?_
    rw [ih (hν.trans (mem_filter.mp hr).2.1) hw', mul_left_comm]

/-- The terminal product, acted on by the small word, expands as a
vertical Pieri sum of the horizontal indicators. -/
theorem strip_expansion {k : ℕ} {κ : YoungDiagram} (h : ν ≤ lam)
    (hs : k + ν.size = lam.size) (hk : κ.size ≤ k) :
    pathSum (Xnode ν lam) (stripProduct ν lam) κ.rowLens 0 =
      ∑ σ ∈ vStrips ν (k - κ.size), vPieriCoeff ν σ *
        pathSum (Xnode ν lam) (indicator ν lam σ) κ.rowLens 0 := by
  conv_lhs => rw [← List.append_nil κ.rowLens]
  refine pathSum_expand (Xnode ν lam) 0 κ.rowLens [] (stripProduct ν lam)
    (vStrips ν (k - κ.size)) (vPieriCoeff ν) (indicator ν lam) ?_
  intro a ha
  simp only [Pi.zero_apply, sum_const_zero, zero_add, sum_rowLens] at ha
  rw [pathSum]
  exact vertical_indicator h (by omega)

end MacdonaldFlow.Strip

namespace MacdonaldFlow

open Strip Classical

/-- For ν ⊆ λ with |λ| − |ν| = k and |κ| ≤ k, the Pieri sum for the
mixed word κ equals B/A times the difference word evaluated on the
residual strip product. This includes the empty word and all overlaps.
No bound on R or s is needed for this equality of sums.

In the proof of `e8b6749:notes/bdd_shifts.md`, §§1–2, the vertical
strip supplies the terminal indicator and the horizontal operators
are read backwards from λ. The boundary quotients telescope and
`Strip.endpoint_ratio` restores the signed integral normalization.
The separate clearing comparison uses the graph bounds on κ. -/
theorem stripShiftIdentity {ν lam κ : YoungDiagram} {k : ℕ} (h : ν ≤ lam)
    (hs : k + ν.size = lam.size) (hk : κ.size ≤ k) (R s : ℕ) :
    StripShiftIdentity ν lam k R s κ := by
  obtain ⟨P, hP⟩ := macdonald1995_vi_eq_4_7_existence
  rw [StripShiftIdentity, endpoint_ratio h hs, strip_expansion h hs hk]
  unfold pieriSum latticeSum pieriWeight
  rw [← mul_sum, sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have hν : ν ≤ σ := (mem_filter.mp hσ).2.1
  rw [← mul_sum, sum_horizontalFibre hP _ _ _ _ _ _ κ.pos_of_mem_rowLens,
    horizontal_word hP hν _ _ κ.pos_of_mem_rowLens]
  ring


/-- The clearing test for nonempty words whose blocks fit the physical
alphabet. The proof is `MacdonaldFlow.fittingClearedWords` in
`MacdonaldFlowLatticeTriangle`. -/
def FittingClearedWords (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : Prop :=
  0 < μ.length → μ.size + ν.size = lam.size → ν ≤ lam → ¬ ExcessOverlap ν lam (μ.colLen 1) →
    ∀ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ ≠ 0 →
      (∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) → κ ≠ ⊥ →
        ClearedWordIdentity ν lam (μ.size - μ.length) (μ.colLen 1) κ

/-- The strip comparison imposes no extra hypothesis in the finite
word criterion. -/
theorem fittingWordComparisons_iff {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram} :
    FittingWordComparisons P μ ν lam ↔ FittingClearedWords P μ ν lam := by
  constructor
  · intro hc hm hd hn ho κ hκ hz hw
    exact (hc hm hd hn ho κ hκ hz hw).1
  · intro hc hm hd hn ho κ hκ hz hw
    exact ⟨hc hm hd hn ho κ hκ hz hw, stripShiftIdentity hn hd (word_size_lt hm hκ).le _ _⟩

/-- For a Macdonald family on arbitrary diagrams, the strip calculation
reduces the edge formula to `FittingClearedWords`. The later theorem
`MacdonaldFlow.fittingClearedWords` supplies this input for every triple,
giving `MacdonaldFlow.macPair_eq_flowPairing` without an extra word
hypothesis. -/
theorem macPair_eq_flowPairing_of_clearedWords {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {μ ν lam : YoungDiagram}
    (hc : FittingClearedWords P μ ν lam) :
    macPair macQ macT P μ ν lam = flowPairing P μ ν lam :=
  macPair_eq_flowPairing_of_fittingWords hP (fittingWordComparisons_iff.mpr hc)

end MacdonaldFlow
