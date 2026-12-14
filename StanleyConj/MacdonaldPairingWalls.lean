import StanleyConj.MacdonaldFlowWalls
import StanleyConj.MacdonaldFlowClearing

/-!
# Applying the two wall restrictions to the Macdonald pairing

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §4, and *A lattice sum for every
integral Macdonald pairing*, `f8eca6e:notes/bdd_triple_kernel.md`, §2,
(3)–(4). The specialization uses only the strip comparison. The
separate edge comparison is needed to identify the projected signed
flow sum with the operator numerator.
-/

noncomputable section

open Finset YoungDiagram SymFun UnionCorr.Windowing

namespace MacdonaldFlow.Wall

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- The finite strip evaluation required to pass from the Pieri sum to
the operator numerator. Only nonzero fitting words without excess overlap
are requested, as in `MacdonaldFlow.FittingWordComparisons`. -/
def StripEvaluations (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : Prop :=
  ¬ ExcessOverlap ν lam (μ.colLen 1) →
  ∀ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ ≠ 0 →
    (∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) →
    StripShiftIdentity ν lam μ.size (μ.size - μ.length) (μ.colLen 1) κ

/-- The original pair of hypotheses supplies the strip evaluation for
a nonempty input and a matching contained triple. -/
theorem stripEvaluations_of_fittingWords (hm : 0 < μ.length)
    (hd : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (hc : FittingWordComparisons P μ ν lam) : StripEvaluations P μ ν lam :=
  fun ho κ hκ hz hw => (hc hm hd hn ho κ hκ hz hw).2

/-- The cleared operator formula under the strip evaluation alone.
Excess overlap, zero coefficients and oversized words require no input. -/
theorem macPair_eq_numerator (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.length)
    (hc : StripEvaluations P μ ν lam) :
    macPair macQ macT P μ ν lam = prefactor ν lam (μ.colLen 1) *
      numerator (μ.size - μ.length) (μ.colLen 1) (inputCoeff P μ)
        (Xnode ν lam) (Znode ν lam) := by
  classical
  by_cases ho : ExcessOverlap ν lam (μ.colLen 1)
  · rw [macPair_overlap hP hm ho, prefactor_overlap ho, zero_mul]
  rw [macPair_eq_sum_pieri hP hm, numerator, mul_sum]
  refine sum_congr rfl fun κ hκ => ?_
  by_cases hz : inputCoeff P μ κ = 0
  · simp [hz]
  have hs : StripShiftIdentity ν lam μ.size (μ.size - μ.length) (μ.colLen 1) κ := by
    by_cases hw : ∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam
    · exact hc ho κ hκ hz hw
    · exact (comparisons_width _ _ _ hw).2
  rw [mul_left_comm (prefactor _ _ _)]
  congr 1
  change pieriSum _ _ _ _ _ _ = prefactor ν lam (μ.colLen 1) *
    pathSum (Xnode ν lam) (clearedProduct ν lam (μ.colLen 1)) κ.rowLens 0
  rw [path_cancellation ν lam _ κ (mem_words.mp hκ).2]
  exact hs

/-- Express the norm-cleared pairing on a physical wall as the endpoint
factor times the window product and the residual walk sum. This
reduction takes `StripEvaluations` as a hypothesis and does not use
the edge comparison. At nested endpoints of matching sizes,
`macPair_factorization_of_nested` gives this formula directly from
the proved lattice expansion. -/
theorem macPair_factorization (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.length)
    (hc : StripEvaluations P μ ν lam) {side : Side} {p : ℕ}
    {i j : Fin (growingColumns ν lam)} (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    macPair macQ macT P μ ν lam =
      prefactor ν lam (μ.colLen 1) *
        (windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
          residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
            (Xnode ν lam) (Znode ν lam) i j) := by
  rw [macPair_eq_numerator hP hm hc, numerator_factorization hp hw]

end MacdonaldFlow.Wall
