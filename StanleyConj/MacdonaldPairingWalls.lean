import StanleyConj.MacdonaldFlowWalls
import StanleyConj.MacdonaldFlowClearing

/-!
# The wall factorization of the Macdonald coefficient under a strip hypothesis

This module applies the wall factorization of `MacdonaldFlowWalls` to the Macdonald
coefficient G_T := ⟨J_μ J_ν, J_λ⟩_{q,t} of a triple T = (μ, ν; λ), under an explicit hypothesis on
strip evaluations. It is an earlier, conditional form of
`MacdonaldFlow.Wall.macPair_factorization_of_nested` in `MacdonaldFlowLatticeWalls`, which
proves the same factorization for ν ⊆ λ and |μ| + |ν| = |λ| without the hypothesis.

**Notation.** P is a family of symmetric functions over QQt = ℚ(q, t) satisfying
`IsMacdonaldP`, so P_λ is the Macdonald function and J_λ its integral form. The Macdonald coefficient G_T is
`macPair macQ macT P μ ν λ`. For the first input μ, s := μ'₂ is the length of its second column
and R := |μ| − ℓ(μ) is the number of its cells outside the first column. The words are the
partitions in `MacdonaldFlow.words R s`, and the input coefficient c_μ(κ)
(`MacdonaldFlow.inputCoeff P μ κ`) is the coefficient of the word κ in the expansion of
(−1)^{|μ|} J_μ. The physical nodes Xⱼ and Zᵢ, the endpoint factor Eₛ
(`MacdonaldFlow.endpointFactor`) and excess overlap are those of `MacdonaldFlowWeights` and
`MacdonaldPhysicalWalls`. The operator numerator N(c), window product W and residual N'(c) are
those of `MacdonaldFlowWalls`.

**The hypothesis.** The strip hypothesis (`MacdonaldFlow.Wall.StripEvaluations P μ ν λ`) asks,
when there is no excess overlap at s, for the strip identity `MacdonaldFlow.StripShiftIdentity`
on every word with nonzero input coefficient whose row lengths are at most the number n of
growing columns.
For ν ⊆ λ and |μ| + |ν| = |λ| it follows from `MacdonaldFlow.stripShiftIdentity`, since every
word has at most R ≤ |μ| cells. This deduction is not stated as a separate Lean theorem.

**Main results.**

* `MacdonaldFlow.Wall.macPair_eq_numerator`: for a Macdonald family, a nonempty μ and the strip
  hypothesis, G_T = Eₛ · N(c_μ) at the physical nodes.
* `MacdonaldFlow.Wall.macPair_factorization`: under the same hypotheses, if p < s and the box
  (i, j) lies on a wall of level p at the physical nodes, then G_T = Eₛ · W · N'(c_μ).

These results do not use the comparison of the signed edge sum with the operator numerator.

**Sources.** §4 of the note *Wall factorization on a single route triangulation*,
`bdd_route_walls.md`, and (3)–(4) in §2 of the note *A lattice sum for every integral
Macdonald pairing*, `bdd_triple_kernel.md`. Both are on the unpushed branch
`codex/bdd-circular-lattice` (commits `b0e09dd` and `f8eca6e`). On this branch the subsection
"Two applications with separate hypotheses" of §3, "Wall restrictions", in
`notes/inprogress/macdonald_flow_polytope/construction_record.md` records these results.
-/

noncomputable section

open Finset YoungDiagram SymFun UnionCorr.Windowing

namespace MacdonaldFlow.Wall

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- The strip hypothesis for a triple. If there is no excess overlap at s = μ'₂, then the strip
shift identity (`MacdonaldFlow.StripShiftIdentity`) with k = |μ| holds for every word κ in
`words R s` with nonzero input coefficient whose row lengths are all at most the number of
growing columns. The identity says that the Pieri sum of κ equals the endpoint ratio B/A of
`MacdonaldFlowWeights` times the shift sum of the strip product. For ν ⊆ λ and |μ| + |ν| = |λ|
it follows from `MacdonaldFlow.stripShiftIdentity`, because every word in `words R s` has at
most R ≤ |μ| cells. -/
def StripEvaluations (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : Prop :=
  ¬ ExcessOverlap ν lam (μ.colLen 1) →
  ∀ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ ≠ 0 →
    (∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) →
    StripShiftIdentity ν lam μ.size (μ.size - μ.length) (μ.colLen 1) κ

/-- For a nonempty μ, |μ| + |ν| = |λ| and ν ⊆ λ, the fitting word comparisons
(`MacdonaldFlow.FittingWordComparisons P μ ν λ`) imply the strip hypothesis. The strip identity
is their second component. -/
theorem stripEvaluations_of_fittingWords (hm : 0 < μ.length)
    (hd : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (hc : FittingWordComparisons P μ ν lam) : StripEvaluations P μ ν lam :=
  fun ho κ hκ hz hw => (hc hm hd hn ho κ hκ hz hw).2

/-- Let P be a Macdonald family, let μ be nonempty, and assume the strip hypothesis. Then
G_T = ⟨J_μ J_ν, J_λ⟩_{q,t} equals Eₛ · N(c_μ), the endpoint factor times the operator numerator
with the input coefficients of μ at the physical nodes, where s = μ'₂ and R = |μ| − ℓ(μ). Under
excess overlap both sides are zero. Words with zero coefficient or a row longer than the number
of growing columns need no hypothesis. -/
theorem macPair_eq_numerator (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.length)
    (hc : StripEvaluations P μ ν lam) :
    macPair macQ macT P μ ν lam = endpointFactor ν lam (μ.colLen 1) *
      numerator (μ.size - μ.length) (μ.colLen 1) (inputCoeff P μ)
        (Xnode ν lam) (Znode ν lam) := by
  classical
  by_cases ho : ExcessOverlap ν lam (μ.colLen 1)
  · rw [macPair_overlap hP hm ho, endpointFactor_overlap ho, zero_mul]
  rw [macPair_eq_sum_pieri hP hm, numerator, mul_sum]
  refine sum_congr rfl fun κ hκ => ?_
  by_cases hz : inputCoeff P μ κ = 0
  · simp [hz]
  have hs : StripShiftIdentity ν lam μ.size (μ.size - μ.length) (μ.colLen 1) κ := by
    by_cases hw : ∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam
    · exact hc ho κ hκ hz hw
    · exact (comparisons_width _ _ _ hw).2
  rw [mul_left_comm (endpointFactor _ _ _)]
  congr 1
  change pieriSum _ _ _ _ _ _ = endpointFactor ν lam (μ.colLen 1) *
    shiftSum (Xnode ν lam) (clearedProduct ν lam (μ.colLen 1)) κ.rowLens 0
  rw [path_cancellation ν lam _ κ (mem_words.mp hκ).2]
  exact hs

/-- The wall factorization of the Macdonald coefficient under the strip hypothesis. Let P be a Macdonald family,
let μ be nonempty, assume the strip hypothesis, let p < s = μ'₂, and let the box (i, j) lie on the
upper or the lower wall of level p at the physical nodes. Then G_T = Eₛ · W · N'(c_μ), the
endpoint factor times the window product times the residual with the input coefficients of μ.
The edge comparison is not used. `MacdonaldFlow.Wall.macPair_factorization_of_nested` proves the
same identity for ν ⊆ λ and |μ| + |ν| = |λ| without the strip hypothesis. -/
theorem macPair_factorization (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.length)
    (hc : StripEvaluations P μ ν lam) {side : Side} {p : ℕ}
    {i j : Fin (growingColumns ν lam)} (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    macPair macQ macT P μ ν lam =
      endpointFactor ν lam (μ.colLen 1) *
        (windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
          residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
            (Xnode ν lam) (Znode ν lam) i j) := by
  rw [macPair_eq_numerator hP hm hc, numerator_factorization hp hw]

end MacdonaldFlow.Wall
