import StanleyConj.MacdonaldWallWalk
import StanleyConj.MacdonaldFlowPairing

/-!
# Wall factorization of the cleared Macdonald operator numerator

This module proves that the cleared operator numerator factors on every wall of level
p < s as the window product times an explicit residual sum,
`MacdonaldFlow.Wall.numerator_factorization`. It is the third of three steps. The terminal
product is treated in `MacdonaldWallFactors` and one operator step in `MacdonaldWallWalk`.
Here the two are combined by induction over the steps of a word.

**Walls.** The term follows Mickler, *Macdonald Littlewood–Richardson coefficients via
congruences* (unpublished manuscript `hidden_structure_2/wall_factorization_2.tex`,
7 December 2026, blob `0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`), Definition `def:wall`,
where the wall at a lattice box b is the locus ζ_b = 1 of its kernel variable and Theorem
`thm:wallfacttri` factors the restriction of the master lattice sum to it. Here the walls have
a level. Work in QQt = ℚ(q, t) with u := t⁻¹ and β := q/t, and fix arbitrary source nodes
X = (X₀, …, X_{n−1}) and sink nodes Z = (Z₀, …, Z_{n−1}) in QQt. For a pivot box (i, j) and a
level p, the upper wall is u^p Zᵢ Xⱼ = 1 and the lower wall is u^p Zᵢ Xⱼ = β. The double star
of (i, j) is the set of boxes in lattice row i or lattice column j, with (i, j) counted once.
The terminal product T, window product W, residual terminal product T' and residual step
coefficient c'_I are those of `MacdonaldWallFactors` and `MacdonaldWallWalk`.

**The operator numerator.** A word is a partition κ, read as the list of its row lengths. The
set `MacdonaldFlow.words R s` consists of the partitions with at most s rows and at most R
cells. For a list of degrees w and a function F of shift vectors, the shift sum S_w[F](a)
(`MacdonaldFlow.shiftSum X F w a`) sums over the sequences of column subsets with these sizes
starting at the shift vector a, weighted by the shift coefficients
(`MacdonaldFlow.shiftCoeff`), and evaluates F at the final shift vector. For an arbitrary
coefficient function c on partitions, the operator numerator
(`MacdonaldFlow.Wall.numerator R s c X Z`) is

  N(c) := ∑_{κ ∈ words R s} c(κ) S_κ[T](0),

where S_κ is the shift sum for the row lengths of κ. At the physical nodes and with the input
coefficients of a Macdonald family this is the cleared numerator of a triple, written 𝒩ₛ in the
notes; see `MacdonaldFlowLatticeWalls`.

**Main results.**

* `MacdonaldFlow.Wall.numerator_factorization`: if p < s and the pivot lies on a wall of level
  p, then N(c) = W · N'(c) for every R and every c. The residual N'(c)
  (`MacdonaldFlow.Wall.residual`) has the same word coefficients. It sums over shift histories
  with the residual step coefficients c'_I and the residual terminal product T'. In each step
  the selection of the pivot column is recorded by whether the chosen subset contains j.
* `MacdonaldFlow.Wall.upper_factorization` and `MacdonaldFlow.Wall.lower_factorization` write
  the window product explicitly. It is ∏ ∏_{h=0}^{p} (1 − u^h Z_r X_l/β) on the upper wall
  and ∏ ∏_{h=p}^{s−1} (1 − u^h Z_r X_l) on the lower wall, with (r, l) running over the double
  star.
* `MacdonaldFlow.Wall.paired_vanishing`: if the pivot (i, j) lies on the upper wall of level
  p < s and a box (r, l) of its double star lies on the lower wall of a level d ≤ p, then
  N(c) = 0.
* `MacdonaldFlow.Wall.endpointSum_factorization` applies the factorization to the physical
  edge and block sum `MacdonaldFlow.endpointSum`, under the hypothesis
  `MacdonaldFlow.ClearedWordIdentity` on the words with nonzero input coefficient. That
  hypothesis holds for every word of `words R s` by `MacdonaldFlow.clearedWordIdentity`.
  `MacdonaldFlow.Wall.latticeSum_factorization` in `MacdonaldFlowLatticeWalls` states the
  edge-sum factorization without it.

All identities hold in QQt for arbitrary nodes, with Lean's convention x/0 = 0 in the finite
operator expressions. They do not compute limits of rational functions at poles. The
statement in the source that the window is the greatest common divisor of the numerator in
independent Laurent variables has a written proof only.

**Sources.** The note *Wall factorization on a single route triangulation*,
`bdd_route_walls.md`, §4, Theorem 5 and (11)–(14), on the unpushed branch
`codex/bdd-circular-lattice` (commit `b0e09dd`). The paired vanishing is (1) in §1 of the note
`bdd_kernel_space.md` on the same unpushed branch (commit `f8eca6e`). On this branch the
subsection "The finite operator and the physical nodes" of §3, "Wall restrictions", in
`notes/inprogress/macdonald_flow_polytope/construction_record.md` records the Lean results, and
§4 of
`notes/inprogress/macdonald_flow_polytope/lattice_flags.md` derives both wall formulas and the
paired vanishing from the flag geometry.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

open Side

variable {n : ℕ}

/-- The residual sum S'_w(a) of a list of degrees w from a shift vector a, after extraction of the
window at the pivot (i, j). It has the recursion of the shift sum: each step of degree d sums over
the d-element subsets I of the columns with the residual step coefficient c'_I, and the empty list
gives the residual terminal product T'(a). The subset I records both the other selected columns and
whether the pivot column j is selected. This is the residual sum of (11)–(12) in §4 of the note
`bdd_route_walls.md` (unpushed branch `codex/bdd-circular-lattice`, commit `b0e09dd`). -/
def residualSum (side : Side) (s p : ℕ) (X Z : Fin n → QQt) (i j : Fin n) :
    List ℕ → (Fin n → ℕ) → QQt
  | [], a => residualTerminal side s p X Z i j a
  | d :: w, a =>
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard d,
        residualStep side s p X (Z i) a I j * residualSum side s p X Z i j w (advance a I)

/-- Let p < s and let the pivot lie on a wall of level p. For a list of degrees w and a shift
vector a with a_l + |w| ≤ s for every column l, Θ(a) S_w[T](a) = W · S'_w(a): the potential of
a times the shift sum of the terminal product from a equals the window product times the
residual sum from a. The bound
on a ensures that no count exceeds s at the end. The proof is induction on w, with
`MacdonaldFlow.Wall.extract_terminal` as base case and `MacdonaldFlow.Wall.step_transfer` as
induction step. -/
theorem shiftSum_transfer {side : Side} {s p : ℕ} {X Z : Fin n → QQt} {i j : Fin n}
    (hp : p < s) (hw : u ^ p * (Z i * X j) = target side)
    (w : List ℕ) (a : Fin n → ℕ) (ha : ∀ l, a l + w.length ≤ s) :
    potential side s p X (Z i) j a * shiftSum X (terminal s X Z) w a =
      windowProduct side s p X Z i j * residualSum side s p X Z i j w a := by
  induction w generalizing a with
  | nil => exact extract_terminal hp hw a (by simpa using ha)
  | cons d w ih =>
    rw [shiftSum, residualSum, mul_sum, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    have hstep (l : Fin n) : advance a I l + w.length ≤ s := by
      have hl := ha l
      simp only [List.length_cons] at hl
      unfold advance
      split <;> omega
    rw [← mul_assoc, step_transfer hw, mul_assoc, ih _ hstep, mul_left_comm]

/-- Wall factorization for one word. Let p < s and let the pivot (i, j) lie on the upper or the
lower wall of level p. For every list of degrees w of length at most s, S_w[T](0) = W · S'_w(0),
where T is the terminal product, W the window product and S'_w the residual sum. No other wall
needs to be
excluded and no denominator of the finite operator expression needs to be nonzero. This is
the cleared form of Theorem 5 in §4 of the note `bdd_route_walls.md` (unpushed branch
`codex/bdd-circular-lattice`, commit `b0e09dd`). -/
theorem shiftSum_factorization {side : Side} {s p : ℕ} {X Z : Fin n → QQt} {i j : Fin n}
    (hp : p < s) (hw : u ^ p * (Z i * X j) = target side)
    {w : List ℕ} (hwlen : w.length ≤ s) :
    shiftSum X (terminal s X Z) w 0 =
      windowProduct side s p X Z i j * residualSum side s p X Z i j w 0 := by
  simpa only [potential_zero, one_mul] using
    shiftSum_transfer hp hw w 0 (by simpa using fun _ : Fin n => hwlen)

/-- The operator numerator with an arbitrary coefficient function c on partitions:
N(c) := ∑_{κ ∈ words R s} c(κ) S_κ[T](0), the sum of the shift sums of the terminal product T
for the row lengths of the words κ, starting at the zero shift vector. The bound R on the size
of a word is the number of intermediate positions and the bound s on its length is the
capacity. -/
def numerator (R s : ℕ) (c : YoungDiagram → QQt) (X Z : Fin n → QQt) : QQt :=
  ∑ κ ∈ words R s, c κ * shiftSum X (terminal s X Z) κ.rowLens 0

/-- The residual of the operator numerator at the pivot (i, j) and level p on the given wall:
N'(c) := ∑_{κ ∈ words R s} c(κ) S'_κ(0), where S'_κ is the residual sum for the row lengths of
κ. The coefficients c are those of the operator numerator. -/
def residual (side : Side) (R s p : ℕ) (c : YoungDiagram → QQt)
    (X Z : Fin n → QQt) (i j : Fin n) : QQt :=
  ∑ κ ∈ words R s, c κ * residualSum side s p X Z i j κ.rowLens 0

/-- Wall factorization of the operator numerator, (14) in §4 of the note `bdd_route_walls.md`
(unpushed branch `codex/bdd-circular-lattice`, commit `b0e09dd`). Let p < s and let the pivot
(i, j) lie on the upper or the lower wall of level p. Then for every R and every coefficient
function c, N(c) = W · N'(c), the window product times the residual. The proof applies
`shiftSum_factorization` to each word and moves the window out of the sum over words. The
nodes are arbitrary. The corresponding statement for the signed edge sum is
`MacdonaldFlow.Wall.latticeSum_factorization`. -/
theorem numerator_factorization {side : Side} {s p : ℕ} {X Z : Fin n → QQt}
    {i j : Fin n} (hp : p < s) (hw : u ^ p * (Z i * X j) = target side)
    (R : ℕ) (c : YoungDiagram → QQt) :
    numerator R s c X Z =
      windowProduct side s p X Z i j * residual side R s p c X Z i j := by
  rw [numerator, residual, mul_sum]
  refine sum_congr rfl fun κ hκ => ?_
  have hk : κ.rowLens.length ≤ s := by
    simpa [length_rowLens, YoungDiagram.length] using (mem_words.mp hκ).2
  rw [shiftSum_factorization hp hw hk, mul_left_comm]

/-- The upper wall with the window written out. If p < s and u^p Zᵢ Xⱼ = 1, then the numerator
equals the product over the boxes (r, l) of the double star of
∏_{h=0}^{p} (1 − u^h Z_r X_l/β), times the residual on the upper wall. -/
theorem upper_factorization {s p : ℕ} {X Z : Fin n → QQt} {i j : Fin n}
    (hp : p < s) (hw : u ^ p * (Z i * X j) = 1) (R : ℕ) (c : YoungDiagram → QQt) :
    numerator R s c X Z =
      (∏ r, ∏ l, if r = i ∨ l = j then
        ∏ h ∈ range (p+1), (1 - u ^ h * (Z r * X l) / beta) else 1) *
      residual Side.upper R s p c X Z i j := by
  rw [numerator_factorization (side := Side.upper) hp hw]
  congr 1
  refine prod_congr rfl fun r _ => prod_congr rfl fun l _ => ?_
  by_cases he : r = i ∨ l = j
  · simp only [he, true_and, ite_true, marked, forced]
    rw [← prod_filter]
    have hf : (range s).filter (fun h => h ≤ p) = range (p+1) := by
      ext h
      simp only [mem_filter, mem_range]
      omega
    rw [hf]
  · simp [he]

/-- The lower wall with the window written out. If p < s and u^p Zᵢ Xⱼ = β, then the numerator
equals the product over the boxes (r, l) of the double star of
∏_{h=p}^{s−1} (1 − u^h Z_r X_l), times the residual on the lower wall. -/
theorem lower_factorization {s p : ℕ} {X Z : Fin n → QQt} {i j : Fin n}
    (hp : p < s) (hw : u ^ p * (Z i * X j) = beta) (R : ℕ) (c : YoungDiagram → QQt) :
    numerator R s c X Z =
      (∏ r, ∏ l, if r = i ∨ l = j then
        ∏ h ∈ Ico p s, (1 - u ^ h * (Z r * X l)) else 1) *
      residual Side.lower R s p c X Z i j := by
  rw [numerator_factorization (side := Side.lower) hp hw]
  congr 1
  refine prod_congr rfl fun r _ => prod_congr rfl fun l _ => ?_
  by_cases he : r = i ∨ l = j
  · simp only [he, true_and, ite_true, marked, forced]
    rw [← prod_filter]
    have hf : (range s).filter (fun h => p ≤ h) = Ico p s := by
      ext h
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [hf]
  · simp [he]

/-- Paired vanishing. Let d ≤ p < s, let the pivot (i, j) lie on the upper wall of level p, and let
a box (r, l) with r = i or l = j lie on the lower wall of level d, so u^d Z_r X_l = β. Then the
numerator is zero for every R and every c. The upper window contains the factor
1 − u^d Z_r X_l/β, which vanishes. The statement also allows (r, l) = (i, j), where the two
wall equations give β = t^{p−d}, which fails in ℚ(q, t), so the hypotheses cannot hold.
This is the paired vanishing (1) in §1 of the note `bdd_kernel_space.md` (unpushed branch
`codex/bdd-circular-lattice`, commit `f8eca6e`), for arbitrary word coefficients. At the
physical nodes the configuration does not occur by `MacdonaldFlow.Wall.physical_window_ne`. -/
theorem paired_vanishing {s p d : ℕ} {X Z : Fin n → QQt} {i j r l : Fin n}
    (hd : d ≤ p) (hp : p < s) (he : r = i ∨ l = j)
    (hupper : u ^ p * (Z i * X j) = 1) (hlower : u ^ d * (Z r * X l) = beta)
    (R : ℕ) (c : YoungDiagram → QQt) :
    numerator R s c X Z = 0 := by
  rw [upper_factorization hp hupper]
  apply mul_eq_zero_of_left
  refine prod_eq_zero (mem_univ r) (prod_eq_zero (mem_univ l) ?_)
  rw [ite_eq_left he]
  apply prod_eq_zero (mem_range.mpr (Nat.lt_succ_of_le hd))
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  rw [hlower, div_self hb, sub_self]

/-- The wall factorization of the physical edge and block sum. Let P be any family of symmetric
functions, let s = μ'₂ be the length of the second column of μ and R = |μ| − ℓ(μ), let p < s,
and let the pivot (i, j) of growing columns lie on the given wall at the physical nodes.
Assume `MacdonaldFlow.ClearedWordIdentity` for every word of `words R s` with nonzero input
coefficient. Then the physical edge and block sum (`MacdonaldFlow.endpointSum P μ ν λ`) equals
Eₛ · W · N'(c), the endpoint factor times the window product times the residual, where c is the
input coefficient function (`MacdonaldFlow.inputCoeff P μ`). The hypothesis is supplied for
every such word by `MacdonaldFlow.clearedWordIdentity`. -/
theorem endpointSum_factorization (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    {side : Side} {p : ℕ} {i j : Fin (growingColumns ν lam)}
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side)
    (hc : ∀ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ ≠ 0 →
      ClearedWordIdentity ν lam (μ.size - μ.length) (μ.colLen 1) κ) :
    endpointSum P μ ν lam =
      endpointFactor ν lam (μ.colLen 1) *
        (windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
          residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
            (Xnode ν lam) (Znode ν lam) i j) := by
  rw [← numerator_factorization hp hw, endpointSum_eq_sum_words, numerator, mul_sum]
  refine sum_congr rfl fun κ hκ => ?_
  by_cases h : inputCoeff P μ κ = 0
  · simp [h]
  rw [mul_left_comm]
  exact congrArg (fun x => endpointFactor ν lam (μ.colLen 1) * (inputCoeff P μ κ * x)) (hc κ hκ h)

end MacdonaldFlow.Wall
