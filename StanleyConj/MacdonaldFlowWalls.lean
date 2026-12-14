import StanleyConj.MacdonaldWallWalk
import StanleyConj.MacdonaldFlowPairing

/-!
# Wall factorization for Macdonald operator words

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §4, Theorem 5 and (14).
We give the cleared restrictions with the original shift normalization
and arbitrary node lists in Q(q,t). The remaining sum uses the interactions
on the deleted board and one walk per remaining column. The pivot choice
is retained as membership in the selected subset at each step.

Here the application to physical nodes isolates `ClearedWordIdentity`.
The lattice calculation in `MacdonaldFlowLatticeWalls` gives both wall
formulas without any word hypotheses.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

open Side

variable {n : ℕ}

/-- For one word, sum over its shift histories after removing the common
window. At each step I records both a subset of the other columns and
the decision to select the pivot j. `residualStep` updates the pair
interactions and `residualTerminal` rejects histories with a forbidden
pivot count. This is the residual sum of (11)–(12) in
`b0e09dd:notes/bdd_route_walls.md`, §4. -/
def residualSum (side : Side) (s p : ℕ) (X Z : Fin n → QQt) (i j : Fin n) :
    List ℕ → (Fin n → ℕ) → QQt
  | [], a => residualTerminal side s p X Z i j a
  | d :: w, a =>
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard d,
        residualStep side s p X (Z i) a I j * residualSum side s p X Z i j w (advance a I)

/-- Starting at an arbitrary state, the walk potential converts the old
sum into the common product times the residual sum. The length bound
ensures that no count at the terminal state exceeds the capacity. -/
theorem pathSum_transfer {side : Side} {s p : ℕ} {X Z : Fin n → QQt} {i j : Fin n}
    (hp : p < s) (hw : u ^ p * (Z i * X j) = target side)
    (w : List ℕ) (a : Fin n → ℕ) (ha : ∀ l, a l + w.length ≤ s) :
    potential side s p X (Z i) j a * pathSum X (terminal s X Z) w a =
      windowProduct side s p X Z i j * residualSum side s p X Z i j w a := by
  induction w generalizing a with
  | nil => exact extract_terminal hp hw a (by simpa using ha)
  | cons d w ih =>
    rw [pathSum, residualSum, mul_sum, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    have hstep (l : Fin n) : advance a I l + w.length ≤ s := by
      have hl := ha l
      simp only [List.length_cons] at hl
      unfold advance
      split <;> omega
    rw [← mul_assoc, step_transfer hw, mul_assoc, ih _ hstep, mul_left_comm]

/-- Theorem 5 in cleared form at every level and for both wall types.
There is no need to exclude simultaneous walls or assume nonzero
denominators in the finite operator expression. -/
theorem pathSum_factorization {side : Side} {s p : ℕ} {X Z : Fin n → QQt} {i j : Fin n}
    (hp : p < s) (hw : u ^ p * (Z i * X j) = target side)
    {w : List ℕ} (hwlen : w.length ≤ s) :
    pathSum X (terminal s X Z) w 0 =
      windowProduct side s p X Z i j * residualSum side s p X Z i j w 0 := by
  simpa only [potential_zero, one_mul] using
    pathSum_transfer hp hw w 0 (by simpa using fun _ : Fin n => hwlen)

/-- The operator numerator with any finite list of first-column coefficients.
The word set bounds both the number of positions R and the capacity s. -/
def numerator (R s : ℕ) (c : YoungDiagram → QQt) (X Z : Fin n → QQt) : QQt :=
  ∑ κ ∈ words R s, c κ * pathSum X (terminal s X Z) κ.rowLens 0

/-- The explicit residual sum for the same input, on the indicated wall. -/
def residual (side : Side) (R s p : ℕ) (c : YoungDiagram → QQt)
    (X Z : Fin n → QQt) (i j : Fin n) : QQt :=
  ∑ κ ∈ words R s, c κ * residualSum side s p X Z i j κ.rowLens 0

/-- Equation (14) of `b0e09dd:notes/bdd_route_walls.md`, §4. At either
wall of level p < s, the operator numerator factors as the common
window times the sum of residual walks for the same word coefficients.
The proof factors each path sum and takes the window outside the word
sum. No regularity of the nodes is needed for the operator identity.
For the corresponding edge sum use `latticeSum_factorization`. -/
theorem numerator_factorization {side : Side} {s p : ℕ} {X Z : Fin n → QQt}
    {i j : Fin n} (hp : p < s) (hw : u ^ p * (Z i * X j) = target side)
    (R : ℕ) (c : YoungDiagram → QQt) :
    numerator R s c X Z =
      windowProduct side s p X Z i j * residual side R s p c X Z i j := by
  rw [numerator, residual, mul_sum]
  refine sum_congr rfl fun κ hκ => ?_
  have hk : κ.rowLens.length ≤ s := by
    simpa [length_rowLens, YoungDiagram.length] using (mem_words.mp hκ).2
  rw [pathSum_factorization hp hw hk, mul_left_comm]

/-- At the level-p upper wall every site of the double star through
level p contributes its normalized factor. -/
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

/-- At the level-p lower wall every site of the double star at levels
p through s−1 contributes its linear factor. -/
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

/-- Suppose an upper wall at level p < s and a lower wall at level d ≤ p
share a row or a column. The lower wall kills a normalized factor of
the upper window, so the whole operator numerator vanishes. This is
the paired vanishing in `f8eca6e:notes/bdd_kernel_space.md`, §1, (1),
for arbitrary word coefficients. At physical nodes this configuration
is excluded by the height conditions. -/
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

/-- Applying the restriction to the signed lattice sum at physical nodes
requires only the existing cleared comparison on words used by the input. -/
theorem endpointSum_factorization (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    {side : Side} {p : ℕ} {i j : Fin (growingColumns ν lam)}
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side)
    (hc : ∀ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ ≠ 0 →
      ClearedWordIdentity ν lam (μ.size - μ.length) (μ.colLen 1) κ) :
    endpointSum P μ ν lam =
      prefactor ν lam (μ.colLen 1) *
        (windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
          residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
            (Xnode ν lam) (Znode ν lam) i j) := by
  rw [← numerator_factorization hp hw, endpointSum_eq_sum_words, numerator, mul_sum]
  refine sum_congr rfl fun κ hκ => ?_
  by_cases h : inputCoeff P μ κ = 0
  · simp [h]
  rw [mul_left_comm]
  exact congrArg (fun x => prefactor ν lam (μ.colLen 1) * (inputCoeff P μ κ * x)) (hc κ hκ h)

end MacdonaldFlow.Wall
