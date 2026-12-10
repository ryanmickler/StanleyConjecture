import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Partitions: size, length, arm, leg, dominance order

Partitions are Mathlib's `YoungDiagram`s. A cell `(i, j)` lies in row `i` and column `j`,
both numbered from `0`, and row `0` is the longest. `μ.rowLen i` is the part `μ_{i+1}` in
the usual numbering from `1`, and it is `0` for `i ≥ ℓ(μ)`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), I §1, for
the definitions of arm, leg and dominance order. They are elementary.
-/

namespace YoungDiagram

/-- The size `|μ|` of a partition, the number of its cells. -/
def size (μ : YoungDiagram) : ℕ := μ.cells.card

/-- The length `ℓ(μ)` of a partition, the number of its nonzero rows. -/
def length (μ : YoungDiagram) : ℕ := μ.colLen 0

/-- The arm `a_μ(c)` of a cell `c = (i, j)`: the number of cells of `μ` after `c` in row `i`.
For a cell of `μ` it is `μ_{i+1} - (j + 1)`. -/
def arm (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := μ.rowLen c.1 - c.2 - 1

/-- The leg `l_μ(c)` of a cell `c = (i, j)`: the number of cells of `μ` after `c` in
column `j`. For a cell of `μ` it is `μ'_{j+1} - (i + 1)`. -/
def leg (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := μ.colLen c.2 - c.1 - 1

/-- Dominance order: `μ.DomLE λ` means `|μ| = |λ|` and
`μ_1 + ⋯ + μ_k ≤ λ_1 + ⋯ + λ_k` for every `k`. This is the order written `μ ≤ λ` in
Macdonald's book, Chapter I, §1. -/
def DomLE (μ lam : YoungDiagram) : Prop :=
  μ.size = lam.size ∧
    ∀ k : ℕ, ∑ i ∈ Finset.range k, μ.rowLen i ≤ ∑ i ∈ Finset.range k, lam.rowLen i

end YoungDiagram
