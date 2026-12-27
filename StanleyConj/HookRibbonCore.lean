import StanleyConj.HookRibbonBdd

/-!
# The core of a triple with a hook input

Let `T = (μ, ν; λ)` with the hook input `μ = (r+1, 1^l)`, the diagram `hookShape r l` with arm
`r`, leg `l` and `k := r + l + 1` boxes, and let `λ/ν` have no `2 × 2` square. Then the
edge-connected components of `λ/ν` are ribbons. Write `e_h` and `e_v` for the numbers of
horizontal and vertical edges of `λ/ν` (`skewHEdges`, `skewVEdges`), `p := k - e_h - e_v` for the
number of components (`skewComponents`), and `a := r - e_h`, `b := l - e_v` for the reduced arm and
leg, so `a + b + 1 = p`. The other `HookRibbon*` modules use the same letters `r`, `l`, `a`, `b`.

* Codex, `bdd_hook_germ.md`, §1 (`52e4bc7`, 13 December
  2026, unpublished and ours) calls the numbers `p`, `a`, `b` here `h`, `a'`, `b'`. Its Theorem 1
  states that the union germ at the monomial point of `T` is the germ of `Y_{a,b}` at the origin
  times a smooth factor. Lean proves the comparison of tangent cones, with their torus weights,
  when the Schur coefficient is at least two (`Characters.hook_germ_grading` in
  `HookRibbonGermUnion`). If the Schur coefficient is nonzero, then the skew diagram has no square
  (`schurSupported_hook_iff`).
* The *core* of `T` is `core_{p,a} := ((a+1, 1^b), δ_{p-1}; δ_p)`, with `δ_p = (p, p-1, …, 1)`
  (ours, 18 December 2026, following the core formula of
  `notes/geometric_symmetries/equivariant_macdonald.md`, §6). Its skew diagram consists of `p`
  separate cells, so its data are again `(p, a)` (`coreOf_core`). At `a = 1` it is the core
  `(δ_C, (2, 1^{C-1}); δ_{C+1})` of the family `ν = (2, 1^k)`, with `C = p - 1` and the inputs
  interchanged.

This file defines the staircase, the edge counts and the core, and proves that the core has the
data `(p, a)`.
-/

open SymFun

namespace SymFun.HookRibbon

/-- The staircase `δ_n = (n, n-1, …, 1)`: the cells `(i, j)` with `i + j < n`. Rows are the first
coordinate. -/
def staircase (n : ℕ) : YoungDiagram where
  cells := (Finset.range n ×ˢ Finset.range n).filter fun c => c.1 + c.2 < n
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at ha ⊢
    have h1 : b.1 ≤ a.1 := hba.1
    have h2 : b.2 ≤ a.2 := hba.2
    omega

/-- A cell `(i, j)` is in `δ_n` exactly when `i + j < n`. -/
theorem mem_staircase {n : ℕ} {c : ℕ × ℕ} : c ∈ (staircase n).cells ↔ c.1 + c.2 < n := by
  simp only [staircase, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The cells of the skew diagram `λ/ν`. -/
def skewCells (ν lam : YoungDiagram) : Finset (ℕ × ℕ) := lam.cells \ ν.cells

/-- The number of horizontal edges of `λ/ν`: the cells of `λ/ν` whose right neighbour in the same
row is in `λ/ν`. -/
def skewHEdges (ν lam : YoungDiagram) : ℕ :=
  ((skewCells ν lam).filter fun c => (c.1, c.2 + 1) ∈ skewCells ν lam).card

/-- The number of vertical edges of `λ/ν`: the cells of `λ/ν` whose upper neighbour in the same
column is in `λ/ν`. -/
def skewVEdges (ν lam : YoungDiagram) : ℕ :=
  ((skewCells ν lam).filter fun c => (c.1 + 1, c.2) ∈ skewCells ν lam).card

/-- The number of edge-connected components of `λ/ν` when `λ/ν` has no `2 × 2` square: each
component is then a ribbon, a path with one edge fewer than cells, so the number of components is
the number of cells minus the number of edges. -/
def skewComponents (ν lam : YoungDiagram) : ℕ :=
  (skewCells ν lam).card - skewHEdges ν lam - skewVEdges ν lam

/-- The core `core_{p,a} = ((a+1, 1^b), δ_{p-1}; δ_p)` with `p = a + b + 1`, as the triple of the
hook input, the other input and the output. -/
def core (a b : ℕ) : YoungDiagram × YoungDiagram × YoungDiagram :=
  (hookShape a b, staircase (a + b), staircase (a + b + 1))

/-- The core of `T = ((r+1, 1^l), ν; λ)`: `core a b` with the reduced arm `a = r - e_h` and the
reduced leg `b = l - e_v`, where `e_h` and `e_v` are the numbers of horizontal and vertical edges
of `λ/ν`. -/
def coreOf (r l : ℕ) (ν lam : YoungDiagram) : YoungDiagram × YoungDiagram × YoungDiagram :=
  core (r - skewHEdges ν lam) (l - skewVEdges ν lam)

/-- The skew diagram `δ_{n+1}/δ_n` consists of the cells `(i, j)` with `i + j = n`. -/
theorem mem_skewCells_staircase {n : ℕ} {c : ℕ × ℕ} :
    c ∈ skewCells (staircase n) (staircase (n + 1)) ↔ c.1 + c.2 = n := by
  simp only [skewCells, Finset.mem_sdiff, mem_staircase]
  omega

/-- `δ_{n+1}/δ_n` has no horizontal edge. -/
theorem skewHEdges_staircase (n : ℕ) : skewHEdges (staircase n) (staircase (n + 1)) = 0 := by
  rw [skewHEdges, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc h
  rw [mem_skewCells_staircase] at hc h
  simp only at h
  omega

/-- `δ_{n+1}/δ_n` has no vertical edge. -/
theorem skewVEdges_staircase (n : ℕ) : skewVEdges (staircase n) (staircase (n + 1)) = 0 := by
  rw [skewVEdges, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc h
  rw [mem_skewCells_staircase] at hc h
  simp only at h
  omega

/-- `δ_{n+1}/δ_n` has `n + 1` cells, `(i, n - i)` for `i ≤ n`. -/
theorem card_skewCells_staircase (n : ℕ) :
    (skewCells (staircase n) (staircase (n + 1))).card = n + 1 := by
  have h : skewCells (staircase n) (staircase (n + 1)) =
      (Finset.range (n + 1)).image fun i => (i, n - i) := by
    ext c
    rw [mem_skewCells_staircase, Finset.mem_image]
    constructor
    · intro hc
      exact ⟨c.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by simp only; omega)⟩
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      simp only
      omega
  rw [h, Finset.card_image_of_injective _ (fun i j hij => congrArg Prod.fst hij),
    Finset.card_range]

/-- The skew diagram `δ_{n+1}/δ_n` has `n + 1` components. -/
theorem skewComponents_staircase (n : ℕ) :
    skewComponents (staircase n) (staircase (n + 1)) = n + 1 := by
  rw [skewComponents, card_skewCells_staircase, skewHEdges_staircase, skewVEdges_staircase,
    Nat.sub_zero, Nat.sub_zero]

/-- **The data of the core.** The skew diagram of `core_{p,a}`, with
`p = a + b + 1`, has `p` components and no edges, so its data are `(p, a)` again:
`coreOf a b δ_{p-1} δ_p = core_{p,a}`. -/
theorem coreOf_core (a b : ℕ) : coreOf a b (staircase (a + b)) (staircase (a + b + 1)) = core a b := by
  rw [coreOf, skewHEdges_staircase, skewVEdges_staircase, Nat.sub_zero, Nat.sub_zero]

/-- The core has `p = a + b + 1` components. -/
theorem skewComponents_core (a b : ℕ) :
    skewComponents (staircase (a + b)) (staircase (a + b + 1)) = a + b + 1 :=
  skewComponents_staircase (a + b)

end SymFun.HookRibbon
