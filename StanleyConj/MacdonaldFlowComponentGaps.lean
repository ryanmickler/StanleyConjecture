import StanleyConj.MacdonaldFlowComponentKernel
import StanleyConj.WindowAideal

/-!
# Component gaps on the skew module

For §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026), index each gap by the last growing column of the
component to its left. The adjacent columns there share no skew row.
We prove homogeneity for every gap direction on the framed matrix graph,
and identify that graph before and after insertion via the window API.
-/

noncomputable section

open Finset Geo UnionCorr UnionCorr.Window YoungDiagram
open MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Component

variable {μ ν lam ν' lam' : YoungDiagram}

/-- A cut after growing column b, with a growing column further right and
no horizontal skew edge across the cut. A run of empty columns gives one cut. -/
abbrev Gap (ν lam : YoungDiagram) :=
  {i : Fin (growingColumns ν lam) // i.val + 1 < growingColumns ν lam ∧
    lam.colLen (column ν lam i + 1) ≤ ν.colLen (column ν lam i)}

/-- The component of column i is translated once by each gap to its left. -/
def labels (ν lam : YoungDiagram) (i : Fin (growingColumns ν lam)) (b : Gap ν lam) : ℤ :=
  if column ν lam b.val < column ν lam i then 1 else 0

/-- In a common row no gap can separate two cells. -/
theorem labels_row (x y : Skew ν lam) (hr : x.val.1 = y.val.1) :
    labels ν lam (index x) = labels ν lam (index y) := by
  funext b
  have aux (i j : Skew ν lam) (h : i.val.1 = j.val.1)
      (hi : column ν lam b.val < i.val.2) : column ν lam b.val < j.val.2 := by
    by_contra! hj
    have hv := ν.colLen_anti _ _ hj
    have hl := lam.colLen_anti (column ν lam b.val + 1) i.val.2 hi
    have := b.property.2
    have := (bounds j).1
    have := (bounds i).2
    omega
  simp only [labels, column_index]
  simp only [show (column ν lam b.val < x.val.2) = (column ν lam b.val < y.val.2) from
    propext ⟨aux x y hr, aux y x hr.symm⟩]

/-- Every integral one-parameter subgroup of the component torus commutes
with the two multiplication matrices of the skew module. -/
theorem labels_isZChar (f : (Gap ν lam → ℤ) →+ ℤ) :
    IsZChar ν lam (fun b => f (labels ν lam (index b))) := by
  intro d i j hij
  have he : i.val = step d j.val := by
    by_contra hn
    exact hij (by simp [skewMat, hn])
  cases d with
  | x => exact congrArg f (labels_row i j (by rw [he]; rfl))
  | y =>
    have hi : index i = index j := (column ν lam).injective (by
      rw [column_index, column_index]; rw [he]; rfl)
    simp only [hi]

/-- The framed graph with first Hilbert chart μ is homogeneous for every
component direction, by the library window theorem. -/
theorem labels_homogeneous (μ ν lam : YoungDiagram) (f : (Gap ν lam → ℤ) →+ ℤ) :
    IsHomogeneousIdeal (wAg ν μ lam (fun b => f (labels ν lam (index b))))
      (Aideal ν μ lam) :=
  aidealHomogeneous ν μ lam _ (labels_isZChar f)

variable {g : Gap ν lam → ℕ} (h : Inserted ν lam ν' lam' (labels ν lam) g)

/-- The translated cell with unchanged row and growing-column rank. -/
def Inserted.cell (x : Skew ν lam) : Skew ν' lam' :=
  ⟨(x.val.1, column ν' lam' (Fin.cast h.count (index x))), by
    apply mem_sdiff.mpr
    constructor
    · apply mem_iff_lt_colLen.mpr
      rw [h.upper, column_index]
      exact (bounds x).2
    · intro hx
      have := mem_iff_lt_colLen.mp hx
      rw [h.lower, column_index] at this
      exact (bounds x).1.not_gt this⟩

/-- The position in the list of growing columns is unchanged. -/
theorem Inserted.index_cell (x : Skew ν lam) :
    index (h.cell x) = Fin.cast h.count (index x) := by
  apply (column ν' lam').injective
  rw [column_index]
  rfl

/-- Gap insertion identifies the skew bases by translation. -/
def Inserted.cells : Skew ν lam ≃ Skew ν' lam' := by
  refine Equiv.ofBijective h.cell ⟨?_, ?_⟩
  · intro x y he
    have hi := congrArg index he
    rw [h.index_cell, h.index_cell] at hi
    have hij : index x = index y := (finCongr h.count).injective hi
    exact Subtype.ext (Prod.ext (congrArg (fun z => z.val.1) he)
      (by rw [← column_index x, ← column_index y, hij]))
  · intro y
    obtain ⟨i, hi⟩ := (finCongr h.count).surjective (index y)
    change Fin.cast h.count i = index y at hi
    have hl := h.lower i
    have hu := h.upper i
    rw [hi, column_index] at hl hu
    let x : Skew ν lam := ⟨(y.val.1, column ν lam i), mem_sdiff.mpr
      ⟨mem_iff_lt_colLen.mpr (hu ▸ (bounds y).2 : y.val.1 < lam.colLen (column ν lam i)),
       fun hy => (bounds y).1.not_gt (by rw [hl]; exact mem_iff_lt_colLen.mp hy)⟩⟩
    have he : index x = i := (column ν lam).injective (column_index x)
    refine ⟨x, Subtype.ext (Prod.ext rfl ?_)⟩
    change column ν' lam' (Fin.cast h.count (index x)) = y.val.2
    rw [he, hi, column_index]

/-- The translated bases identify both partial shifts. For horizontal
adjacency the two cells translate equally because they share a row. -/
theorem Inserted.matrices (d : Dir) :
    (skewMat ν' lam' d).submatrix h.cells h.cells = skewMat ν lam d := by
  ext i j
  change skewMat ν' lam' d (h.cell i) (h.cell j) = skewMat ν lam d i j
  have pos (x : Skew ν lam) : ((h.cell x).val.2 : ℤ) =
      (x.val.2 : ℤ) + shift g (labels ν lam (index x)) := by
    have hp := h.position (index x)
    rw [column_index] at hp
    exact hp
  have row (x : Skew ν lam) : (h.cell x).val.1 = x.val.1 := rfl
  have he : (h.cell i).val = step d (h.cell j).val ↔ i.val = step d j.val := by
    have hi := pos i
    have hj := pos j
    cases d with
    | x =>
      simp only [step, Prod.ext_iff, row]
      by_cases hr : i.val.1 = j.val.1
      · rw [labels_row i j hr] at hi
        omega
      · simp [hr]
    | y =>
      have hc : (h.cell i).val.2 = (h.cell j).val.2 ↔ i.val.2 = j.val.2 := by
        change column ν' lam' (Fin.cast h.count (index i)) =
          column ν' lam' (Fin.cast h.count (index j)) ↔ _
        rw [(column ν' lam').injective.eq_iff, ← column_index i, ← column_index j,
          (column ν lam).injective.eq_iff]
        exact (finCongr h.count).injective.eq_iff
      simp only [step, Prod.ext_iff, row, hc]
  simp only [skewMat, he]

/-- The scheme ideal of the framed matrix graph reindexes across gaps. -/
theorem Inserted.graphIdeal (μ : YoungDiagram) :
    Aideal ν μ lam = (Aideal ν' μ lam').comap (MvPolynomial.rename
      (acoordEquiv (ν := μ) h.cells)) :=
  aidealReindex ν μ lam ν' lam' h.cells h.matrices

end MacdonaldFlow.Component
