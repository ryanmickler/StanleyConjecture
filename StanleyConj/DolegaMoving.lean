import StanleyConj.DolegaDiagram
import StanleyConj.DolegaLabelSizes
import StanleyConj.DolegaRowsShifts
import StanleyConj.DolegaRefinementHaiman
import StanleyConj.DolegaRefinementDisjoint

/-!
# The diagram of the moving ideals

This file applies the general construction to the ideals (2) of
`notes/macdonald_cumulants/schur_positivity.md` and obtains the endpoint algebras (3), over the
polynomial ring in the d shifts of d + 1 inputs. The first input is not shifted.

The file has one hypothesis, `Dolega.Moving.DisjointCharts`, proved in
`StanleyConj.DolegaComparison`. It describes the ordered covers over the open set where all shifts
are different. The relations over the whole base follow from it, because the covers are flat. Given
graded projections on the endpoint algebras as well, `Dolega.Moving.relativeResolution` constructs
the resolution (5).
-/

namespace Dolega.Moving
noncomputable section
open Classical Refinement MvPolynomial UnionCorr

variable {d : ℕ} (lam : Fin (d + 1) → YoungDiagram)

/-- The polynomial ring over ℂ in the d shifts. -/
abbrev Base (d : ℕ) := MvPolynomial (Fin d) ℂ

/-- The chart of each shifted input, with its own labels. -/
def reference : Charts (Base d) (input lam) := fun i =>
  ⟨Rows.rowSum lam {i}, Rows.chartMap lam {i} (Rows.shift d), by
    rw [input_size, Rows.size_rowSum, Finset.sum_singleton]⟩

/-- The chart of each block of an allocation, given by the ideal (2) for the inputs in that block.
-/
def families (π : Setoid (Fin (d+1))) (a : Allocation (input lam) π) :
    Charts (Base d) a.val := fun B =>
  ⟨Rows.rowSum lam (members π B), Rows.chartMap lam (members π B) (Rows.shift d),
    allocation_size lam π a B⟩

/-- Each horizontal coordinate differs from the shift of its input by a nilpotent. The exponent is
the length of the bottom row of the input. -/
theorem supported :
    Supported (Rows.shift d) (input lam) (coordinate (chartBlocks (reference lam))) := by
  apply supported_charts
  intro i
  refine ⟨(lam i).rowLen 0, ?_⟩
  change _ ∈ (chartFamilyEquiv _ (Rows.chartMap lam {i} (Rows.shift d))).val
  rw [Rows.chartFamilyEquiv_chartMap]
  have h : Rows.generator lam {i} (Rows.shift d) 0 ∈ Rows.movingIdeal lam {i} (Rows.shift d) :=
    Ideal.subset_span (Set.mem_range_self _)
  simpa only [Rows.generator, pow_zero, mul_one, Finset.prod_singleton] using h

/-- The powers of the product of all differences between shifts of different inputs. -/
def denominators (d : ℕ) : Submonoid (Base d) :=
  Submonoid.powers (Rows.crossProduct (fun i => ({i} : Finset (Fin (d+1)))) (Rows.shift d))

/-- The product of the differences is not nilpotent, so the open set of pairwise different shifts is
dense. -/
theorem zero_not_mem_denominators : (0 : Base d) ∉ denominators d := by
  intro h
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp h
  exact pow_ne_zero n (Rows.crossProduct_shift_ne_zero
    (G := fun i => ({i} : Finset (Fin (d+1)))) (fun i j hij => by simpa using hij)) hn

/-- The comparison of the ordered covers over the open set of pairwise different shifts, for the
shapes `lam` and every set partition. It is a hypothesis in this file and is proved in
`StanleyConj.DolegaComparison`. -/
def DisjointCharts : Prop :=
  ∀ π, DisjointComparison (denominators d) (coordinate (chartBlocks (reference lam)))
    (chartIdeals (families lam π))

/-- The comparison over the open set determines the relations over the whole base, by the flatness
of the ordered covers. -/
theorem presents (h : DisjointCharts lam) (π : Setoid (Fin (d+1))) :
    Presents (coordinate (chartBlocks (reference lam))) (chartIdeals (families lam π)) :=
  chartPresentation _ _ zero_not_mem_denominators (h π).presentsOn

/-- The diagram of the algebras (3) of the moving ideals on all set partitions. -/
def orderedDiagram (h : DisjointCharts lam) :=
  diagram (presents lam h)

/-- The comparison over the open set and the graded projections give the relative resolution.
Finiteness, flatness, the local isomorphisms and the exactness of the complex are proved. -/
theorem relativeResolution (h : DisjointCharts lam)
    {f : Setoid (Fin (d+1)) → MvPolynomial (Fin 2) ℤ}
    (hg : HasPieces (orderedDiagram lam h) f) : Nonempty (RelativeResolution f) :=
  resolution_of_presents (by simp) (presents lam h) (supported lam) ⟨0, rfl⟩
    (fun j => ⟨j.succ, rfl⟩) (fun π => chartProduct_finite_flat (families lam π)) hg

end
end Dolega.Moving
