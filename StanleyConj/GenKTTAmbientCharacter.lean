import StanleyConj.GenKTTGrading
import StanleyConj.GenKTTRegrouping
import StanleyConj.UnionTangentCoordsChange
import StanleyConj.GenTanChar

/-!
# Horizontal weights of the ambient Hilbert tangent spaces

A cell of a diagram with arm `a` and leg `l` contributes the weights `(a + 1, -l)` and
`(-a, l + 1)` to the tangent space of the Hilbert scheme. In each row the arms run through the
column numbers, so the multiset of horizontal weights depends only on the number of cells in each
column. It is therefore additive when the rows of two diagrams are combined. For the ambient
spaces of a row union this gives the equality of multiplicities used in §§1 and 6 of
`notes/geometric_ktt/gktt_weights.md`. The equations of the cones play no role.
-/

namespace UnionCorr.KTT

variable {T A B : Triple}

/-- The horizontal weights of the tangent space of the Hilbert scheme at the monomial ideal of
`ρ` are `j + 1` and `-j`, once for each cell in column `j`. Columns are numbered from 0. The
number `n` is at least the number of columns and may include empty ones. -/
theorem tangentWts_horizontal (ρ : YoungDiagram) {n : ℕ} (hn : ρ.rowLen 0 ≤ n) :
    (tangentWts ρ).map (fun w => w .e1) =
      ∑ j ∈ Finset.range n, ρ.colLen j • ({(j : ℤ) + 1, -(j : ℤ)} : Multiset ℤ) := by
  let pair (j : ℕ) : Multiset ℤ := {(j : ℤ) + 1, -(j : ℤ)}
  calc
    _ = ∑ b ∈ ρ.cells, pair (ρ.arm b) := by
      rw [tangentWts, Multiset.map_bind, Multiset.bind, Multiset.join,
        Finset.sum_eq_multiset_sum]
      simp only [pair, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, wt2_e1]
    _ = ∑ b ∈ ρ.cells, pair b.2 := by
      rw [Table.sum_cells_rows ρ le_rfl, Table.sum_cells_rows ρ le_rfl]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_range_reflect pair (ρ.rowLen i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [YoungDiagram.arm]
      congr 1
      omega
    _ = _ := by
      rw [TanChar.sum_cells_cols ρ hn]
      simp only [Finset.sum_const, Finset.card_range, pair]

/-- Adding column heights adds the full horizontal tangent multisets
of the two diagrams, with no relation required between their widths. -/
private theorem tangentWts_horizontal_add {ρ σ τ : YoungDiagram}
    (h : ∀ j, ρ.colLen j = σ.colLen j + τ.colLen j) :
    (tangentWts ρ).map (fun w => w .e1) =
      (tangentWts σ).map (fun w => w .e1) + (tangentWts τ).map (fun w => w .e1) := by
  let n := ρ.rowLen 0 + σ.rowLen 0 + τ.rowLen 0
  rw [tangentWts_horizontal ρ (n := n) (by omega),
    tangentWts_horizontal σ (n := n) (by omega),
    tangentWts_horizontal τ (n := n) (by omega), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h, add_smul]

/-- In any ambient tangent coordinates, the horizontal weights are the
three projected Hilbert tangent multisets. The total degree contributes
zero to the horizontal projection. -/
private theorem ambient_horizontal_eq (P : Ambient T) :
    Finset.univ.val.map (fun i => P.weight i .e1) =
      (tangentWts T.1).map (fun w => w .e1) +
      (tangentWts T.2.1).map (fun w => w .e1) +
      (tangentWts T.2.2).map (fun w => w .e1) := by
  have h := congrArg (Multiset.map fun w : PlaneDegree => w .e1) P.weights_eq_vtWts
  simpa only [Multiset.map_map, Function.comp_def, addDeg, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (by decide : TBasis.e1 ≠ .deg), add_zero, vtWts,
    Multiset.map_add] using h

/-- Suppose the rows of `T` are the rows of `A` and `B` together, in each of the three
diagrams. Then the multiset of horizontal weights of the ambient space of `T` is the sum of the
multisets for `A` and `B`. This holds for any ambient coordinates. No hypothesis on sizes,
tangent dimensions or the union correspondence is needed. -/
theorem RowUnion.ambientHorizontal (h : RowUnion T [A,B])
    (P : Ambient T) (Q : Ambient A) (R : Ambient B) :
    Finset.univ.val.map (fun i => P.weight i .e1) =
      Finset.univ.val.map (fun i => Q.weight i .e1) +
      Finset.univ.val.map (fun i => R.weight i .e1) := by
  obtain ⟨hμ, hν, hlam⟩ := h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hμ hν hlam
  rw [ambient_horizontal_eq P, ambient_horizontal_eq Q, ambient_horizontal_eq R,
    tangentWts_horizontal_add hμ, tangentWts_horizontal_add hν, tangentWts_horizontal_add hlam]
  ac_rfl

end UnionCorr.KTT
