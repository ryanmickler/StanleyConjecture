import StanleyConj.GenStanleyChamberWalls
import StanleyConj.S6HiddenStructure
import StanleyConj.S6StanleySumsObs

/-!
# The Petersen-to-one-edge wall

The weights use the lexicographic Plucker coordinates of
`checks/chamber_fan_c2.json`. The wall weight is the sum of the primitive rays
of the common facet of representatives 5 and 3, divided by their common
factor. Uniform shifts make the wall weight and the two opposite directions
nonnegative. `checks/stanley_chambers.py c2` checks the initial ideals, their
refinements, and their cycles over the rationals. The Lean application below
states the ideal-level inputs explicitly and does not use the Sage check as
an axiom.
-/

open MvPolynomial

namespace UnionCorr.FrameSums.C2

open S6

noncomputable section

private abbrev Coord := YCoord 3

/-- A point in the relative interior of the computed common facet, shifted by `3`. -/
def petersenWallWeight (k : Coord) : ℕ :=
  [1, 5, 4, 2, 1, 6, 4, 1, 5, 1, 5, 1, 5, 2, 0, 5, 4, 2, 1, 5].getD (c2Idx k) 0

/-- The direction into the Petersen chamber, shifted by `1`. -/
def petersenWallDirection (k : Coord) : ℕ :=
  [1, 1, 2, 0, 1, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 1, 2, 0, 1, 1].getD (c2Idx k) 0

/-- The opposite direction into the one-edge chamber, shifted by `1`. -/
def oneEdgeWallDirection (k : Coord) : ℕ := 2 - petersenWallDirection k

private abbrev L := Option Coord →₀ ℤ

private def wallCoordinate : Coord := .c (.A 2 1)

/-- A primitive equation of the computed common facet. With lexicographic
indices starting at zero it is `c + t₂ - t₃ - t₅ - t₁₃`. -/
def petersenWallChar : L :=
  Finsupp.single (some wallCoordinate) 1 -
    Finsupp.single (some (.c (.A 2 2))) 1 -
    Finsupp.single (some (.c (.A 1 1))) 1 -
    Finsupp.single (some (.c (.B 2 1))) 1 +
    Finsupp.single none 1

private def wallCoordinateEval : L →+ ℤ := Finsupp.applyAddHom (some wallCoordinate)

/-- Restriction modulo the primitive wall character, represented in the
frame lattice by eliminating its coordinate with coefficient `1`. -/
def petersenWallRestriction : L →+ L := wallProjection petersenWallChar wallCoordinateEval

private theorem wallCoordinateEval_char : wallCoordinateEval petersenWallChar = 1 := by
  simp [wallCoordinateEval, petersenWallChar, wallCoordinate]

/-- The computed facet direction and its two perturbations respect the Plucker pairing. -/
theorem petersenWall_frameWeights :
    IsFrameWeight frame2 petersenWallWeight ∧ IsFrameWeight frame2 petersenWallDirection ∧
      IsFrameWeight frame2 oneEdgeWallDirection :=
  ⟨⟨6, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩⟩

/-- Pair a frame character with a weight, using the pair containing `a_p`
to evaluate `c`. -/
def evalWeight (v : Coord → ℕ) : L →+ ℤ :=
  Finsupp.liftAddHom (fun b => AddMonoidHom.mulLeft
    (b.elim ((v .ap : ℤ) + (v (complE .ap) : ℤ)) fun k => (v k : ℤ)))

private theorem evalWeight_single (v : Coord → ℕ) (b : Option Coord) :
    evalWeight v (Finsupp.single b 1) =
      b.elim ((v .ap : ℤ) + (v (complE .ap) : ℤ)) fun k => (v k : ℤ) := by
  simp [evalWeight]

/-- The wall weight annihilates the primitive wall character, and the two
directions pair with it by `4` and `-4`, respectively. -/
theorem petersenWall_pairing :
    evalWeight petersenWallWeight petersenWallChar = 0 ∧
    evalWeight petersenWallDirection petersenWallChar = 4 ∧
    evalWeight oneEdgeWallDirection petersenWallChar = -4 := by
  simp only [petersenWallChar, map_sub, map_add, evalWeight_single, Option.elim,
    wallCoordinate]
  decide

/-- Restriction to the computed wall has cyclic kernel with the stated
primitive generator and retains the scalar grading. -/
theorem petersenWall_restriction :
    (∀ γ, petersenWallRestriction γ = 0 ↔ ∃ n : ℤ, n • petersenWallChar = γ) ∧
      ContainsScalings (petersenWallRestriction ∘ frameWt frame2) := by
  refine ⟨wallProjection_ker _ _ wallCoordinateEval_char, ?_⟩
  apply containsScalings_wallProjection
  simp only [petersenWallChar, map_sub, map_add]
  norm_num [frameScalarDegree, Option.some_ne_none]

/-- Application to the computed Petersen-to-one-edge crossing. The wall
homogeneity and the two iterated initial ideal identifications are the
geometric hypotheses. No Stanley expansion or Claim K is needed. -/
theorem petersenWall_frameKPoly_sub_dvd
    {left right : Chamber frame2 (Yideal 3)}
    (hwall : Geo.IsHomogeneousIdeal (petersenWallRestriction ∘ frameWt frame2)
      (limit petersenWallWeight (Yideal 3)))
    (hl : limit petersenWallDirection (limit petersenWallWeight (Yideal 3)) = left.ideal)
    (hr : limit oneEdgeWallDirection (limit petersenWallWeight (Yideal 3)) = right.ideal) :
    (1 - AddMonoidAlgebra.single petersenWallChar 1) ∣ left.frameKPoly - right.frameKPoly := by
  let h : WallDegenerations petersenWallRestriction left right :=
    ⟨petersenWallWeight, petersenWallDirection, oneEdgeWallDirection,
      petersenWall_frameWeights.1, petersenWall_frameWeights.2.1, petersenWall_frameWeights.2.2,
      hwall, hl, hr⟩
  exact h.frameKPoly_sub_dvd petersenWall_restriction.2 _ petersenWall_restriction.1

/-- The two stored cycles have the same unique attracting diagram. Its
unsigned multiplicities on the Petersen and one-edge sides are `7` and `6`.
This theorem is about the coefficient tables, not their ideal realizations. -/
theorem petersenWall_tables :
    ∃ A, IsAttracting frame2 (c2Rep 0) A ∧ IsAttracting frame2 (c2Rep 1) A ∧
      c2Rep 0 A = 7 ∧ c2Rep 1 A = 6 := by
  let A := designX 2 false
  have h₀ : designX (c2RepType 0).1 (c2RepType 0).2.1 = A := by decide
  have h₁ : designX (c2RepType 1).1 (c2RepType 1).2.1 = A := by decide
  have hl := c2Rep_attracting 0
  have hr := c2Rep_attracting 1
  rw [h₀] at hl
  rw [h₁] at hr
  exact ⟨A, hl.1, hr.1, hl.2.trans (by decide), hr.2.trans (by decide)⟩

private def wallBoxes : List (Coord × ℤ) :=
  [(wallCoordinate, 1), (.c (.A 2 2), -1), (.c (.A 1 1), -1), (.c (.B 2 1), -1)]

private def fixedOutsideWall : List Coord :=
  [.ap, .c (.A 1 0), .c (.B 2 0), .c (.B 0 0), .c (.A 0 1), .c (.B 0 2)]

/-- The change of the unsigned table, oriented as Petersen minus one-edge.
The six outside boxes are fixed. On the four boxes with nonzero coefficients
in the wall character, the change at a transversal is minus the coefficient
of `c` in that character minus the sum of the coefficients of the upper choices.
Rows with zero change are omitted. -/
def petersenWallChanges : List (List Coord × ℤ) :=
  ((wallBoxes.map Prod.fst).sublists.map fun S =>
    (fixedOutsideWall ++ wallBoxes.map (fun p => if p.1 ∈ S then p.1 else complE p.1),
      -1 - (wallBoxes.filterMap fun p => if p.1 ∈ S then some p.2 else none).sum)).filter
    fun p => p.2 != 0

private def expandedRows (rows : List (List Coord × ℤ)) : List (List Coord × ℤ) :=
  rows.flatMap fun p => List.replicate p.2.toNat (p.1, 1)

private theorem expand_nonnegative_rows (rows : List (List Coord × ℤ))
    (h : ∀ p ∈ rows, 0 ≤ p.2) :
    finsuppOfList rows = finsuppOfList (expandedRows rows) := by
  induction rows with
  | nil => rfl
  | cons p rows ih =>
    have hp := Int.toNat_of_nonneg (h p (by simp))
    simp only [expandedRows, List.flatMap_cons, finsuppOfList, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, List.map_replicate, List.sum_replicate]
    have hs : p.2.toNat • Finsupp.single p.1.toFinset (1 : ℤ) =
        Finsupp.single p.1.toFinset p.2 := by
      change p.2.toNat • (Finsupp.singleAddHom p.1.toFinset) (1 : ℤ) =
        (Finsupp.singleAddHom p.1.toFinset) p.2
      rw [← map_nsmul, nsmul_eq_mul, mul_one, hp]
    rw [hs]
    exact congrArg (_ + ·) (ih (fun q hq => h q (by simp [hq])))

/-- The two stored tables differ by exactly the four-box formula in
`petersenWallChanges`. This is a finite identity of multiplicity functions,
independent of their realization by the wall and its two refinements. -/
theorem petersenWall_table_difference :
    c2Rep 0 - c2Rep 1 = finsuppOfList petersenWallChanges := by
  let plus := petersenWallChanges.filter fun p => 0 < p.2
  let minus := (petersenWallChanges.filter fun p => p.2 < 0).map fun p => (p.1, -p.2)
  have hp : (HiddenStructure.toFinsetList (expandedRows (c2RepList.getD 0 [] ++ minus))).Perm
      (HiddenStructure.toFinsetList (expandedRows (c2RepList.getD 1 [] ++ plus))) := by
    decide
  have hd : finsuppOfList petersenWallChanges =
      finsuppOfList plus - finsuppOfList minus := by
    dsimp only [plus, minus]
    have hn : ∀ p ∈ petersenWallChanges, p.2 ≠ 0 := by decide
    generalize he : petersenWallChanges = l at *
    clear he plus minus hp
    induction l with
    | nil => simp [finsuppOfList]
    | cons p l ih =>
      have hp := hn p (by simp)
      have hl := ih (fun q hq => hn q (by simp [hq]))
      rcases lt_or_gt_of_ne hp with h | h
      · have h' : ¬ 0 < p.2 := by omega
        simp [finsuppOfList, h, h', List.map_cons, Finsupp.single_neg] at hl ⊢
        rw [hl]
        abel
      · have h' : ¬ p.2 < 0 := by omega
        simp [finsuppOfList, h, h', List.map_cons] at hl ⊢
        rw [hl]
        abel
  have h := HiddenStructure.finsuppOfList_perm hp
  rw [← expand_nonnegative_rows _ (by decide), ← expand_nonnegative_rows _ (by decide)] at h
  simp only [finsuppOfList, List.map_append, List.sum_append] at h
  change c2Rep 0 + finsuppOfList minus = c2Rep 1 + finsuppOfList plus at h
  rw [hd]
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)

end

end UnionCorr.FrameSums.C2
