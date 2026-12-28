import StanleyConj.GenKTTGrading

/-!
# The two vertical corrections of Geometric KTT

Let `T`, `A` and `B` have simultaneous coordinates (`SplitCoordinates`). Each coordinate of a
child has two weights for the torus of the plane: the child's own weight and the weight
transported from `T`. This file combines the two into one grading of the child cone by the direct
sum of two copies of the weight lattice (`JointBasis`). The difference of the two vertical weights
is an additive function on this lattice, that is, a one-parameter subgroup of the torus that acts
on the child cone. These are the corrections `γ_A` and `γ_B` in (1) and (8) of
`notes/geometric_ktt/gktt_weights.md`. Each of them preserves the ideal of its child cone
(`gamma_left_homogeneous`, `gamma_right_homogeneous`).

A `Refinement` is a pair of gradings of the two child cones by one character lattice, compatible
with these weights. `GenKTTCoefficient` proves the product formula for every refinement.
-/

open MvPolynomial Geo SymFun
noncomputable section
namespace UnionCorr.KTT

/-- Basis of the joint character lattice. The first summand records a child's own weight and
the second the weight transported from `T`. Both include the dilation degree. -/
abbrev JointBasis := TBasis ⊕ TBasis

/-- The first component of a joint weight: the child's own weight. -/
def original : (JointBasis →₀ ℤ) →+ PlaneDegree where
  toFun w := Finsupp.equivFunOnFinite.symm (fun i => w (.inl i))
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- The second component of a joint weight: the weight transported from the parent. -/
def shifted : (JointBasis →₀ ℤ) →+ PlaneDegree where
  toFun w := Finsupp.equivFunOnFinite.symm (fun i => w (.inr i))
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- The joint weight with first component `v` and second component `w`. -/
def jointWeight (v w : PlaneDegree) : JointBasis →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim v w)

/-- The first component of `jointWeight v w` is `v`. -/
@[simp] theorem original_jointWeight (v w : PlaneDegree) :
    original (jointWeight v w) = v := by ext; rfl

/-- The second component of `jointWeight v w` is `w`. -/
@[simp] theorem shifted_jointWeight (v w : PlaneDegree) :
    shifted (jointWeight v w) = w := by ext; rfl

/-- An ideal that is homogeneous for each of two gradings by plane weights is homogeneous for
the joint grading. The proof takes homogeneous components for one grading after the other. -/
theorem joint_homogeneous {σ : Type} {I : Ideal (MvPolynomial σ ℂ)}
    {v w : σ → PlaneDegree} (hv : IsHomogeneousIdeal v I) (hw : IsHomogeneousIdeal w I) :
    IsHomogeneousIdeal (fun i => jointWeight (v i) (w i)) I := by
  apply MacdonaldFlow.Component.homogeneous_joint _ _
    (fun i : Bool => if i then shifted else original)
  · intro x y h
    ext i
    cases i with
    | inl j => exact DFunLike.congr_fun (h false) j
    | inr j => exact DFunLike.congr_fun (h true) j
  · rintro (_ | _)
    · simpa using hv
    · simpa using hw

/-- The vertical weight under `w` minus the vertical weight under `v`, for two additive maps
`v` and `w` from a lattice to plane weights. It is an additive function on the lattice, that
is, a one-parameter subgroup of the torus with this character lattice. -/
def verticalDifference {L : Type} (v w : (L →₀ ℤ) →+ PlaneDegree) : (L →₀ ℤ) →+ ℤ :=
  (Finsupp.applyAddHom TBasis.e2).comp (w - v)

/-- The additive map `v` to plane weights with `r` added to the vertical component. On tori, it
multiplies the action of the plane given by `v` by the one-parameter subgroup `r`, evaluated at
the vertical parameter. -/
def verticalTwist {L : Type} (v : (L →₀ ℤ) →+ PlaneDegree)
    (r : (L →₀ ℤ) →+ ℤ) : (L →₀ ℤ) →+ PlaneDegree :=
  v + (Finsupp.singleAddHom TBasis.e2).comp r

/-- If `v a` and `w a` have the same horizontal weight and the same dilation degree, then
twisting `v` by the vertical difference of `v` and `w` gives `w a` at the lattice element `a`. -/
theorem verticalTwist_difference {L : Type} (v w : (L →₀ ℤ) →+ PlaneDegree)
    (a : L →₀ ℤ) (hx : w a .e1 = v a .e1) (hd : w a .deg = v a .deg) :
    verticalTwist v (verticalDifference v w) a = w a := by
  change v a + Finsupp.single TBasis.e2 (w a .e2 - v a .e2) = w a
  ext i
  cases i <;> simp [hx, hd]

namespace SplitCoordinates

variable {T A B : Triple} (S : SplitCoordinates T A B)

/-- The grading of the cone of `A` by joint weights. The monomial point of `B` is assumed to
lie on its union correspondence. This is the hypothesis under which the transported weights
grade the ideal (`left_homogeneous`). -/
def leftGrading (hB : B.OnU) : ConeGrading S.left JointBasis where
  weight i := jointWeight (S.left.weight i) (S.transported (.inl i))
  homogeneous := joint_homogeneous S.left.homogeneous (S.left_homogeneous hB)
  physical := original
  restrict_weight _ := original_jointWeight _ _

/-- The grading of the cone of `B` by joint weights. The monomial point of `A` is assumed to
lie on its union correspondence. -/
def rightGrading (hA : A.OnU) : ConeGrading S.right JointBasis where
  weight i := jointWeight (S.right.weight i) (S.transported (.inr i))
  homogeneous := joint_homogeneous S.right.homogeneous (S.right_homogeneous hA)
  physical := original
  restrict_weight _ := original_jointWeight _ _

/-- The ideal of the cone of `A` is homogeneous for the integer weights `gamma`, if the
monomial point of `B` lies on its union correspondence. Thus the correction `γ_A` is a
one-parameter group that preserves the tangent cone of `A` as a scheme. -/
theorem gamma_left_homogeneous (hB : B.OnU) :
    IsHomogeneousIdeal (fun i => Finsupp.single () (S.gamma (.inl i))) S.left.coneIdeal := by
  exact StairTC.isHomogeneousIdeal_comp (S.leftGrading hB).weight
    ((Finsupp.singleAddHom ()).comp (verticalDifference original shifted)) _
    (S.leftGrading hB).homogeneous

/-- The ideal of the cone of `B` is homogeneous for the integer weights `gamma`, if the
monomial point of `A` lies on its union correspondence. Thus the correction `γ_B` is a
one-parameter group that preserves the tangent cone of `B` as a scheme. -/
theorem gamma_right_homogeneous (hA : A.OnU) :
    IsHomogeneousIdeal (fun i => Finsupp.single () (S.gamma (.inr i))) S.right.coneIdeal := by
  exact StairTC.isHomogeneousIdeal_comp (S.rightGrading hA).weight
    ((Finsupp.singleAddHom ()).comp (verticalDifference original shifted)) _
    (S.rightGrading hA).homogeneous

/-- Gradings of the two child cones by one character lattice, with basis `L`, that refine the
given weights. The fields named `physical` refer to the torus of the plane. Those of `left` and
`right` map the lattice weights of each child to its own plane weights. The field `physical` of
the refinement is one map for both children and gives the weights transported from `T`. The
data include no identity of Hilbert functions or K-polynomials. -/
structure Refinement (L : Type) where
  /-- A grading of the cone of `A` that refines its own plane weights. -/
  left : ConeGrading S.left L
  /-- A grading of the cone of `B` that refines its own plane weights. -/
  right : ConeGrading S.right L
  /-- The map from the lattice to the plane weights transported from `T`. -/
  physical : (L →₀ ℤ) →+ PlaneDegree
  /-- On each coordinate of `A`, `physical` gives the transported weight. -/
  left_eq : ∀ i, physical (left.weight i) = S.transported (.inl i)
  /-- On each coordinate of `B`, `physical` gives the transported weight. -/
  right_eq : ∀ i, physical (right.weight i) = S.transported (.inr i)

/-- The refinement given by the joint weights. It exists when the monomial points of both
children lie on their union correspondences. The two children use the same lattice here.
`SplitCoordinates.independent` in `GenKTTFactorization` gives them separate lattices. -/
def joint (hA : A.OnU) (hB : B.OnU) : S.Refinement JointBasis where
  left := S.leftGrading hB
  right := S.rightGrading hA
  physical := shifted
  left_eq _ := shifted_jointWeight _ _
  right_eq _ := shifted_jointWeight _ _

namespace Refinement

variable {S} {L : Type} (D : S.Refinement L)

/-- The correction `γ_A` as an additive function on the lattice: the transported vertical
weight minus the vertical weight for the action of the plane on `A`. -/
def gammaA : (L →₀ ℤ) →+ ℤ := verticalDifference D.left.physical D.physical

/-- The correction `γ_B` as an additive function on the lattice: the transported vertical
weight minus the vertical weight for the action of the plane on `B`. -/
def gammaB : (L →₀ ℤ) →+ ℤ := verticalDifference D.right.physical D.physical

/-- On the lattice weight of a coordinate of `A`, the function `gammaA` equals `gamma`, the
weight of the correction in (1) of `gktt_weights.md`. -/
theorem gammaA_weight (i : S.left.Coord) :
    D.gammaA (D.left.weight i) = S.gamma (.inl i) := by
  change D.physical (D.left.weight i) .e2 - D.left.physical (D.left.weight i) .e2 = _
  rw [D.left_eq, D.left.restrict_weight]
  rfl

/-- On the lattice weight of a coordinate of `B`, the function `gammaB` equals `gamma`, the
weight of the correction in (1) of `gktt_weights.md`. -/
theorem gammaB_weight (i : S.right.Coord) :
    D.gammaB (D.right.weight i) = S.gamma (.inr i) := by
  change D.physical (D.right.weight i) .e2 - D.right.physical (D.right.weight i) .e2 = _
  rw [D.right_eq, D.right.restrict_weight]
  rfl

/-- On the coordinates of `A`, the action of the plane on `A` twisted by `γ_A` is the action
transported from `T`. -/
theorem twist_left (i : S.left.Coord) :
    verticalTwist D.left.physical D.gammaA (D.left.weight i) = D.physical (D.left.weight i) := by
  apply verticalTwist_difference
  · rw [D.left_eq, D.left.restrict_weight]
    exact S.horizontal (.inl i)
  · rw [D.left_eq, D.left.restrict_weight, transported, S.parent.degree, S.left.degree]

/-- On the coordinates of `B`, the action of the plane on `B` twisted by `γ_B` is the action
transported from `T`. -/
theorem twist_right (i : S.right.Coord) :
    verticalTwist D.right.physical D.gammaB (D.right.weight i) = D.physical (D.right.weight i) := by
  apply verticalTwist_difference
  · rw [D.right_eq, D.right.restrict_weight]
    exact S.horizontal (.inr i)
  · rw [D.right_eq, D.right.restrict_weight, transported, S.parent.degree, S.right.degree]

end Refinement
end SplitCoordinates
end UnionCorr.KTT
