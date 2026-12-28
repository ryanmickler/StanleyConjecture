import StanleyConj.GenKTTComparison
import StanleyConj.GenKTTEvaluation
import StanleyConj.GenKTTSupport

/-!
# Geometric KTT and independent torus parameters

This file deduces the applications of Geometric KTT from simultaneous coordinates. The first is
equation (2) of `notes/geometric_ktt/gktt_weights.md` with separate torus elements `ζ_A` and `ζ_B`
for the two children. For this, the joint weights of `A` and of `B` are placed in two separate
copies of the joint character lattice (`SplitCoordinates.independent`). The second is
`KTTStatement`, the chart form of the statement proved in
`notes/geometric_ktt/horn_separation.md`, §6.

The results named `GeometricKTT.…` assume the existence of simultaneous coordinates as a
hypothesis. `GenKTTAmbientTheorem` proves this hypothesis, and `GenKTTMacdonald` states the
resulting product formula for every essential Horn splitting of a triple on the union
correspondence.
-/

open Geo SymFun

noncomputable section
namespace UnionCorr.KTT

/-- Basis of the direct sum of two copies of the joint character lattice, one for each child. -/
abbrev ProductBasis := JointBasis ⊕ JointBasis

/-- The projection from the direct sum to the lattice of `A`. -/
def projA : (ProductBasis →₀ ℤ) →+ (JointBasis →₀ ℤ) where
  toFun w := Finsupp.equivFunOnFinite.symm (fun i => w (.inl i))
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- The projection from the direct sum to the lattice of `B`. -/
def projB : (ProductBasis →₀ ℤ) →+ (JointBasis →₀ ℤ) where
  toFun w := Finsupp.equivFunOnFinite.symm (fun i => w (.inr i))
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- The inclusion of the lattice of `A` in the direct sum. -/
def inclA : (JointBasis →₀ ℤ) →+ (ProductBasis →₀ ℤ) where
  toFun w := Finsupp.equivFunOnFinite.symm (Sum.elim w 0)
  map_zero' := by ext i; cases i <;> rfl
  map_add' _ _ := by ext i; cases i <;> simp

/-- The inclusion of the lattice of `B` in the direct sum. -/
def inclB : (JointBasis →₀ ℤ) →+ (ProductBasis →₀ ℤ) where
  toFun w := Finsupp.equivFunOnFinite.symm (Sum.elim 0 w)
  map_zero' := by ext i; cases i <;> rfl
  map_add' _ _ := by ext i; cases i <;> simp

/-- The additive map on the direct sum that is `a` on the lattice of `A` and `b` on the lattice
of `B`. -/
def together (a b : (JointBasis →₀ ℤ) →+ PlaneDegree) : (ProductBasis →₀ ℤ) →+ PlaneDegree :=
  a.comp projA + b.comp projB

/-- On the lattice of `A`, the map `together a b` is `a`. -/
@[simp] theorem together_inclA (a b : (JointBasis →₀ ℤ) →+ PlaneDegree)
    (w : JointBasis →₀ ℤ) : together a b (inclA w) = a w := by
  have ha : projA (inclA w) = w := by ext; rfl
  have hb : projB (inclA w) = 0 := by ext; rfl
  simp [together, ha, hb]

/-- On the lattice of `B`, the map `together a b` is `b`. -/
@[simp] theorem together_inclB (a b : (JointBasis →₀ ℤ) →+ PlaneDegree)
    (w : JointBasis →₀ ℤ) : together a b (inclB w) = b w := by
  have ha : projA (inclB w) = 0 := by ext; rfl
  have hb : projB (inclB w) = w := by ext; rfl
  simp [together, ha, hb]

namespace SplitCoordinates

variable {T A B : Triple} (S : SplitCoordinates T A B)

/-- The refinement in which the coordinates of `A` have their joint weights in the first copy
of the joint lattice and those of `B` in the second copy. The two tori then act independently,
also when the two children are equal. The monomial points of both children must lie on their
union correspondences. -/
def independent (hA : A.OnU) (hB : B.OnU) : S.Refinement ProductBasis where
  left := {
    weight i := inclA ((S.leftGrading hB).weight i)
    physical := together original 0
    homogeneous := StairTC.isHomogeneousIdeal_comp _ inclA _ (S.leftGrading hB).homogeneous
    restrict_weight i := (together_inclA _ _ _).trans ((S.leftGrading hB).restrict_weight i) }
  right := {
    weight i := inclB ((S.rightGrading hA).weight i)
    physical := together 0 original
    homogeneous := StairTC.isHomogeneousIdeal_comp _ inclB _ (S.rightGrading hA).homogeneous
    restrict_weight i := (together_inclB _ _ _).trans ((S.rightGrading hA).restrict_weight i) }
  physical := together shifted shifted
  left_eq i := (together_inclA _ _ _).trans ((S.joint hA hB).left_eq i)
  right_eq i := (together_inclB _ _ _).trans ((S.joint hA hB).right_eq i)

variable {μ ν lam : YoungDiagram} {I J K : Finset ℕ}
    (C : SplitCoordinates (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K))

/-- **Equation (2) with independent torus elements.** Let `|λ| = |μ| + |ν|`, and let
`(I, J, K)` be a row splitting of `T = (μ, ν; λ)` whose factors `A` and `B` have monomial
points on their union correspondences. Given simultaneous coordinates, let `G_T`, `G_A` and
`G_B` be the equivariant coefficients for the grading `independent`. Then

    G_T(q, t; ζ_A, ζ_B) = t^Δ G_A(q, t; γ_A(t⁻¹) ζ_A) G_B(q, t; γ_B(t⁻¹) ζ_B).

The elements `ζ_A` and `ζ_B` are additive maps from the joint lattice to plane weights. They
replace the characters of the two tori by monomials in `q` and `t`. The theorems
`Refinement.gammaA_weight` and `Refinement.gammaB_weight` in `GenKTTAction` give the exponents
of the corrections. -/
theorem eval_independent (hs : lam.size = μ.size + ν.size) (hspl : IsSplitting μ ν lam I J K)
    (hA : (fac1 μ ν lam I J K).OnU) (hB : (fac2 μ ν lam I J K).OnU)
    (ζA ζB : (JointBasis →₀ ℤ) →+ PlaneDegree) :
    let D := C.independent hA hB
    evalEquivariantMacPair D.parent (D.physical + together ζA ζB) = macT ^ columnOverlap lam K *
      evalEquivariantMacPair D.left (verticalTwist D.left.physical D.gammaA + ζA.comp projA) *
      evalEquivariantMacPair D.right (verticalTwist D.right.physical D.gammaB + ζB.comp projB) := by
  let D := C.independent hA hB
  dsimp only
  rw [eval_relative D hs hspl]
  refine congrArg₂ (· * ·) (congrArg (_ * ·) (eval_congr D.left ?_)) (eval_congr D.right ?_)
  · intro i
    rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply]
    refine congrArg₂ (· + ·) rfl ?_
    change together ζA ζB (inclA ((C.leftGrading hB).weight i)) =
      ζA (projA (inclA ((C.leftGrading hB).weight i)))
    rw [together_inclA, show projA (inclA ((C.leftGrading hB).weight i)) =
      (C.leftGrading hB).weight i by ext; rfl]
  · intro i
    rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply]
    refine congrArg₂ (· + ·) rfl ?_
    change together ζA ζB (inclB ((C.rightGrading hA).weight i)) =
      ζB (projB (inclB ((C.rightGrading hA).weight i)))
    rw [together_inclB, show projB (inclB ((C.rightGrading hA).weight i)) =
      (C.rightGrading hA).weight i by ext; rfl]

end SplitCoordinates

/-- **The ambient form of Geometric KTT implies Statement 1.2.** Part (a), the equivalence of
support, is `onUnion_iff_of_isEssentialHorn`. The simultaneous coordinates of `GeometricKTT`
give the linear product of part (b) and the twisted isomorphism of part (c). -/
theorem GeometricKTT.kttStatement (h : GeometricKTT) : KTTStatement := by
  intro μ ν lam I J K hs hspl hH
  have iffU := onUnion_iff_of_isEssentialHorn hs hspl hH
  refine ⟨iffU, fun hon => ?_⟩
  obtain ⟨S⟩ := h μ ν lam I J K hs hspl hH hon
  obtain ⟨hA, hB⟩ := iffU.mp hon
  exact ⟨S.coneProdIso, S.twistedStableIso hA hB⟩

/-- **The ambient form of Geometric KTT implies the product formula for the Macdonald
coefficient.** Let `|λ| = |μ| + |ν|`, let `(I, J, K)` be an essential Horn splitting of
`T = (μ, ν; λ)`, and let the monomial point of `T` lie on the union correspondence. Then there
are simultaneous coordinates and a refinement `D` such that, for every family `P` of Macdonald
symmetric functions, `⟨J_μ J_ν, J_λ⟩` is `t^Δ` times the equivariant coefficients of the two
children at their corrections. The coordinates and the refinement do not depend on `P`. -/
theorem GeometricKTT.macPair_factorization (h : GeometricKTT)
    {μ ν lam : YoungDiagram} {I J K : Finset ℕ}
    (hs : lam.size = μ.size + ν.size) (hspl : IsSplitting μ ν lam I J K)
    (hH : IsEssentialHorn I J K) (hon : OnUnion μ ν lam) :
    ∃ (S : SplitCoordinates (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K))
      (D : S.Refinement ProductBasis), ∀ {P : YoungDiagram → SymFun QQt},
      IsMacdonaldP macQ macT P →
        macPair macQ macT P μ ν lam = macT ^ columnOverlap lam K *
          evalEquivariantMacPair D.left (verticalTwist D.left.physical D.gammaA) *
          evalEquivariantMacPair D.right (verticalTwist D.right.physical D.gammaB) := by
  obtain ⟨S⟩ := h μ ν lam I J K hs hspl hH hon
  obtain ⟨hA, hB⟩ := (onUnion_iff_of_isEssentialHorn hs hspl hH).mp hon
  exact ⟨S, S.independent hA hB, fun hP => SplitCoordinates.macPair_split _ hs hspl hP⟩

end UnionCorr.KTT
