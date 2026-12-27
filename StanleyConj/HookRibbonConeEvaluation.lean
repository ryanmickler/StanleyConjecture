import StanleyConj.HookRibbonConeComparison
import StanleyConj.HookRibbonConeProduct
import StanleyConj.HookRibbonCotangentY

/-!
# The equivariant coefficient from the coordinate ring of the hook cone

For positive residual ranks, compare the cone ring directly with the
ring of the matrix cone times a polynomial ring. The affine dimension in
Theorem 1 of `bdd_hook_germ.md` (commit `52e4bc7`) gives the required
count of linear equations. The theorem below assumes the graded quotient
isomorphism. The matching of the torus directions on matrix entries and
pivots is an additional hypothesis for the refined character, beyond the
physical statement of that note.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Circular

variable {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}
  {σ L H : Type} [Fintype σ] {a b : ℕ}

/-- The grading on the tangent cone may be finer than the one on the
matrix germ. It suffices that the restricted characters agree on the
two matrices and the two pivots. -/
theorem evaluate_tangentCone_Y_of_weights (v : YCoord (a+b+1) → L →₀ ℤ)
    (u : (L →₀ ℤ) →+ (σ → ℤ)) (c : Chamber σ (a+b+1))
    (hv : IsPositiveGrading v)
    (hJ : IsHomogeneousIdeal v (tangentConeIdeal (Yideal a b)))
    (hc : ∀ i, laurent (u (v i)) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) (wY a b i))
    (hV : VRegular a b) (hZ : PivotFibre a b) :
    evaluate u (kPoly v (tangentConeIdeal (Yideal a b))) = matrixK a b c := by
  have h := c.admissible.distinct
  have hk := eval_kPoly_of_common v (wY a b) (tangentConeIdeal (Yideal a b))
    hv (wY_positive a b) hJ
    (isHomogeneousIdeal_tangentConeIdeal_self _ _ (Yideal_homogeneous a b))
    (fun γ => laurent (u γ))
    (matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values))
    (by simp [laurent]) Finsupp.prod_zero_index (fun x y => by rw [map_add, laurent_add])
    (matrixCharacter_add h.beta h.X_ne h.Y_ne) hc
  rw [kPoly_tangentCone_Y_eq_Z hV hZ] at hk
  exact hk

/-- The total degree of a character on a grading of the union tangent cone. -/
def coneDegree (D : ConeGrading A L) : (L →₀ ℤ) →+ ℤ :=
  (Finsupp.applyAddHom TBasis.deg).comp D.physical

/-- Every ambient coordinate of the cone has degree one. -/
theorem coneDegree_weight (D : ConeGrading A L) (i : A.Coord) : coneDegree D (D.weight i) = 1 := by
  change D.physical (D.weight i) .deg = 1
  rw [D.restrict_weight, A.degree]

variable [Fintype H] [DecidableEq L]

/-- **Equivariant product formula from a quotient isomorphism.**
For positive residual ranks the matrix cone is embedded in its tangent
space. The multiset difference gives all linear equation weights and
their number. A squarefree initial ideal of the pivot fibre gives the
remaining K-polynomial. -/
theorem restrictedCoefficient_of_quotient (D : ConeGrading A L)
    (u : (L →₀ ℤ) →+ (σ → ℤ)) (c : Chamber σ (a+b+1))
    (v : YCoord (a+b+1) → L →₀ ℤ) (f : H → L →₀ ℤ)
    (ha : 0 < a) (hb : 0 < b) (hs : lam.size = μ.size + ν.size)
    (hd : Fintype.card H + ((a+b+1)^2+1) = 2*lam.size)
    (hv : ∀ i, coneDegree D (v i) = 1) (hf : ∀ i, coneDegree D (f i) = 1)
    (hJ : IsHomogeneousIdeal v (tangentConeIdeal (Yideal a b)))
    {e : (MvPolynomial A.Coord ℂ ⧸ A.coneIdeal) ≃ₐ[ℂ]
      (MvPolynomial (YCoord (a+b+1) ⊕ H) ℂ ⧸
        (tangentConeIdeal (Yideal a b)).map (rename Sum.inl))}
    (he : GradedQuotientEquiv D.weight (Sum.elim v f) e)
    (hc : ∀ i, laurent (u (v i)) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) (wY a b i))
    (hi : PivotSquarefreeInitial a b) :
    restrictedCoefficient D u =
      ((equationWeights D.weight v f).map fun γ => 1 - laurent (u γ)).prod * matrixK a b c ∧
    (equationWeights D.weight v f).card + ((a+b+1)^2+1) = 2*lam.size := by
  classical
  obtain ⟨hK, hn⟩ := he.product hJ (coneDegree_weight D) hv hf
    tangentCone_Y_no_constant (tangentCone_Y_no_linear ha hb)
  constructor
  · obtain ⟨hZ, _⟩ := pivotSquarefreeInitial_iff.mp hi
    have hp : IsPositiveGrading v := ⟨coneDegree D, fun i => by rw [hv]; decide⟩
    rw [restrictedCoefficient, ite_eq_left hs]
    change evaluate u (kPoly D.weight A.coneIdeal) = _
    rw [hK, evaluate_altSumM u _ _ (kPoly_support_finite v hp _ hJ),
      evaluate_tangentCone_Y_of_weights v u c hp hJ hc (vRegular_of_pivotFibre hZ) hZ]
  · rw [matrix_coord_card, ambient_card A hs] at hn
    omega

end SymFun.HookRibbon.Characters
