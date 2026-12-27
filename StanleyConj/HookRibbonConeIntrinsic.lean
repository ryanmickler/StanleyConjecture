import StanleyConj.HookRibbonConeEvaluation
import StanleyConj.HookRibbonConeOrientation

/-!
# Refined nonnegativity from intrinsic graded isomorphisms

The mixed difference expansion is for the equivariant Macdonald coefficient
including the signed monomial in Claim K. We separate a polynomial quotient
(the smooth case) from a product with the matrix cone (positive residual
ranks). In both cases the ambient weights determine the orientations and
the dimension of the smooth factor determines the number of equations.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Circular

variable {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}
  {L σ H : Type} [Fintype σ] [Fintype H] {a b : ℕ}

/-- **Smooth case.** A graded polynomial quotient of dimension `2|λ|`
suffices for positivity in any directions with oriented ambient weights.
The variables of the polynomial quotient have total degree one. -/
theorem torusCoefficient_positive_of_polynomial (D : ConeGrading A L)
    (u : (L →₀ ℤ) →+ (σ → ℤ)) (ι : Fin 2 ↪ σ)
    (f : H → L →₀ ℤ) (hd : Fintype.card H = 2*lam.size)
    (hf : ∀ i, coneDegree D (f i) = 1)
    {e : (MvPolynomial A.Coord ℂ ⧸ A.coneIdeal) ≃ₐ[ℂ]
      (MvPolynomial H ℂ ⧸ (⊥ : Ideal (MvPolynomial H ℂ)))}
    (he : GradedQuotientEquiv D.weight f e) (ho : ∀ i, Oriented (u (D.weight i))) :
    PositiveNormalization lam.size (torusCoefficient D (planeMap ι) u) := by
  classical
  apply PositiveNormalization.independent _ ι
  by_cases hs : lam.size = μ.size + ν.size
  · have hbot : IsHomogeneousIdeal f (⊥ : Ideal (MvPolynomial H ℂ)) := by
      intro q hq γ
      rw [Ideal.mem_bot] at hq ⊢
      rw [hq, map_zero]
    have hle := he.weights_le hbot (coneDegree_weight D) hf (by simp)
    let M := Finset.univ.val.map D.weight - Finset.univ.val.map f
    have hn := congrArg Multiset.card (tsub_add_cancel_of_le hle)
    change (M + Finset.univ.val.map f).card = (Finset.univ.val.map D.weight).card at hn
    simp [hd, ambient_card A hs] at hn
    have hor : ∀ γ ∈ M, Oriented (u γ) := by
      intro γ hγ
      have h : M ≤ Finset.univ.val.map D.weight := Multiset.sub_le_self _ _
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.subset_of_le h hγ)
      exact ho i
    have hp : IsPositiveGrading f := ⟨coneDegree D, fun i => by rw [hf]; decide⟩
    have hb : kPoly f (⊥ : Ideal (MvPolynomial H ℂ)) = delta0 := by
      ext γ
      exact FreeAux.kPoly_bot f hp γ
    have hz : evaluate u delta0 = 1 := by
      unfold evaluate
      rw [finsum_eq_single _ 0 (fun b hb => by simp [delta0, hb])]
      simp [delta0, laurent]
    rw [restrictedCoefficient, ite_eq_left hs]
    change PositiveNormalization lam.size (evaluate u (kPoly D.weight A.coneIdeal))
    rw [he.kPoly_eq hbot hle, hb, evaluate_altSumM u _ _ delta0_support_finite, hz, mul_one]
    exact linear_positive_of_oriented u M hor (by omega)
  · left
    simp [restrictedCoefficient, hs]

/-- **Positive residual ranks.** Given the graded product decomposition
of the cone ring with the stated free dimension, the pivot initial ideal
and the interval partition imply nonnegativity in independent plane and
additional torus variables. The matrix character is tested on coordinates.
The orientation condition on the ambient weights allows trivial restrictions.
No equations or their number need to be supplied separately. -/
theorem torusCoefficient_positive_of_quotient (D : ConeGrading A L)
    (u : (L →₀ ℤ) →+ (σ → ℤ)) (ι : Fin 2 ↪ σ) (c : Chamber σ (a+b+1))
    (v : YCoord (a+b+1) → L →₀ ℤ) (f : H → L →₀ ℤ)
    (ha : 0 < a) (hb : 0 < b) (hd : Fintype.card H + ((a+b+1)^2+1) = 2*lam.size)
    (hv : ∀ i, coneDegree D (v i) = 1) (hf : ∀ i, coneDegree D (f i) = 1)
    (hJ : IsHomogeneousIdeal v (tangentConeIdeal (Yideal a b)))
    {e : (MvPolynomial A.Coord ℂ ⧸ A.coneIdeal) ≃ₐ[ℂ]
      (MvPolynomial (YCoord (a+b+1) ⊕ H) ℂ ⧸
        (tangentConeIdeal (Yideal a b)).map (rename Sum.inl))}
    (he : GradedQuotientEquiv D.weight (Sum.elim v f) e)
    (hc : ∀ i, laurent (u (v i)) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) (wY a b i))
    (ho : ∀ i, Oriented (u (D.weight i)))
    (hi : PivotSquarefreeInitial a b) (hp : FacetIntervals (circularFacets a b)) :
    PositiveNormalization lam.size (torusCoefficient D (planeMap ι) u) := by
  classical
  apply PositiveNormalization.independent _ ι
  by_cases hs : lam.size = μ.size + ν.size
  · obtain ⟨hk, hn⟩ := restrictedCoefficient_of_quotient D u c v f ha hb hs hd hv hf hJ he hc hi
    rw [hk]
    exact matrixK_positive_of_oriented u _ c (pivotSquarefreeInitial_iff.mp hi).2 hp
      (oriented_equationWeights _ _ _ _ ho) hn
  · left
    simp [restrictedCoefficient, hs]

end SymFun.HookRibbon.Characters
