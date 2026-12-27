import StanleyConj.HookRibbonCharacterRestriction

/-!
# From an equivariant product presentation to positivity of a union cone

The geometric input for a hook is a presentation of the union tangent cone as the
product of the tangent cone of `Y_{a,b}` with an affine space, embedded by
adjoining linear equations. The model `Y_{a,b}` is defined in `HookRibbonGerm`.
The physical germ statement is Theorem 1 of `bdd_hook_germ.md` at `52e4bc7`
(unpublished). Here the isomorphism is required for the torus under consideration.
The argument uses the scheme ideal of the cone throughout.

`positive_of_matrix_product` deduces positivity of the restricted
`UnionCorr.geometricKCharacter` from the presentation, the two pivot properties,
the squarefree initial ideal and the shelling. These inputs are explicit hypotheses here and
are supplied in `HookRibbonRefinedHook` and `HookRibbonNonnegativity`.
The torus directions need only be nonnegative on the oriented linear equations and
on the four families of characters of `Chamber`. The result has no restriction on
the matrix ranks. The smooth case `positive_of_linear_cone` uses a linear presentation
alone. Neither proof uses the identification of physical Macdonald coefficients with
the union K-class.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Circular

variable {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}
  {L G σ : Type} [Fintype σ] {a b : ℕ}

/-- Restrict the integral equivariant coefficient to a list of directions, before
the sign and Laurent shift of the physical normalization. Size mismatch is assigned
zero as in `UnionCorr.equivariantMacPair`. -/
def restrictedCoefficient (D : ConeGrading A L) (u : (L →₀ ℤ) →+ (σ → ℤ)) : Rat σ :=
  if lam.size = μ.size + ν.size then evaluate u (geometricKCharacter D) else 0

/-- At matching sizes a common positive grading can be used before evaluation, even
when a direction of evaluation vanishes on some ambient coordinates. -/
theorem restrictedCoefficient_regrade (D : ConeGrading A L)
    (π : (L →₀ ℤ) →+ (G →₀ ℤ)) (u : (G →₀ ℤ) →+ (σ → ℤ))
    (hπ : IsPositiveGrading (fun i => π (D.weight i))) (hs : lam.size = μ.size + ν.size) :
    restrictedCoefficient D (u.comp π) =
      evaluate u (kPoly (fun i => π (D.weight i)) A.coneIdeal) := by
  rw [restrictedCoefficient, ite_eq_left hs, evaluate_regrade u π D.weight _ D.positive
    hπ D.homogeneous]
  rfl

/-- Off the union correspondence the restricted character is zero in every direction. -/
theorem restrictedCoefficient_off_union (D : ConeGrading A L) (u : (L →₀ ℤ) →+ (σ → ℤ))
    (h : ¬ OnUnion μ ν lam) : restrictedCoefficient D u = 0 := by
  have ht : A.coneIdeal = ⊤ := by
    rw [TangentCoordinates.coneIdeal, FKProofs.tangentConeIdeal_eq_top_of_not_onUnion h,
      Ideal.map_top]
  unfold restrictedCoefficient
  split
  · unfold evaluate
    simp [geometricKCharacter_apply, ht, Window.kPoly_top]
  · rfl

/-- The two ideals are identified by a graded isomorphism of their ambient affine
spaces, with the same multiset of ambient characters. This definition uses the
ideals themselves and assumes no equality of K-polynomials. -/
def GradedPresentation {B C : Type} [Fintype B] [Fintype C] (w : B → G →₀ ℤ)
    (v : C → G →₀ ℤ) (I : Ideal (MvPolynomial B ℂ)) (J : Ideal (MvPolynomial C ℂ)) : Prop :=
  (Finset.univ : Finset B).val.map w = (Finset.univ : Finset C).val.map v ∧
  ∃ φ : MvPolynomial B ℂ ≃ₐ[ℂ] MvPolynomial C ℂ,
    (∀ γ f, IsWeightedHomogeneous w f γ → IsWeightedHomogeneous v (φ f) γ) ∧
    (∀ γ f, IsWeightedHomogeneous v f γ → IsWeightedHomogeneous w (φ.symm f) γ) ∧
    I.map φ = J

/-- A presentation identifies the multigraded numerator. -/
theorem GradedPresentation.kPoly_eq {B C : Type} [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] {w : B → G →₀ ℤ} {v : C → G →₀ ℤ}
    {I : Ideal (MvPolynomial B ℂ)} {J : Ideal (MvPolynomial C ℂ)}
    (h : GradedPresentation w v I J) : kPoly w I = kPoly v J := by
  obtain ⟨hw, φ, hφ, hφ', hI⟩ := h
  exact kPoly_of_graded_equiv w v I J φ hφ hφ' hI hw

/-- The matrix weights after restriction to the common grading. -/
def modelWeight (a b : ℕ) (ρ : Wt (a+b+1) →+ (G →₀ ℤ)) (i : YCoord (a+b+1)) : G →₀ ℤ :=
  ρ (wY a b i)

/-- The two pivot properties identify the restricted numerator of the tangent cone
of `Y` with the matrix numerator. Compatibility needs to be checked only on the
images of characters, before computing either K-polynomial. -/
theorem evaluate_tangentCone_Y (ρ : Wt (a+b+1) →+ (G →₀ ℤ)) (u : (G →₀ ℤ) →+ (σ → ℤ))
    (c : Chamber σ (a+b+1)) (hρ : IsPositiveGrading (modelWeight a b ρ))
    (hc : ∀ γ, laurent (u (ρ γ)) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) γ)
    (hv : VRegular a b) (hf : PivotFibre a b) :
    evaluate u (kPoly (modelWeight a b ρ) (tangentConeIdeal (Yideal a b))) =
      matrixK a b c := by
  have hI := isHomogeneousIdeal_tangentConeIdeal_self _ _ (Yideal_homogeneous a b)
  unfold modelWeight
  rw [evaluate_regrade u ρ (wY a b) _ (wY_positive a b) hρ hI, kPoly_tangentCone_Y_eq_Z hv hf]
  unfold evaluate matrixK matrixNumerator
  refine finsum_congr fun γ => ?_
  rw [AddMonoidHom.comp_apply, hc]

variable {H E : Type} [Fintype H] [Fintype E]

/-- The oriented weights of the linear equations agree with their images under the
directions `u`. A true flag denotes inversion. -/
def LinearWeights (v : E → G →₀ ℤ) (u : (G →₀ ℤ) →+ (σ → ℤ))
    (w : E → σ →₀ ℕ) (rev : E → Bool) : Prop :=
  ∀ i, laurent (u (v i)) = if rev i then (character (w i))⁻¹ else character (w i)

/-- The normal Euler factors after applying the directions `u`. -/
theorem LinearWeights.prod {v : E → G →₀ ℤ} {u : (G →₀ ℤ) →+ (σ → ℤ)}
    {w : E → σ →₀ ℕ} {rev : E → Bool} (h : LinearWeights v u w rev) :
    (∏ i, (1 - laurent (u (v i)))) = linearProduct Finset.univ w rev :=
  Finset.prod_congr rfl fun i _ => congrArg (1 - ·) (h i)

/-- **Equivariant product formula.** The cone is presented by the matrix germ's
tangent cone, free coordinates `H` and linear equations `E`. In the stated grading
the restricted character is the product of the linear Euler factors and the
K-polynomial of the circular complex. No equality of characters is assumed. -/
theorem restrictedCoefficient_of_matrix_product (D : ConeGrading A L)
    (π : (L →₀ ℤ) →+ (G →₀ ℤ)) (u : (G →₀ ℤ) →+ (σ → ℤ))
    (ρ : Wt (a+b+1) →+ (G →₀ ℤ)) (c : Chamber σ (a+b+1))
    (f : H → G →₀ ℤ) (v : E → G →₀ ℤ) (w : E → σ →₀ ℕ) (rev : E → Bool)
    (hs : lam.size = μ.size + ν.size)
    (hπ : IsPositiveGrading (fun i => π (D.weight i)))
    (hf : IsPositiveGrading (Sum.elim (modelWeight a b ρ) f))
    (hp : GradedPresentation (fun i => π (D.weight i))
      (Sum.elim (Sum.elim (modelWeight a b ρ) f) v) A.coneIdeal
      (embeddedProduct H E (tangentConeIdeal (Yideal a b))))
    (hc : ∀ γ, laurent (u (ρ γ)) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) γ)
    (hl : LinearWeights v u w rev) (hV : VRegular a b) (hZ : PivotFibre a b) :
    restrictedCoefficient D (u.comp π) = linearProduct Finset.univ w rev * matrixK a b c := by
  classical
  have hρ : IsPositiveGrading (modelWeight a b ρ) := by
    obtain ⟨χ, hχ⟩ := hf
    exact ⟨χ, fun i => hχ (.inl i)⟩
  have hI := isHomogeneousIdeal_comp _ ρ _
    (isHomogeneousIdeal_tangentConeIdeal_self _ _ (Yideal_homogeneous a b))
  rw [restrictedCoefficient_regrade D π u hπ hs, hp.kPoly_eq,
    evaluate_embeddedProduct u (modelWeight a b ρ) f v _ hρ hf hI,
    hl.prod, evaluate_tangentCone_Y ρ u c hρ hc hV hZ]


/-- **Refined positivity from the matrix presentation.** All torus directions
are retained at once. The chamber inequalities, the nonconstant oriented linear
weights and the count of equations imply order `2|λ|`. The direction list may be
empty beyond the plane coordinates, or contain any number of additional entries. -/
theorem positive_of_matrix_product (D : ConeGrading A L)
    (π : (L →₀ ℤ) →+ (G →₀ ℤ)) (u : (G →₀ ℤ) →+ (σ → ℤ))
    (ρ : Wt (a+b+1) →+ (G →₀ ℤ)) (c : Chamber σ (a+b+1))
    (f : H → G →₀ ℤ) (v : E → G →₀ ℤ) (w : E → σ →₀ ℕ) (rev : E → Bool)
    (hπ : IsPositiveGrading (fun i => π (D.weight i)))
    (hf : IsPositiveGrading (Sum.elim (modelWeight a b ρ) f))
    (hp : GradedPresentation (fun i => π (D.weight i))
      (Sum.elim (Sum.elim (modelWeight a b ρ) f) v) A.coneIdeal
      (embeddedProduct H E (tangentConeIdeal (Yideal a b))))
    (hc : ∀ γ, laurent (u (ρ γ)) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) γ)
    (hl : LinearWeights v u w rev) (hV : VRegular a b) (hZ : PivotFibre a b)
    (hi : CircularSquarefreeInitial a b) (hS : CircularShelling a b)
    (hw : ∀ i, w i ≠ 0) (hcard : Fintype.card E + ((a+b+1)^2+1) = 2*lam.size) :
    PositiveNormalization lam.size (restrictedCoefficient D (u.comp π)) := by
  by_cases hs : lam.size = μ.size + ν.size
  · rw [restrictedCoefficient_of_matrix_product D π u ρ c f v w rev hs hπ hf hp hc hl hV hZ]
    exact matrixK_linear_positive c hi hS w rev hw hcard
  · left
    simp [restrictedCoefficient, hs]

/-- **Smooth case.** If the cone is a linear space cut out by `2|λ|` linear equations
with nonconstant oriented characters, the restricted coefficient has a positive
normalization. No matrix calculation is needed. -/
theorem positive_of_linear_cone (D : ConeGrading A L)
    (π : (L →₀ ℤ) →+ (G →₀ ℤ)) (u : (G →₀ ℤ) →+ (σ → ℤ))
    (f : H → G →₀ ℤ) (v : E → G →₀ ℤ) (w : E → σ →₀ ℕ) (rev : E → Bool)
    (hπ : IsPositiveGrading (fun i => π (D.weight i))) (hf : IsPositiveGrading f)
    (hp : GradedPresentation (fun i => π (D.weight i)) (Sum.elim f v) A.coneIdeal
      (Ideal.span (Set.range (fun e : E => (X (Sum.inr e) : MvPolynomial (H ⊕ E) ℂ)))))
    (hl : LinearWeights v u w rev) (hw : ∀ i, w i ≠ 0) (hcard : Fintype.card E = 2*lam.size) :
    PositiveNormalization lam.size (restrictedCoefficient D (u.comp π)) := by
  classical
  by_cases hs : lam.size = μ.size + ν.size
  · have hlin := kPoly_map_inl_sup_span f v (⊥ : Ideal (MvPolynomial H ℂ))
    rw [Ideal.map_bot, bot_sup_eq] at hlin
    have heq : kPoly f (⊥ : Ideal (MvPolynomial H ℂ)) = delta0 := by
      ext γ
      exact FreeAux.kPoly_bot f hf γ
    have hδ : evaluate u delta0 = 1 := by
      unfold evaluate
      rw [finsum_eq_single _ 0 (fun b hb => by simp [delta0, hb])]
      simp [delta0, laurent]
    rw [restrictedCoefficient_regrade D π u hπ hs, hp.kPoly_eq, hlin, heq,
      evaluate_altSumM u _ _ delta0_support_finite, hδ, mul_one, Multiset.map_map]
    change PositiveNormalization lam.size (∏ i, (1 - laurent (u (v i))))
    rw [hl.prod]
    exact linearProduct_positive w rev hw hcard
  · left
    simp [restrictedCoefficient, hs]

end SymFun.HookRibbon.Characters
