import StanleyConj.MacdonaldFlowGapCharacters
import StanleyConj.MacdonaldFlowAmbient
import StanleyConj.UnionKPolyFree
import StanleyConj.WindowTools

/-!
# Comparing two graded cones after adjoining free variables

Geometric input for §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026). A common transverse slice gives a stable graded isomorphism
and a balance of ambient weights. We prove that these data suffice for the
Euler comparison without assuming an equality of Hilbert functions or
K-polynomials. Constructing the isomorphism is separate from this implication.
-/

noncomputable section

open Finset MvPolynomial Geo SymFun UnionCorr UnionCorr.StairTC

namespace MacdonaldFlow.Component

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- Extend an ideal by r free variables. -/
def extendFree (I : Ideal (MvPolynomial σ ℂ)) (r : ℕ) :
    Ideal (MvPolynomial (σ ⊕ Fin r) ℂ) := I.map (rename Sum.inl)

/-- A graded isomorphism after adding free variables on each side. The
ambient weights agree after the two lists of normal weights are added.
Both lists are refined by total degree. -/
def StableComparison (v : σ → Weight) (I : Ideal (MvPolynomial σ ℂ))
    (w : τ → Weight) (J : Ideal (MvPolynomial τ ℂ)) (left right : Multiset Weight) : Prop :=
  ∃ (r s : ℕ) (p : Fin r → Weight) (q : Fin s → Weight)
    (e : (MvPolynomial (σ ⊕ Fin r) ℂ ⧸ extendFree I r) ≃ₐ[ℂ]
      (MvPolynomial (τ ⊕ Fin s) ℂ ⧸ extendFree J s)),
    (∀ i, (Sum.elim v p i) .deg = 1) ∧ (∀ j, (Sum.elim w q j) .deg = 1) ∧
    IsEquivariant (Sum.elim v p) (Sum.elim w q) e ∧
    left + univ.val.map (Sum.elim v p) = right + univ.val.map (Sum.elim w q)

/-- Euler comparison in the refined character lattice. Free factors
leave K-polynomials unchanged, while the ambient balance compares the
two alternating difference operators on the common Hilbert function. -/
theorem StableComparison.refined {v : σ → Weight} {I : Ideal (MvPolynomial σ ℂ)}
    {w : τ → Weight} {J : Ideal (MvPolynomial τ ℂ)} {left right : Multiset Weight}
    (h : StableComparison v I w J left right)
    (hi : IsHomogeneousIdeal v I) (hj : IsHomogeneousIdeal w J) :
    altSumM left (kPoly v I) = altSumM right (kPoly w J) := by
  obtain ⟨r,s,p,q,e,hp,hq,he,hb⟩ := h
  have nz {α : Type} {f : α → Weight} (hf : ∀ i, f i .deg = 1) : ∀ i, f i ≠ 0 := by
    intro i hi'
    simpa [hi'] using hf i
  have hh := Window.hilb_eq_of_isEquivariant _ _ (nz hp) (nz hq)
    (extendFree I r) (extendFree J s) (isHomogeneousIdeal_map_rename_inl w q J hj) e he
  unfold extendFree at hh
  rw [← kPoly_map_rename_inl v p (isPositive_of_deg _ hp) I hi,
    ← kPoly_map_rename_inl w q (isPositive_of_deg _ hq) J hj,
    kPoly_eq_altSum, kPoly_eq_altSum, altSum_eq_altSumM, altSum_eq_altSumM,
    ← altSumM_add, ← altSumM_add, hb, hh]

/-- Evaluate the refined comparison only after the Hilbert numerators
have finite support. No Euler product is cancelled. -/
theorem StableComparison.eval {v : σ → Weight} {I : Ideal (MvPolynomial σ ℂ)}
    {w : τ → Weight} {J : Ideal (MvPolynomial τ ℂ)} {left right : Multiset Weight}
    (h : StableComparison v I w J left right)
    (hi : IsHomogeneousIdeal v I) (hj : IsHomogeneousIdeal w J) :
    Cone.planeEuler left * kEval macQ macT⁻¹ (kPoly v I) =
      Cone.planeEuler right * kEval macQ macT⁻¹ (kPoly w J) := by
  have he := congrArg (kEval macQ macT⁻¹) (h.refined hi hj)
  obtain ⟨_,_,_,_,_,hp,hq,-⟩ := h
  have hv := isPositive_of_deg v fun i => hp (.inl i)
  have hw := isPositive_of_deg w fun i => hq (.inl i)
  rw [kEval_altSumM _ _ macQ_ne_zero (inv_ne_zero macT_ne_zero) _ _
      (kPoly_support_finite _ hv _ hi),
    kEval_altSumM _ _ macQ_ne_zero (inv_ne_zero macT_ne_zero) _ _
      (kPoly_support_finite _ hw _ hj)] at he
  exact he

variable {μ ν lam : YoungDiagram} {L : Type*} {A : TangentCoordinates μ ν lam}
  (D : ConeGrading A L) {ι : Type} [Fintype ι] (π : (L →₀ ℤ) →+ (ι → ℤ))

/-- Refine the original plane weights by a horizontal shift for each gap. -/
def regraded (g : ι → ℕ) (i : A.Coord) : Weight := specialize D.physical π g (D.weight i)

/-- The gap action leaves total degree unchanged, so positive grading is preserved. -/
theorem regraded_positive (g : ι → ℕ) : IsPositiveGrading (regraded D π g) := by
  apply isPositive_of_deg
  intro i
  simp [regraded, specialize, D.restrict_weight, A.degree]

/-- The GSG character on the gap grid is the K-polynomial in the
regraded tangent coordinates, with the original signed monomial. -/
theorem atGap_character_eq_kEval (hs : μ.size + ν.size = lam.size) (g : ι → ℕ) :
    atGap g (character D D.physical π) = macClaimKFactor μ ν lam *
      kEval macQ macT⁻¹ (kPoly (regraded D π g) A.coneIdeal) := by
  unfold regraded
  rw [atGap_character, kPoly_comp D.weight (specialize D.physical π g)
    D.positive (regraded_positive D π g) _ D.homogeneous]
  unfold kEval kPush
  simp_rw [mul_assoc]
  rw [finsum_push (specialize D.physical π g) _ (kPoly_support_finite _ D.positive _ D.homogeneous)
    (fun δ => macQ ^ δ TBasis.e1 * macT⁻¹ ^ δ TBasis.e2), mul_finsum]
  unfold evalEquivariantMacPair
  exact finsum_congr fun γ => by rw [equivariantMacPair_apply D hs.symm, mul_assoc]

end MacdonaldFlow.Component
