import StanleyConj.GenGeometricWeylK
import StanleyConj.UnionMacEquivariantCone
import StanleyConj.WeightZero

/-!
# Equivariant Macdonald coefficients

For an arbitrary triple, `equivariantMacPair` is the torus character of the
union tangent cone in the tangent space of the product, multiplied by the signed
monomial of Claim K. We store the coefficients of the Laurent polynomial in ζ.
The two Macdonald parameters are independent of ζ until restriction.
The name *equivariant Macdonald coefficient* is ours.

* `equivariantMacPair_weyl` gives coefficientwise invariance under the geometric
  Weyl group. Equal coordinate weights are allowed.
* `evalEquivariantMacPair_physical_of_unionMacAll` gives physical specialization
  assuming Claim K, and `evalEquivariantMacPair_physical` uses its library proof.

The character convention is that of Knutson and Miller, *Gröbner geometry of
Schubert polynomials*, arXiv:math/0110058v3, https://arxiv.org/abs/math/0110058v3,
Definition 1.2.2 and the paragraph following it, published in Ann. of Math. 161
(2005). The definition was checked in the arXiv v3 source on 17 December 2026.
We use the Hilbert numerator `Geo.kPoly` with a positive grading. The restriction
to the physical torus forgets total degree only after computing that numerator.
The equivariant extension and the theorems here are our deductions.
-/

open Geo SymFun

namespace UnionCorr

noncomputable section

variable {μ ν lam : YoungDiagram} {L : Type*}

/-- A torus grading of the ambient tangent coordinates refining the physical
plane weights together with total degree. The lattice map `physical` restricts
characters along the plane and scalar actions. The cone ideal must be homogeneous
for the chosen grading. No identity of K-polynomials is part of the data. -/
structure ConeGrading (A : TangentCoordinates μ ν lam) (L : Type*) where
  weight : A.Coord → L →₀ ℤ
  homogeneous : IsHomogeneousIdeal weight A.coneIdeal
  physical : (L →₀ ℤ) →+ (TBasis →₀ ℤ)
  restrict_weight : ∀ i, physical (weight i) = A.weight i

/-- Every triple admits the plane and scalar grading. Larger tori can refine
this grading while keeping the same physical restriction. -/
def TangentCoordinates.planeGrading (A : TangentCoordinates μ ν lam) : ConeGrading A TBasis where
  weight := A.weight
  homogeneous := A.homogeneous
  physical := AddMonoidHom.id _
  restrict_weight _ := rfl

variable {A : TangentCoordinates μ ν lam} (D : ConeGrading A L)

/-- Total degree pulls back to a positive functional on the character lattice. -/
theorem ConeGrading.positive : IsPositiveGrading D.weight := by
  refine ⟨(Finsupp.applyAddHom TBasis.deg).comp D.physical, fun i => ?_⟩
  change 0 < D.physical (D.weight i) .deg
  rw [D.restrict_weight, A.degree]
  exact zero_lt_one

/-- The ambient K-class of the scheme-theoretic union tangent cone, expressed
as a finite integral character on the grading torus. Each exponent is a lattice
element. The chart tangent-space factor has already been removed. -/
def geometricKCharacter : (L →₀ ℤ) →₀ ℤ :=
  Finsupp.ofSupportFinite (kPoly D.weight A.coneIdeal)
    (kPoly_support_finite _ D.positive _ D.homogeneous)

/-- The coefficient of a lattice weight in the geometric character is the
corresponding Hilbert numerator coefficient. -/
theorem geometricKCharacter_apply (γ : L →₀ ℤ) :
    geometricKCharacter D γ = kPoly D.weight A.coneIdeal γ := rfl

/-- The equivariant Macdonald coefficient `G_T(q,t,ζ)` as a finite Laurent polynomial in ζ.
At matching sizes multiply each coefficient of the ambient cone character by
`(-1)^|λ| q^(n(μ')+n(ν')) t^(n(λ)+|λ|)`. At other sizes it is zero.
The plane parameters in the unit stay fixed under the Weyl action. -/
def equivariantMacPair : (L →₀ ℤ) →₀ QQt :=
  if lam.size = μ.size + ν.size then
    (geometricKCharacter D).mapRange (fun n : ℤ => macClaimKFactor μ ν lam * (n : QQt)) (by simp)
  else 0

/-- At matching sizes the coefficient of every torus character is the signed
Claim K monomial times an integer. -/
theorem equivariantMacPair_apply (hs : lam.size = μ.size + ν.size) (γ : L →₀ ℤ) :
    equivariantMacPair D γ = macClaimKFactor μ ν lam * (kPoly D.weight A.coneIdeal γ : QQt) := by
  rw [equivariantMacPair, ite_eq_left hs, Finsupp.mapRange_apply, geometricKCharacter_apply]

/-- A size mismatch gives zero before any specialization. -/
theorem equivariantMacPair_eq_zero_of_size_ne (hs : lam.size ≠ μ.size + ν.size) :
    equivariantMacPair D = 0 := by
  rw [equivariantMacPair, ite_eq_right hs]

/-- Off the correspondence the cone is empty, so the equivariant Macdonald
coefficient is zero, even before restricting to the physical torus. -/
theorem equivariantMacPair_eq_zero_of_not_onUnion (h : ¬ OnUnion μ ν lam) :
    equivariantMacPair D = 0 := by
  by_cases hs : lam.size = μ.size + ν.size
  · have ht : A.coneIdeal = ⊤ := by
      rw [TangentCoordinates.coneIdeal, FKProofs.tangentConeIdeal_eq_top_of_not_onUnion h,
        Ideal.map_top]
    ext γ
    rw [equivariantMacPair_apply D hs, ht, Window.kPoly_top]
    simp
  · exact equivariantMacPair_eq_zero_of_size_ne D hs

/-- Evaluate the finite character at a lattice specialization ζ into plane
weights. The exponent pair `(a,b)` represents `q^a t^(-b)`. A possible total
degree component is ignored here. -/
def evalEquivariantMacPair (ζ : (L →₀ ℤ) →+ (TBasis →₀ ℤ)) : QQt :=
  ∑ᶠ γ, equivariantMacPair D γ * (macQ ^ (ζ γ .e1) * macT⁻¹ ^ (ζ γ .e2))

section Weyl

open MonSymm

variable {S : Subgroup (linSymm A.coneIdeal)} (E : WeylGrading S D.weight)

/-- The integral geometric K-character is invariant under every element of the
normalizer quotient acting on the character lattice of the diagonal subgroup. -/
theorem geometricKCharacter_weyl (w : geometricWeylGroup S) (γ : L →₀ ℤ) :
    geometricKCharacter D ((E.action w).toAdd γ) = geometricKCharacter D γ :=
  E.kPoly_invariant w γ

/-- **Geometric Weyl invariance.** The equivariant Macdonald coefficient
of every triple is fixed coefficientwise under Weyl reindexing. No Claim K,
support condition, coordinate separation or frame hypothesis is needed. -/
theorem equivariantMacPair_weyl (w : geometricWeylGroup S) (γ : L →₀ ℤ) :
    equivariantMacPair D ((E.action w).toAdd γ) = equivariantMacPair D γ := by
  by_cases hs : lam.size = μ.size + ν.size
  · rw [equivariantMacPair_apply D hs, equivariantMacPair_apply D hs, E.kPoly_invariant]
  · rw [equivariantMacPair_eq_zero_of_size_ne D hs]
    rfl

/-- The Weyl action on specializations is precomposition by the inverse
lattice action. It leaves the evaluated equivariant coefficient unchanged. -/
theorem evalEquivariantMacPair_weyl (w : geometricWeylGroup S)
    (ζ : (L →₀ ℤ) →+ (TBasis →₀ ℤ)) :
    evalEquivariantMacPair D ((specializationAction E.action).smul w ζ) =
      evalEquivariantMacPair D ζ := by
  unfold evalEquivariantMacPair
  refine finsum_eq_of_bijective (E.action w⁻¹).toAdd (E.action w⁻¹).toAdd.bijective fun γ => ?_
  rw [equivariantMacPair_weyl D E w⁻¹ γ]
  rfl

/-- On the effective character lattice, the coordinate characters generate the
lattice. In this case Weyl invariance needs only the diagonal representation.
The lattice action in the conclusion is constructed from the normalizer. -/
theorem equivariantMacPair_weyl_of_generators (C : DiagonalLattice S D.weight)
    (gen : AddSubgroup.closure (Set.range D.weight) = ⊤)
    (w : geometricWeylGroup S) (γ : L →₀ ℤ) :
    equivariantMacPair D (((C.weylGrading gen).action w).toAdd γ) = equivariantMacPair D γ :=
  equivariantMacPair_weyl D (C.weylGrading gen) w γ

/-- A relative specialization fixes the physical values of all Weyl-invariant
characters. The total degree component is immaterial for their values. -/
def ConeGrading.IsRelative (ζ : (L →₀ ℤ) →+ (TBasis →₀ ℤ)) : Prop :=
  ∀ γ, (∀ w, (E.action w).toAdd γ = γ) →
    ζ γ .e1 = D.physical γ .e1 ∧ ζ γ .e2 = D.physical γ .e2

/-- The physical point belongs to the relative family. -/
theorem ConeGrading.physical_isRelative : D.IsRelative E D.physical :=
  fun _ _ => ⟨rfl, rfl⟩

/-- The relative family is preserved by the geometric Weyl group. Thus the
invariance theorem restricts to this family without a new normalization. -/
theorem ConeGrading.IsRelative.weyl {ζ : (L →₀ ℤ) →+ (TBasis →₀ ℤ)}
    (h : D.IsRelative E ζ) (w : geometricWeylGroup S) :
    D.IsRelative E ((specializationAction E.action).smul w ζ) := by
  intro γ hγ
  change ζ ((E.action w⁻¹).toAdd γ) .e1 = _ ∧ ζ ((E.action w⁻¹).toAdd γ) .e2 = _
  rw [hγ]
  exact h γ hγ

end Weyl

/-- Physical restriction of the integral character sums all coefficients on
each fibre of the lattice map, retaining total degree. -/
theorem ConeGrading.physical_kPoly :
    kPoly A.weight A.coneIdeal = kPush D.physical D.weight A.coneIdeal := by
  have he : (fun i => D.physical (D.weight i)) = A.weight := funext D.restrict_weight
  rw [← StairTC.kPoly_comp _ _ D.positive (by rw [he]; exact isPositive_of_deg _ A.degree)
    _ D.homogeneous, he]

/-- After forgetting total degree the restricted geometric K-character gives
the numerator of the cone in the tangent space, without any choice of model. -/
theorem geometricKCharacter_physical :
    macSpecializeKPoly (geometricKCharacter D) D.physical =
      kEval macQ macT⁻¹ (kPoly A.weight A.coneIdeal) := by
  rw [D.physical_kPoly]
  unfold kEval kPush
  simp_rw [mul_assoc]
  rw [StairTC.finsum_push D.physical _ (kPoly_support_finite _ D.positive _ D.homogeneous)
    (fun δ => macQ ^ δ TBasis.e1 * macT⁻¹ ^ δ TBasis.e2)]
  rfl

/-- The physical specialization equals the signed monomial times the relative
cone class for all triples. This comparison is independent of Claim K. -/
theorem evalEquivariantMacPair_physical_eq_corrRestrK :
    evalEquivariantMacPair D D.physical = macClaimKFactor μ ν lam * corrRestrK μ ν lam := by
  by_cases hs : lam.size = μ.size + ν.size
  · rw [← A.kEval_eq_corrRestrK hs, ← geometricKCharacter_physical D]
    unfold evalEquivariantMacPair macSpecializeKPoly MonSymm.specializeKPoly
    rw [mul_finsum]
    exact finsum_congr fun γ => by
      rw [equivariantMacPair_apply D hs, geometricKCharacter_apply, mul_assoc]
  · simp [evalEquivariantMacPair, equivariantMacPair_eq_zero_of_size_ne D hs, corrRestrK, hs]

/-- **Physical specialization under Claim K.** Restriction to the plane torus
recovers the Macdonald coefficient for any Macdonald family, including
triples of unequal sizes and points off the correspondence. -/
theorem evalEquivariantMacPair_physical_of_unionMacAll (hK : UnionMacAll)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    evalEquivariantMacPair D D.physical = macPair macQ macT P μ ν lam := by
  rw [evalEquivariantMacPair_physical_eq_corrRestrK]
  by_cases hs : μ.size + ν.size = lam.size
  · rw [← normalizedMacPair_eq_corrRestrK hK hP hs.symm, normalizedMacPair,
      mul_div_cancel₀ _ (macClaimKFactor_ne_zero _ _ _)]
  · rw [macPair_eq_zero_of_size_ne hP hs, corrRestrK, ite_eq_right (Ne.symm hs), mul_zero]

/-- **Physical specialization for all triples.** Apply the library proof
`UnionCorr.unionMacAll` of Claim K to recover `⟨J_μ J_ν, J_λ⟩` at parameters
`(q,t)` by evaluating the plane weights at `(q,t⁻¹)`. -/
theorem evalEquivariantMacPair_physical {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) :
    evalEquivariantMacPair D D.physical = macPair macQ macT P μ ν lam :=
  evalEquivariantMacPair_physical_of_unionMacAll D unionMacAll hP

/-- Every point of the geometric Weyl orbit of the physical specialization
evaluates to the same Macdonald coefficient. -/
theorem evalEquivariantMacPair_weyl_physical
    {S : Subgroup (MonSymm.linSymm A.coneIdeal)} (E : MonSymm.WeylGrading S D.weight)
    (w : MonSymm.geometricWeylGroup S) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) :
    evalEquivariantMacPair D ((MonSymm.specializationAction E.action).smul w D.physical) =
      macPair macQ macT P μ ν lam := by
  rw [evalEquivariantMacPair_weyl, evalEquivariantMacPair_physical D hP]

end

end UnionCorr
