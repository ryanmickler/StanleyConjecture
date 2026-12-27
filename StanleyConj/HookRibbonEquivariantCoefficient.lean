import StanleyConj.HookRibbonGeometricCharacter

/-!
# The refined coefficient and its lowest Laurent powers

The library defines the equivariant Macdonald coefficient as
`UnionCorr.equivariantMacPair`. Here the two physical parameters take their
values in a rational function field which also has the independent symmetry
variables. The grading lattice is evaluated on the same variables.

The coefficient differs from `restrictedCoefficient` by the signed monomial
of Claim K. This is an identity between definitions. No form of Claim K is
needed. In particular a positive normalization of the integral cone character
gives the same normalized polynomial for the equivariant coefficient.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr MvPolynomial

variable {σ L : Type} {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}

/-- The plane variables are included in the full set of torus variables.
Injectivity of the renaming lets us evaluate rational functions. -/
def planeMap (ι : Fin 2 ↪ σ) : QQt →+* Rat σ :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial σ ℚ) (Rat σ)).comp (rename ι).toRingHom)
    ((IsFractionRing.injective (MvPolynomial σ ℚ) (Rat σ)).comp
      (rename_injective (R := ℚ) ι ι.injective))

/-- The image of the first plane character is the specified independent variable. -/
theorem planeMap_q (ι : Fin 2 ↪ σ) : planeMap ι macQ = indet (ι 0) := by
  rw [planeMap, macQ, IsFractionRing.lift_algebraMap]
  simp [indet]

/-- The second plane character is kept independent of the first. -/
theorem planeMap_t (ι : Fin 2 ↪ σ) : planeMap ι macT = indet (ι 1) := by
  rw [planeMap, macT, IsFractionRing.lift_algebraMap]
  simp [indet]

variable [Fintype σ]

/-- Evaluate the equivariant Macdonald coefficient on a finite list of directions.
The field map allows a monomial change of plane variables, for example a weighted
dilation of the second variable. -/
def torusCoefficient (D : ConeGrading A L) (φ : QQt →+* Rat σ)
    (u : (L →₀ ℤ) →+ (σ → ℤ)) : Rat σ :=
  ∑ᶠ γ, φ (equivariantMacPair D γ) * laurent (u γ)

/-- The finite group-ring character and the equivariant Macdonald coefficient
differ by the physical signed monomial at every choice of directions. -/
theorem torusCoefficient_eq (D : ConeGrading A L) (φ : QQt →+* Rat σ)
    (u : (L →₀ ℤ) →+ (σ → ℤ)) :
    torusCoefficient D φ u = φ (macClaimKFactor μ ν lam) * restrictedCoefficient D u := by
  by_cases hs : lam.size = μ.size + ν.size
  · have hfin : (Function.support fun γ =>
        (geometricKCharacter D γ : Rat σ) * laurent (u γ)).Finite := by
      exact (kPoly_support_finite _ D.positive _ D.homogeneous).subset
        fun γ hγ h => hγ (by simp [geometricKCharacter_apply, h])
    rw [restrictedCoefficient, ite_eq_left hs, evaluate, mul_finsum' _ _ hfin]
    refine finsum_congr fun γ => ?_
    rw [equivariantMacPair_apply D hs, map_mul, map_intCast, mul_assoc, geometricKCharacter_apply]
  · simp [torusCoefficient, equivariantMacPair_eq_zero_of_size_ne D hs,
      restrictedCoefficient, hs]

/-- Exponent vector of a single variable. -/
def axisExponent (i : σ) (j : σ) : ℤ := by
  classical
  exact if j = i then 1 else 0

/-- A unit vector in the exponent lattice evaluates to its variable. -/
theorem laurent_axisExponent (i : σ) : laurent (axisExponent i) = indet i := by
  classical
  simp [laurent, axisExponent, apply_ite]

/-- Multiplication of the exponents by a natural number takes the corresponding
power of a Laurent character. -/
theorem laurent_nsmul (m : σ → ℤ) (k : ℕ) : laurent (k • m) = laurent m ^ k := by
  induction k with
  | zero => simp [laurent]
  | succ k ih => rw [succ_nsmul, laurent_add, ih, pow_succ]

/-- Any monomial choice of the two plane characters gives a signed Laurent
monomial for the entire Claim K factor. -/
theorem claimKFactor_laurent (φ : QQt →+* Rat σ) (q t : σ → ℤ)
    (hq : φ macQ = laurent q) (ht : φ macT = laurent t) :
    φ (macClaimKFactor μ ν lam) = (-1) ^ lam.size *
      laurent ((armSum μ + armSum ν) • q + (legSum lam + lam.size) • t) := by
  rw [macClaimKFactor, macMono_eq, map_mul, map_mul, map_pow, map_neg, map_one, map_pow,
    map_pow, hq, ht, laurent_add, laurent_nsmul, laurent_nsmul]

/-- Positivity transfers to the equivariant Macdonald coefficient, including every
monomial substitution of the physical variables induced by a field map. -/
theorem PositiveNormalization.torusCoefficient {D : ConeGrading A L}
    {u : (L →₀ ℤ) →+ (σ → ℤ)} (h : PositiveNormalization lam.size (restrictedCoefficient D u))
    (φ : QQt →+* Rat σ) (q t : σ → ℤ)
    (hq : φ macQ = laurent q) (ht : φ macT = laurent t) :
    PositiveNormalization lam.size (torusCoefficient D φ u) := by
  rw [torusCoefficient_eq, claimKFactor_laurent φ q t hq ht]
  exact h.mul_signed _ _

/-- With independent physical parameters, the normalization for the cone gives
a positive normalization for the equivariant Macdonald coefficient. -/
theorem PositiveNormalization.independent {D : ConeGrading A L}
    {u : (L →₀ ℤ) →+ (σ → ℤ)} (h : PositiveNormalization lam.size (restrictedCoefficient D u))
    (ι : Fin 2 ↪ σ) :
    PositiveNormalization lam.size (Characters.torusCoefficient D (planeMap ι) u) := by
  apply h.torusCoefficient (planeMap ι) (axisExponent (ι 0)) (axisExponent (ι 1))
  · rw [planeMap_q, laurent_axisExponent]
  · rw [planeMap_t, laurent_axisExponent]

/-- If the point lies outside the union, every torus restriction of the equivariant
Macdonald coefficient vanishes. -/
theorem torusCoefficient_off_union (D : ConeGrading A L) (φ : QQt →+* Rat σ)
    (u : (L →₀ ℤ) →+ (σ → ℤ)) (h : ¬ OnUnion μ ν lam) :
    torusCoefficient D φ u = 0 := by
  rw [torusCoefficient_eq, restrictedCoefficient_off_union D u h, mul_zero]

/-- After removing the sign and the lowest power of every variable, the
coefficient is a polynomial over the naturals in the differences alone.
Every term has total degree at least twice the output size. The axis tests
retain the certificate that no further monomial divides the normalization. -/
theorem PositiveNormalization.translated {N : ℕ} {G : Rat σ}
    (h : PositiveNormalization N G) :
    G = 0 ∨ ∃ (s : ℕ) (m : σ → ℤ) (P : MvPolynomial σ ℚ) (Q : MvPolynomial σ ℕ),
      G = (-1) ^ s * laurent m * algebraMap (MvPolynomial σ ℚ) (Rat σ) P ∧
      (∀ i, 0 < eval (axisPoint i) P) ∧
      (∀ e ∈ Q.support, 2 * N ≤ Finsupp.degree e) ∧
      (@aeval ℕ (Rat σ) σ _ _ Semiring.toNatAlgebra (fun i => indet i - 1)) Q =
        algebraMap (MvPolynomial σ ℚ) (Rat σ) P := by
  rcases h with hz | ⟨s, m, P, he, hp, hm⟩
  · exact Or.inl hz
  obtain ⟨Q, hQ, heQ⟩ := hm.translated
  exact Or.inr ⟨s, m, P, Q, he, hp, hQ, heQ⟩

end SymFun.HookRibbon.Characters
