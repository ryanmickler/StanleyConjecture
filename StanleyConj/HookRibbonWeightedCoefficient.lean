import StanleyConj.HookRibbonGermUnion
import StanleyConj.HookRibbonWeightedChamber

/-!
# The coefficient in independent plane, dilation and equation variables

The physical coefficient includes the signed monomial of Claim K.
The weighted chamber uses `q,s,u`, so that monomial must use
`t = s u^(k_A+k_B)` as well. We construct the rational substitution
and apply it to the entire equivariant Macdonald coefficient.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Circular

variable {σ : Type} {p : ℕ} (x : Dilation.Var p ↪ σ) (k : ℕ)

/-- Polynomial substitution taking the physical variables to `q` and
`s u^k` in the independent chamber variables. -/
def weightedPlanePolynomial : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
  aeval fun i => if i = 0 then X (x (some .q)) else X (x (some .t)) * X (x none)^k

/-- Setting the dilation parameter to one recovers the two physical
variables. In particular the substitution extends to the fraction field. -/
theorem weightedPlanePolynomial_injective : Function.Injective (weightedPlanePolynomial x k) := by
  classical
  let f : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    aeval fun j => if j = x (some .q) then X 0 else if j = x (some .t) then X 1 else 1
  have he : f.comp (weightedPlanePolynomial x k) = AlgHom.id ℚ _ := by
    ext i
    fin_cases i <;> simp [weightedPlanePolynomial, f]
  exact Function.LeftInverse.injective (f := weightedPlanePolynomial x k) (g := f)
    (fun u => DFunLike.congr_fun he u)

/-- The physical field map in the weighted chamber. -/
def weightedPlaneMap : QQt →+* Rat σ :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial σ ℚ) (Rat σ)).comp (weightedPlanePolynomial x k).toRingHom)
    ((IsFractionRing.injective (MvPolynomial σ ℚ) (Rat σ)).comp
      (weightedPlanePolynomial_injective x k))

/-- The first plane parameter is unchanged. -/
theorem weightedPlaneMap_q : weightedPlaneMap x k macQ = indet (x (some .q)) := by
  rw [weightedPlaneMap, macQ, IsFractionRing.lift_algebraMap]
  simp [weightedPlanePolynomial, indet]

/-- The second plane parameter uses the full loop weight. -/
theorem weightedPlaneMap_t :
    weightedPlaneMap x k macT = indet (x (some .t)) * indet (x none)^k := by
  rw [weightedPlaneMap, macT, IsFractionRing.lift_algebraMap]
  simp [weightedPlanePolynomial, indet]

variable {μ ν lam : YoungDiagram} {a b : ℕ} {E : Type} [Fintype E] [Fintype σ]
  {A B : TangentCoordinates μ ν lam}
  {v : YCoord (a+b+1) → TBasis →₀ ℤ} {n : E → TBasis →₀ ℤ}
  {D : ConeGrading B (GermBasis (a+b+1) E)}

/-- **The weighted coefficient in the matrix chamber.** The first
factor is exactly the physical monomial of Claim K after the weighted
substitution. Each equation contributes one binomial. The remaining
factor is the circular K-polynomial. Only the pivot fibre identity
is needed for this formula. -/
theorem GermGrading.weighted_coefficient (h : GermGrading a b v n D)
    (hg : StabilizedGerm A a b v n) (hs : lam.size = μ.size + ν.size)
    (hZ : PivotFibre a b) (x : Dilation.Var (a+b+1) ↪ σ) (kA kB : ℕ) (r : E → σ → ℤ) :
    torusCoefficient D (weightedPlaneMap x (kA+kB)) ((weightedChamber x kA kB).germMap r) =
      weightedPlaneMap x (kA+kB) (macClaimKFactor μ ν lam) *
        ((∏ i : E, (1 - laurent (r i))) * matrixK a b (weightedChamber x kA kB)) := by
  rw [torusCoefficient_eq, h.restriction hs hg.1 hg.2.1 hZ]

/-- An oriented assignment to every normal direction gives a positive
normalization in independent variables for every pair of nonnegative
matrix dilation degrees, assuming the initial ideal and partition. -/
theorem GermGrading.weighted_positive (h : GermGrading a b v n D)
    (hg : StabilizedGerm A a b v n) (hi : PivotSquarefreeInitial a b)
    (hp : FacetIntervals (circularFacets a b)) (x : Dilation.Var (a+b+1) ↪ σ)
    (kA kB : ℕ) (r : E → σ → ℤ) (hr : ∀ i, Oriented (r i)) :
    PositiveNormalization lam.size (torusCoefficient D (weightedPlaneMap x (kA+kB))
      ((weightedChamber x kA kB).germMap r)) := by
  refine (h.restricted_positive hg hi hp (weightedChamber x kA kB) r hr).torusCoefficient _
    (axisExponent (x (some .q))) (axisExponent (x (some .t)) + (kA+kB) • axisExponent (x none)) ?_ ?_
  · rw [weightedPlaneMap_q, laurent_axisExponent]
  · rw [weightedPlaneMap_t, laurent_add, laurent_nsmul, laurent_axisExponent, laurent_axisExponent]

end SymFun.HookRibbon.Characters
