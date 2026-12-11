import StanleyConj.UnionFKDerivedRestriction
import StanleyConj.UnionFixedLocalTorus
import StanleyConj.UnionRelativeKoszulTorus

/-!
# The geometric torus action on the finite jets of the union

The principal open used for the ordered resolution can move under plane
scaling. Its finite jets at the monomial triple still carry the geometric
action because their equations agree with the homogeneous union equations.
-/

open MvPolynomial Geo UnionCorr.Window.AidealAux
namespace UnionCorr
open Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

variable {μ ν lam : YoungDiagram}

/-- The order-`k` coordinate jet of the kernel at the monomial triple.
It is defined for every resolution chart, including at collisions. -/
abbrev UnionResolutionChart.Jet (U : UnionResolutionChart μ ν lam) (k : ℕ) :=
  MvPolynomial (TVar μ ν lam) ℂ ⧸ (U.kernelEquations ⊔ degGe k)

/-- The geometric torus acts on the jet algebra of every resolution chart.
The auxiliary degree can be set to one with `planeTorusParameter`. -/
def UnionResolutionChart.jetTorus (U : UnionResolutionChart μ ν lam) (k : ℕ) :
    (TBasis → ℂˣ) →* (U.Jet k →ₐ[ℂ] U.Jet k) :=
  chartQuotientTorus _ (U.kernelJet_homogeneous k)

/-- A polynomial of weight `γ` gives a jet eigenvector with character `χ_γ`.
This identifies the chart action with the weights used to count the jets. -/
theorem UnionResolutionChart.jetTorus_homogeneous (U : UnionResolutionChart μ ν lam)
    (k : ℕ) (τ : TBasis → ℂˣ) {γ : TBasis →₀ ℤ} {f : MvPolynomial (TVar μ ν lam) ℂ}
    (hf : IsWeightedHomogeneous (wT μ ν lam) f γ) :
    U.jetTorus k τ (Ideal.Quotient.mk _ f) = (chiU γ τ : ℂ) • (Ideal.Quotient.mk _ f : U.Jet k) := by
  change Ideal.Quotient.mkₐ ℂ _ (chartWeightScale _ τ f) = _
  rw [chartWeightScale_homogeneous _ τ hf, map_smul]
  rfl

/-- Truncating a higher jet retains the same coordinate representatives. -/
def UnionResolutionChart.jetRestriction (U : UnionResolutionChart μ ν lam) {k l : ℕ} (h : k ≤ l) :
    U.Jet l →ₐ[ℂ] U.Jet k :=
  Ideal.Quotient.factorₐ ℂ (sup_le_sup_left (fun _ hf d hd => h.trans (hf d hd)) U.kernelEquations)

/-- All maps in the tower of kernel jets intertwine coordinate scaling.
This also covers a resolution chart whose original denominator moves
under the action. -/
theorem UnionResolutionChart.jetRestriction_equivariant (U : UnionResolutionChart μ ν lam)
    {k l : ℕ} (h : k ≤ l) (τ : TBasis → ℂˣ) :
    (U.jetRestriction h).comp (U.jetTorus l τ) = (U.jetTorus k τ).comp (U.jetRestriction h) := by
  apply AlgHom.ext
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The three universal Hilbert families restrict to every finite jet of
the union ring. The kernel of the ambient chart presentation vanishes on
the union, so the polynomial quotient factors through the triple chart. -/
def UnionResolutionChart.jetChartMap (U : UnionResolutionChart μ ν lam) (k : ℕ) :
    TripleChartRing μ ν lam →ₐ[ℂ] U.Jet k :=
  (tripleChartCoordinateMap μ ν lam).liftOfSurjective (tripleChartCoordinateMap_surjective μ ν lam)
    (Ideal.Quotient.mkₐ ℂ _) (by
      intro f hf
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [U.kernelEquations_sup_degGe]
      exact Ideal.mem_sup_left (ker_tripleChartCoordinateMap_le_unionIdeal U.split hf))

variable (U : UnionResolutionChart μ ν lam) (k : ℕ)
local notation "jetMap" => U.jetChartMap k
local notation "jetAction" => U.jetTorus k
local notation "outMap" => AlgHom.comp (U.jetChartMap k) (tripleChartOutput μ ν lam)
local notation "leftMap" => AlgHom.comp (U.jetChartMap k) (tripleChartFirst μ ν lam)
local notation "rightMap" => AlgHom.comp (U.jetChartMap k) (tripleChartSecond μ ν lam)

/-- A polynomial evaluated in the universal triple restricts to its own
residue class in the jet algebra. -/
theorem UnionResolutionChart.jetChartMap_coordinates (f : MvPolynomial (TVar μ ν lam) ℂ) :
    jetMap (tripleChartCoordinateMap μ ν lam f) = Ideal.Quotient.mk _ f :=
  AlgHom.liftOfSurjective_apply _ _ _ _ f

/-- The chart-to-jet map is equivariant for every polynomial, giving the
jet its geometric action directly from the ambient triple. -/
theorem UnionResolutionChart.jetChartMap_equivariant (τ : TBasis → ℂˣ) :
    (jetMap).comp (tripleChartTorus μ ν lam τ) = (jetAction τ).comp jetMap := by
  apply AlgHom.ext
  intro a
  obtain ⟨f, rfl⟩ := tripleChartCoordinateMap_surjective μ ν lam a
  rw [AlgHom.comp_apply, ← AlgHom.comp_apply (tripleChartTorus μ ν lam τ),
    tripleChartTorus_coordinates, AlgHom.comp_apply, U.jetChartMap_coordinates, AlgHom.comp_apply,
    U.jetChartMap_coordinates]
  rfl

local notation "m" => monomialTripleIdeal μ ν lam
local notation "A" => TripleChartRing μ ν lam

/-- The map to each union jet extends over the ambient local ring at the
monomial triple. Every permissible denominator lifts to a polynomial
with nonzero constant term and is a unit to every finite jet order. -/
def UnionResolutionChart.localToJet : Localization.AtPrime m →ₐ[ℂ] U.Jet k :=
  IsLocalization.liftAlgHom (M := (m).primeCompl) (f := jetMap) fun a => by
    obtain ⟨f, hf⟩ := tripleChartCoordinateMap_surjective μ ν lam a.val
    rw [← hf, U.jetChartMap_coordinates]
    apply isUnit_mk_of_degGe_le (k := k) le_sup_right
    rw [← origin_coordinateMap_eq_constantCoeff, hf]
    exact a.property

/-- Geometric scaling commutes with restricting an arbitrary germ to
every finite jet. The local and jet constructions give the same action
on functions with a denominator as well as on polynomials. -/
theorem UnionResolutionChart.localToJet_equivariant (τ : TBasis → ℂˣ) :
    (U.localToJet k).comp (monomialTripleLocalTorus μ ν lam τ) = (jetAction τ).comp (U.localToJet k) := by
  apply IsLocalization.algHom_ext (m).primeCompl
  apply AlgHom.ext
  intro a
  have h (v : A) : U.localToJet k (algebraMap A (Localization.AtPrime m) v) = jetMap v :=
    IsLocalization.lift_eq _ _
  change U.localToJet k (monomialTripleLocalTorus μ ν lam τ (algebraMap A _ a)) =
    jetAction τ (U.localToJet k (algebraMap A _ a))
  rw [monomialTripleLocalTorus_algebraMap, h, h]
  exact AlgHom.congr_fun (U.jetChartMap_equivariant k τ) a

/-- Each universal border coordinate on the triple chart becomes a jet
eigenvector of its specified weight. The weight conventions on the three
blocks therefore apply to the specialized ordered families. -/
theorem UnionResolutionChart.jetTorus_chartCoordinate (τ : TBasis → ℂˣ) (v : TVar μ ν lam) :
    jetAction τ (jetMap (tripleChartCoordinateMap μ ν lam (X v))) =
      (chiU (wT μ ν lam v) τ : ℂ) • jetMap (tripleChartCoordinateMap μ ν lam (X v)) := by
  rw [U.jetChartMap_coordinates]
  exact U.jetTorus_homogeneous k τ (isWeightedHomogeneous_X ℂ _ v)

/-- The ordered output equations on a finite union jet are preserved
when both the base and every labelled plane coordinate are scaled. -/
theorem UnionResolutionChart.jetOrderedOutput_stable (ι : Type) [Fintype ι] (τ : TBasis → ℂˣ) :
    let I := orderedSpectrumFibreIdeal lam ι outMap
    I ≤ I.comap (orderedFamilyScale ι (jetAction τ) τ) :=
    orderedFamilyScale_preserves ι (jetAction τ) τ outMap outMap fun v => by
      simpa only [tripleChartCoordinateMap, aeval_X, tripleFamilyCoordinates, chartHomEquiv, wT,
        Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply] using
        U.jetTorus_chartCoordinate k τ (Sum.inr (Sum.inr v))

/-- Simultaneous scaling preserves the two ordered inputs' joint ideal on
each finite jet, including at a collision of the two input supports. -/
theorem UnionResolutionChart.jetOrderedInputs_stable (ι κ : Type) [Fintype ι] [Fintype κ] (τ : TBasis → ℂˣ) :
    let J := orderedSpectrumFibreProductIdeal ι κ leftMap rightMap
    J ≤ J.comap (orderedFamilyScale (ι ⊕ κ) (jetAction τ) τ) :=
    orderedFamilyScale_preserves_product ι κ (jetAction τ) τ leftMap rightMap leftMap rightMap
      (fun v => by simpa only [tripleChartCoordinateMap, aeval_X, tripleFamilyCoordinates, chartHomEquiv, wT,
        Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply] using U.jetTorus_chartCoordinate k τ (.inl v))
      (fun v => by simpa only [tripleChartCoordinateMap, aeval_X, tripleFamilyCoordinates, chartHomEquiv, wT,
        Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply] using U.jetTorus_chartCoordinate k τ (.inr (.inl v)))

/-- The ordered output algebra over any kernel jet has a geometric torus
action that scales the coefficients through the jet and gives every label
its plane weight. -/
def UnionResolutionChart.jetOrderedOutputTorus (ι : Type) [Fintype ι] :
    let O := MvPolynomial (ι × Fin 2) (U.Jet k) ⧸ orderedSpectrumFibreIdeal lam ι outMap
    (TBasis → ℂˣ) →* (O →ₐ[ℂ] O) :=
  orderedFamilyQuotientTorus ι jetAction _ (U.jetOrderedOutput_stable k ι)

/-- The ordered input product carries the same geometric torus over every
jet, including a jet at a collision of the two input supports. -/
def UnionResolutionChart.jetOrderedInputsTorus (ι κ : Type) [Fintype ι] [Fintype κ] :
    let O := MvPolynomial ((ι ⊕ κ) × Fin 2) (U.Jet k) ⧸ orderedSpectrumFibreProductIdeal ι κ leftMap rightMap
    (TBasis → ℂˣ) →* (O →ₐ[ℂ] O) :=
  orderedFamilyQuotientTorus (ι ⊕ κ) jetAction _ (U.jetOrderedInputs_stable k ι κ)

/-- The actual block-invariant Koszul terms over every finite kernel jet
carry the geometric action in all degrees, even over a nonreduced jet. -/
def UnionResolutionChart.jetInvariantCochainTorus (n : ℕ) :
    Representation ℂ (TBasis → ℂˣ)
      (orderedFibreInvariantCochains (ι := Cell μ) (κ := Cell ν) outMap leftMap rightMap n) :=
  orderedFamilyInvariantTorus (ι := Cell μ) (κ := Cell ν) jetAction outMap leftMap rightMap
    (U.jetOrderedOutput_stable k (Cell μ ⊕ Cell ν)) (U.jetOrderedInputs_stable k (Cell μ) (Cell ν)) n

/-- Simultaneous geometric scaling commutes with the differential of
the block-invariant Koszul complex on each finite union jet. -/
theorem UnionResolutionChart.jetInvariantCochainTorus_differential (τ : TBasis → ℂˣ) (n : ℕ)
    (a : orderedFibreInvariantCochains (ι := Cell μ) (κ := Cell ν) outMap leftMap rightMap n) :
    U.jetInvariantCochainTorus k (n+1) τ (orderedFibreInvariantDifferential outMap leftMap rightMap n a) =
      orderedFibreInvariantDifferential outMap leftMap rightMap n (U.jetInvariantCochainTorus k n τ a) :=
  orderedFamilyInvariantTorus_differential (ι := Cell μ) (κ := Cell ν) jetAction outMap leftMap rightMap
    (U.jetOrderedOutput_stable k (Cell μ ⊕ Cell ν)) (U.jetOrderedInputs_stable k (Cell μ) (Cell ν)) τ n a

end
end UnionCorr
