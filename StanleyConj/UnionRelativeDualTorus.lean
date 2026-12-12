import StanleyConj.UnionRelativeKoszulTorus
import StanleyConj.UnionFixedKernelCharacter

/-!
# Equivariant duality and specialization for the ordered resolution

Dual terms are functionals with values in the affine base. Scaling acts
on those values as well as on the argument. This gives chain actions
with the normalization required by the geometric union ring.
-/

open MvPolynomial CategoryTheory
namespace UnionCorr.Isospectral
noncomputable section

set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

local notation "T" => (TBasis → ℂˣ)
variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable (b : T →* (R →ₐ[ℂ] R))

section Dual
variable {E : Type*} [AddCommGroup E] [Module R E] [Module ℂ E]

/-- The contragredient action on the relative dual of a semilinear
representation translates the value in the base after pulling the argument
back by the inverse torus element. This preserves base-linearity. -/
def relativeDualTorus (u : Representation ℂ T E)
    (hu : ∀ τ r (x : E), u τ (r • x) = b τ r • u τ x) :
    Representation ℂ T (Module.Dual R E) where
  toFun τ := {
    toFun := fun l => {
      toFun := fun x => b τ (l (u τ⁻¹ x))
      map_add' := by intro x y; simp
      map_smul' := by
        intro r x
        rw [hu, map_smul, smul_eq_mul, map_mul]
        change (b τ * b τ⁻¹) r * _ = r * _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl }
    map_add' := fun l m => LinearMap.ext fun x => (b τ).map_add _ _
    map_smul' := fun c l => LinearMap.ext fun x => (b τ).toLinearMap.map_smul c _ }
  map_one' := by
    apply LinearMap.ext
    intro l
    apply LinearMap.ext
    intro x
    change b 1 (l (u (1 : T)⁻¹ x)) = l x
    simp
  map_mul' τ υ := by
    apply LinearMap.ext
    intro l
    apply LinearMap.ext
    intro x
    change b (τ * υ) (l (u (τ * υ)⁻¹ x)) = b τ (b υ (l (u υ⁻¹ (u τ⁻¹ x))))
    rw [mul_inv_rev, map_mul, map_mul]
    rfl

end Dual

variable {μ ν lam : YoungDiagram} {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
local notation "Y" => ι ⊕ κ

/-- An ordered polynomial quotient over an affine base admits simultaneous
scaling when each torus pullback carries its defining ideal into itself. -/
abbrev StableOrderedIdeal (η : Type*) (I : Ideal (MvPolynomial (η × Fin 2) R)) : Prop :=
  ∀ τ : T, I ≤ I.comap (orderedFamilyScale η (b τ) τ)

local notation "Io" => orderedSpectrumFibreIdeal lam Y p
local notation "Ji" => orderedSpectrumFibreProductIdeal ι κ p₁ p₂
local notation "forms" => orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂

/-- On block-invariant forms, multiplying a form by a base coefficient
scales its translate by the translate of that coefficient. This is what
allows the action to be dualized over the affine base. -/
theorem orderedFamilyInvariantTorus_smul (ho : StableOrderedIdeal b Y Io) (hi : StableOrderedIdeal b Y Ji)
    (n : ℕ) (τ : T) (r : R) (a : forms n) :
    orderedFamilyInvariantTorus b p p₁ p₂ ho hi n τ (r • a) =
      b τ r • orderedFamilyInvariantTorus b p p₁ p₂ ho hi n τ a := by
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  exact orderedFamilyHomTorus_smul b ho hi τ r _

/-- The geometric torus acts on the actual base-linear dual terms of the
ordered kernel over any affine base with stable ordered equations. -/
def orderedFamilyDualTorus (ho : StableOrderedIdeal b Y Io) (hi : StableOrderedIdeal b Y Ji) (n : ℕ) :
    Representation ℂ T (Module.Dual R (forms n)) :=
  relativeDualTorus b (orderedFamilyInvariantTorus b p p₁ p₂ ho hi n)
    (orderedFamilyInvariantTorus_smul b p p₁ p₂ ho hi n)

/-- Every boundary of the relative dual kernel commutes with the
geometric action. The inverse on cochain arguments fixes the direction
of the torus character when passing to homology. -/
theorem orderedFamilyDualTorus_boundary (ho : StableOrderedIdeal b Y Io) (hi : StableOrderedIdeal b Y Ji)
    (τ : T) (n : ℕ) (l : Module.Dual R (forms (n+1))) :
    orderedFamilyDualTorus b p p₁ p₂ ho hi n τ ((orderedFibreInvariantDifferential p p₁ p₂ n).dualMap l) =
      (orderedFibreInvariantDifferential p p₁ p₂ n).dualMap (orderedFamilyDualTorus b p p₁ p₂ ho hi (n+1) τ l) := by
  apply LinearMap.ext
  intro a
  exact congrArg (fun v => b τ (l v)) (orderedFamilyInvariantTorus_differential b p p₁ p₂ ho hi τ⁻¹ n a).symm

/-- The normalized trace representative has weight zero on the dual
complex over a moving base. On a free resolution chart this fixes the
generator that identifies zeroth homology with the union ring. -/
theorem orderedFamilyDualTorus_trace (ho : StableOrderedIdeal b Y Io) (hi : StableOrderedIdeal b Y Ji)
    (τ : T) (d : ℕ) :
    orderedFamilyDualTorus b p p₁ p₂ ho hi 0 τ (orderedFamilyTraceZeroCochain p p₁ p₂ d) =
      orderedFamilyTraceZeroCochain p p₁ p₂ d := by
  apply LinearMap.ext
  intro a
  change b τ (orderedFamilyTraceZeroCochain _ _ _ d (orderedFamilyInvariantTorus b p p₁ p₂ ho hi 0 τ⁻¹ a)) = _
  rw [orderedFamilyInvariantTorus_traceZero]
  change (b τ * b τ⁻¹) _ = _
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Translating a scalar multiple of a dual cochain translates the
scalar in the base ring. This is the semilinearity needed by the
quotient presentation of zeroth homology. -/
theorem orderedFamilyDualTorus_smul (ho : StableOrderedIdeal b Y Io) (hi : StableOrderedIdeal b Y Ji)
    (n : ℕ) (τ : T) (r : R) (l : Module.Dual R (forms n)) :
    orderedFamilyDualTorus b p p₁ p₂ ho hi n τ (r • l) =
      b τ r • orderedFamilyDualTorus b p p₁ p₂ ho hi n τ l := by
  apply LinearMap.ext
  intro a
  exact map_mul (b τ) r _

local notation "K" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
set_option quotPrecheck false in
local notation "proj₀" => ((K).pOpcycles 0 ≫ (K).isoHomologyι₀.inv).hom

set_option maxHeartbeats 900000 in
/-- If a degree-zero representative is the class of a scalar times
normalized trace, its torus translate represents the translated scalar
times the same trace. Thus whenever trace identifies the union quotient
with zeroth homology, its augmentation respects the geometric action. -/
theorem orderedFamilyDualTorus_traceClass (ho : StableOrderedIdeal b Y Io) (hi : StableOrderedIdeal b Y Ji)
    (τ : T) (d : ℕ) (r : R) (l : Module.Dual R (forms 0))
    (hl : proj₀ l = r • orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ d) :
    proj₀ (orderedFamilyDualTorus b p p₁ p₂ ho hi 0 τ l) =
      b τ r • orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ d := by
  let tr := orderedFamilyTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂ d
  let δ := (orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂ 0).dualMap
  have rel (x y : Module.Dual R (forms 0)) :
      proj₀ x = proj₀ y ↔ ∃ z, δ z = x - y := by
    rw [← (homologyZeroEquivQuotient K).injective.eq_iff]
    rw [homologyZeroEquivQuotient_projection, homologyZeroEquivQuotient_projection]
    exact Submodule.Quotient.eq _
  change proj₀ l = r • proj₀ tr at hl
  rw [← map_smul] at hl
  obtain ⟨z, hz⟩ := (rel l (r • tr)).mp hl
  change proj₀ _ = b τ r • proj₀ tr
  rw [← map_smul]
  apply (rel _ _).mpr
  refine ⟨orderedFamilyDualTorus b p p₁ p₂ ho hi 1 τ z, ?_⟩
  rw [← orderedFamilyDualTorus_boundary b p p₁ p₂ ho hi τ 0 z]
  change orderedFamilyDualTorus b p p₁ p₂ ho hi 0 τ (δ z) = _
  rw [hz, map_sub, orderedFamilyDualTorus_smul, orderedFamilyDualTorus_trace]

/-- At a complex monomial triple the relative dual action is the very
chain operator used to define the transported Tor character, in each
degree and for each plane torus parameter. -/
theorem orderedFamilyDualTorus_at_monomial (μ ν lam : YoungDiagram) (n : ℕ) (t : PlaneTorus) :
    orderedFamilyDualTorus (ι := ι) (κ := κ) (1 : T →* (ℂ →ₐ[ℂ] ℂ)) (monomialChartPoint lam)
        (monomialChartPoint μ) (monomialChartPoint ν) (monomialOrderedOutput_stable lam Y)
        (monomialOrderedInputs_stable (ι := ι) (κ := κ) μ ν) n (planeTorusParameter t) =
      ((fixedDualKernelTorus (ι := ι) (κ := κ) μ ν lam t).f n).hom := by
  apply LinearMap.ext
  intro l
  apply LinearMap.ext
  intro a
  have h : (planeTorusParameter t)⁻¹ = planeTorusParameter t⁻¹ := by
    funext v
    cases v <;> simp [planeTorusParameter]
  change l (orderedFamilyInvariantTorus _ _ _ _ _ _ n (planeTorusParameter t)⁻¹ a) =
    l (fixedInvariantCochainTorus (ι := ι) (κ := κ) μ ν lam n t⁻¹ a)
  rw [h, orderedFamilyInvariantTorus_at_monomial]

end
end UnionCorr.Isospectral
