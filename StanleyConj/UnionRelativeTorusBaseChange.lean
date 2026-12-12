import StanleyConj.UnionRelativeDualTorus

/-!
# Torus-equivariant base change for the ordered dual kernel

An equivariant base map must intertwine the geometric actions on the
two ordered algebras and on each coordinate argument. On a free output
chart these agreements pass to the dual specialization maps of the resolution.
-/

open MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

local notation "T" => (TBasis → ℂˣ)
variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
variable [Algebra R S] [IsScalarTower ℂ R S]
variable (b : T →* (R →ₐ[ℂ] R)) (c : T →* (S →ₐ[ℂ] S))
local notation "s" => IsScalarTower.toAlgHom ℂ R S

/-- Specializing a polynomial quotient to its extended ideal intertwines
simultaneous scaling on both bases. This is the equivariance of the
specific scalar-extension map used in the Koszul resolution. -/
theorem polynomialQuotientSpecialize_torus (hs : ∀ τ : T, AlgHom.comp s (b τ) = AlgHom.comp (c τ) s) {η : Type*}
    {I : Ideal (MvPolynomial (η × Fin 2) R)} {J : Ideal (MvPolynomial (η × Fin 2) S)}
    (h : I.map (MvPolynomial.map (algebraMap R S)) = J)
    (hI : StableOrderedIdeal b η I) (hJ : StableOrderedIdeal c η J) (τ : T) (x : MvPolynomial (η × Fin 2) R ⧸ I) :
    polynomialQuotientSpecialize h (orderedFamilyQuotientTorus η b I hI τ x) =
      orderedFamilyQuotientTorus η c J hJ τ (polynomialQuotientSpecialize h x) := by
  have hij : I ≤ J.comap (mapAlgHom (σ := η × Fin 2) s) := h ▸ Ideal.le_comap_map
  exact AlgHom.congr_fun (orderedFamilyQuotientTorus_specialize η b c s τ (hs τ) I J hI hJ hij) x

/-- A relative direction and its scalar extension have the same labelled
plane character under an equivariant base map. -/
theorem specializeDirections_torus (hs : ∀ τ : T, AlgHom.comp s (b τ) = AlgHom.comp (c τ) s) {η : Type*} [Fintype η] (τ : T) (v : (η × Fin 2) →₀ R) :
    specializeDirections (S := S) (orderedDirectionTorus b τ v) =
      orderedDirectionTorus c τ (specializeDirections (S := S) v) := by
  ext i
  let w : ℂ := Window.AidealAux.chiU (orderedPlaneWeight i) τ
  change s (w • b τ (v i)) = w • c τ (s (v i))
  rw [map_smul]
  exact congrArg (w • ·) (AlgHom.congr_fun (hs τ) (v i))

variable {μ ν lam : YoungDiagram} {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
local notation "Y" => ι ⊕ κ
local notation "q" => AlgHom.comp s p
local notation "q₁" => AlgHom.comp s p₁
local notation "q₂" => AlgHom.comp s p₂
local notation "I" => orderedSpectrumFibreIdeal lam Y p
local notation "J" => orderedSpectrumFibreProductIdeal ι κ p₁ p₂
local notation "I'" => orderedSpectrumFibreIdeal lam Y q
local notation "J'" => orderedSpectrumFibreProductIdeal ι κ q₁ q₂
local notation "α" => orderedHomSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂
local notation "β" => orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂

/-- Conjugation on the coefficient Hom commutes with extension of
scalars along an equivariant map. No freeness is required for this
identity on specialized maps. -/
theorem orderedHomSpecialize_torus
    (hs : ∀ τ : T, AlgHom.comp s (b τ) = AlgHom.comp (c τ) s)
    (ho : StableOrderedIdeal b Y I) (hi : StableOrderedIdeal b Y J)
    (ho' : StableOrderedIdeal c Y I') (hi' : StableOrderedIdeal c Y J') (τ : T) (f : (MvPolynomial (Y × Fin 2) R ⧸ I) →ₗ[R] (MvPolynomial (Y × Fin 2) R ⧸ J)) :
    α (orderedFamilyHomTorus b ho hi τ f) = orderedFamilyHomTorus c ho' hi' τ (α f) := by
  let hM := map_orderedSpectrumFibreIdeal (ι := Y) p s
  let hN := map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ s
  let a := polynomialQuotientSpecialize hM
  let d := polynomialQuotientSpecialize hN
  let r := orderedFamilyQuotientTorus Y b I ho
  let r' := orderedFamilyQuotientTorus Y c I' ho'
  let t := orderedFamilyQuotientTorus Y b J hi
  let t' := orderedFamilyQuotientTorus Y c J' hi'
  apply (isBaseChange_polynomialQuotientSpecialize hM).algHom_ext
  intro x
  refine (orderedHomSpecialize_apply (ι := ι) (κ := κ) (S := S) p p₁ p₂ _ x).trans ?_
  change d (t τ (f (r τ⁻¹ x))) = t' τ (α f (r' τ⁻¹ (a x)))
  have hx : a (r τ⁻¹ x) = r' τ⁻¹ (a x) := polynomialQuotientSpecialize_torus b c hs hM ho ho' τ⁻¹ x
  rw [← hx, orderedHomSpecialize_apply]
  exact polynomialQuotientSpecialize_torus b c hs hN hi hi' τ _

/-- All invariant alternating cochains specialize equivariantly. This
applies to an arbitrary equivariant affine base map, including reduction
of a nonreduced jet to its residue field. -/
theorem orderedInvariantCochainSpecialize_torus
    (hs : ∀ τ : T, AlgHom.comp s (b τ) = AlgHom.comp (c τ) s)
    (ho : StableOrderedIdeal b Y I) (hi : StableOrderedIdeal b Y J)
    (ho' : StableOrderedIdeal c Y I') (hi' : StableOrderedIdeal c Y J') (n : ℕ) (τ : T)
    (a : orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) :
    β n (orderedFamilyInvariantTorus b p p₁ p₂ ho hi n τ a) =
      orderedFamilyInvariantTorus c q q₁ q₂ ho' hi' n τ (β n a) := by
  let D := orderedDirectionTorus (η := Y) b
  let D' := orderedDirectionTorus (η := Y) c
  let u := specializeDirections (σ := Y × Fin 2) (R := R) (S := S)
  let H := orderedFamilyHomTorus b ho hi
  let H' := orderedFamilyHomTorus c ho' hi'
  let F := specializeCoordinateForm (σ := Y × Fin 2) (S := S) α n
  apply Subtype.ext
  apply (Finsupp.basisSingleOne : Module.Basis (Y × Fin 2) S _).ext_alternating
  intro v _
  let w (i : Fin n) := Finsupp.single (v i) (1 : R)
  have hw (i : Fin n) : Finsupp.single (v i) (1 : S) = u (w i) := (specializeDirections_single _).symm
  let aτ := orderedFamilyInvariantTorus b p p₁ p₂ ho hi n τ a
  change F aτ.val (fun i => Finsupp.single (v i) 1) = H' τ (F a.val (fun i => D' τ⁻¹ (Finsupp.single (v i) 1)))
  simp_rw [hw]
  rw [show F aτ.val (fun i => u (w i)) = α (aτ.val w) from specializeCoordinateForm_apply (S := S) α n aτ.val w]
  change α (H τ (a.val (fun i => D τ⁻¹ (w i)))) = _
  have hd (j : Fin n) : D' τ⁻¹ (u (w j)) = u (D τ⁻¹ (w j)) := (specializeDirections_torus b c hs τ⁻¹ _).symm
  simp_rw [hd]
  rw [show F a.val (fun i => u (D τ⁻¹ (w i))) = α (a.val (fun i => D τ⁻¹ (w i))) from
    specializeCoordinateForm_apply (S := S) α n a.val _]
  exact orderedHomSpecialize_torus b c p p₁ p₂ hs ho hi ho' hi' τ _

set_option maxHeartbeats 1000000 in
/-- On a free output chart the specialization map of the relative dual
kernel is torus-equivariant term by term. Together with its boundary
identity this gives equivariant specialization for the complex computing Tor. -/
theorem orderedDualCochainSpecialize_torus
    (hs : ∀ τ : T, AlgHom.comp s (b τ) = AlgHom.comp (c τ) s)
    (ho : StableOrderedIdeal b Y I) (hi : StableOrderedIdeal b Y J)
    (ho' : StableOrderedIdeal c Y I') (hi' : StableOrderedIdeal c Y J') [Module.Free R (MvPolynomial (Y × Fin 2) R ⧸ I)]
    (n : ℕ) (τ : T) (l : Module.Dual R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n)) :
    orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n (orderedFamilyDualTorus b p p₁ p₂ ho hi n τ l) =
      orderedFamilyDualTorus c q q₁ q₂ ho' hi' n τ (orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n l) := by
  let F := isBaseChange_orderedInvariantCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ n
  apply F.algHom_ext
  intro a
  unfold orderedDualCochainSpecialize
  rw [IsBaseChange.toDual_comp_apply]
  change s (b τ (l (orderedFamilyInvariantTorus b p p₁ p₂ ho hi n τ⁻¹ a))) =
    c τ (F.toDual l (orderedFamilyInvariantTorus c q q₁ q₂ ho' hi' n τ⁻¹ (β n a)))
  rw [← orderedInvariantCochainSpecialize_torus b c p p₁ p₂ hs, IsBaseChange.toDual_comp_apply]
  exact AlgHom.congr_fun (hs τ) _

set_option maxHeartbeats 1200000 in
/-- Suppose both ordered algebras are free on an equivariant affine base.
For any specialization to three specified chart families, the dual terms
extend scalars together, compatibly with boundaries, trace representatives,
and the geometric action. Naming the target families explicitly lets one
use this result when the target is given by three monomial ideals. -/
theorem exists_equivariantDualSpecialization
    (hs : ∀ τ : T, AlgHom.comp s (b τ) = AlgHom.comp (c τ) s)
    (ho : StableOrderedIdeal b Y I) (hi : StableOrderedIdeal b Y J)
    [Module.Free R (MvPolynomial (Y × Fin 2) R ⧸ I)]
    [Module.Free R (MvPolynomial (Y × Fin 2) R ⧸ J)]
    (u : ChartRing lam →ₐ[ℂ] S) (u₁ : ChartRing μ →ₐ[ℂ] S) (u₂ : ChartRing ν →ₐ[ℂ] S)
    (hu : q = u) (hu₁ : q₁ = u₁) (hu₂ : q₂ = u₂)
    (hU : StableOrderedIdeal c Y (orderedSpectrumFibreIdeal lam Y u))
    (hV : StableOrderedIdeal c Y (orderedSpectrumFibreProductIdeal ι κ u₁ u₂)) :
    ∃ sp : ∀ n : ℕ,
        Module.Dual R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) →ₗ[R]
          Module.Dual S (orderedFibreInvariantCochains (ι := ι) (κ := κ) u u₁ u₂ n),
      (∀ n, IsBaseChange S (sp n)) ∧
      (∀ n l, sp n ((orderedFibreInvariantDifferential p p₁ p₂ n).dualMap l) =
        (orderedFibreInvariantDifferential u u₁ u₂ n).dualMap (sp (n + 1) l)) ∧
      (∀ d, sp 0 (orderedFamilyTraceZeroCochain p p₁ p₂ d) =
        orderedFamilyTraceZeroCochain u u₁ u₂ d) ∧
      (∀ n τ l, sp n (orderedFamilyDualTorus b p p₁ p₂ ho hi n τ l) =
        orderedFamilyDualTorus c u u₁ u₂ hU hV n τ (sp n l)) := by
  subst u u₁ u₂
  exact ⟨orderedDualCochainSpecialize p p₁ p₂,
    isBaseChange_orderedDualCochainSpecialize p p₁ p₂,
    orderedDualCochainSpecialize_boundary p p₁ p₂,
    orderedDualCochainSpecialize_trace p p₁ p₂,
    orderedDualCochainSpecialize_torus b c p p₁ p₂ hs ho hi hU hV⟩

section Monomial
local notation "pt" => monomialChartPoint
local notation "forms" => orderedFibreInvariantCochains (ι := ι) (κ := κ)

/-- An equivariant specialization to the monomial triple consists of
scalar-extension maps in every dual degree. They commute with the boundaries,
send normalized trace to normalized trace, and intertwine the geometric
action with the closed chain operators used in the Tor character. -/
def HasMonomialDualSpecialization
    (outStable : StableOrderedIdeal b (ι ⊕ κ) (orderedSpectrumFibreIdeal lam (ι ⊕ κ) p))
    (inStable : StableOrderedIdeal b (ι ⊕ κ) (orderedSpectrumFibreProductIdeal ι κ p₁ p₂))
    (z : R →ₐ[ℂ] ℂ) : Prop :=
  letI := z.toRingHom.toAlgebra
  ∃ sp : ∀ n : ℕ, Module.Dual R (forms p p₁ p₂ n) →ₗ[R] Module.Dual ℂ (forms (pt lam) (pt μ) (pt ν) n),
    (∀ n, IsBaseChange ℂ (sp n)) ∧
    (∀ n l, sp n ((orderedFibreInvariantDifferential p p₁ p₂ n).dualMap l) =
      (orderedFibreInvariantDifferential (pt lam) (pt μ) (pt ν) n).dualMap (sp (n + 1) l)) ∧
    (∀ d, sp 0 (orderedFamilyTraceZeroCochain p p₁ p₂ d) =
      orderedFamilyTraceZeroCochain (pt lam) (pt μ) (pt ν) d) ∧
    (∀ n (t : PlaneTorus) l, sp n (orderedFamilyDualTorus b p p₁ p₂ outStable inStable n (planeTorusParameter t) l) =
      ((fixedDualKernelTorus (ι := ι) (κ := κ) μ ν lam t).f n).hom (sp n l))

set_option maxHeartbeats 1000000 in
/-- On any affine base with both ordered algebras free, an invariant
evaluation whose three families are the specified monomial ideals has
the equivariant dual specialization used to compute the fixed character. -/
theorem hasMonomialDualSpecialization_of_free
    (outStable : StableOrderedIdeal b (ι ⊕ κ) (orderedSpectrumFibreIdeal lam (ι ⊕ κ) p))
    (inStable : StableOrderedIdeal b (ι ⊕ κ) (orderedSpectrumFibreProductIdeal ι κ p₁ p₂))
    (z : R →ₐ[ℂ] ℂ)
    [Module.Free R (MvPolynomial (Y × Fin 2) R ⧸ I)] [Module.Free R (MvPolynomial (Y × Fin 2) R ⧸ J)]
    (hz : ∀ τ : T, z.comp (b τ) = z)
    (hout : z.comp p = pt lam) (hleft : z.comp p₁ = pt μ) (hright : z.comp p₂ = pt ν) :
    HasMonomialDualSpecialization b p p₁ p₂ outStable inStable z := by
  let := z.toRingHom.toAlgebra
  let : IsScalarTower ℂ R ℂ := IsScalarTower.of_algebraMap_eq' z.comp_algebraMap.symm
  let trivial : T →* (ℂ →ₐ[ℂ] ℂ) := 1
  obtain ⟨sp, hbase, hboundary, htrace, htorus⟩ :=
    exists_equivariantDualSpecialization b trivial p p₁ p₂ hz outStable inStable
      (pt lam) (pt μ) (pt ν) hout hleft hright (monomialOrderedOutput_stable lam Y)
      (monomialOrderedInputs_stable (ι := ι) (κ := κ) μ ν)
  refine ⟨sp, hbase, hboundary, htrace, fun n t l => ?_⟩
  exact (htorus n (planeTorusParameter t) l).trans
    (LinearMap.congr_fun (orderedFamilyDualTorus_at_monomial (ι := ι) (κ := κ) μ ν lam n t) (sp n l))

end Monomial

end
end UnionCorr.Isospectral
