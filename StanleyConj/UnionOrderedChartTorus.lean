import StanleyConj.UnionFixedFibreAction

/-!
# Equivariant specialization of the ordered chart

Coordinate scaling acts on the base entries and on each labelled plane
coordinate. Homogeneity of the reduced total-space equations allows this
action to descend after affine base change, including to the finite jets.
-/

open MvPolynomial Geo UnionCorr.Window.AidealAux
namespace UnionCorr
open Isospectral
noncomputable section

variable {σ : Type*}

/-- Pullback under the diagonal torus action on a polynomial chart.
Each variable is multiplied by the character of its assigned weight. -/
def chartWeightScale (w : σ → TBasis →₀ ℤ) (τ : TBasis → ℂˣ) :
    MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun v => C (chiU (w v) τ : ℂ) * X v

/-- On weight `γ`, coordinate scaling acts by the scalar `χ_γ`. -/
theorem chartWeightScale_homogeneous (w : σ → TBasis →₀ ℤ) (τ : TBasis → ℂˣ)
    {f : MvPolynomial σ ℂ} {γ : TBasis →₀ ℤ} (hf : IsWeightedHomogeneous w f γ) :
    chartWeightScale w τ f = (chiU γ τ : ℂ) • f := by
  apply MvPolynomial.funext
  intro z
  have h : (aeval z).comp (chartWeightScale w τ) = aeval (torusAct w τ z) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [chartWeightScale, torusAct]
  change (aeval z) (chartWeightScale w τ f) = _
  rw [← AlgHom.comp_apply, h, aeval_eq_eval, WGA.ChartNum.eval_torusAct_of_hom _ _ _ hf,
    MvPolynomial.smul_eq_C_mul, map_mul, eval_C]

/-- A weight-homogeneous ideal is stable under chart scaling, including
ideals defining infinitesimal neighbourhoods. -/
theorem chartWeightScale_preserves (w : σ → TBasis →₀ ℤ)
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I) (τ : TBasis → ℂˣ) :
    I ≤ I.comap (chartWeightScale w τ) := by
  classical
  intro f hf
  change chartWeightScale w τ f ∈ I
  rw [← finsum_weightedHomogeneousComponent w f,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f), map_sum]
  apply Ideal.sum_mem
  intro γ _
  rw [chartWeightScale_homogeneous w τ (weightedHomogeneousComponent_mem _ _ _)]
  exact Submodule.smul_of_tower_mem I _ (hI f hf γ)

/-- The geometric action on a homogeneous chart quotient by algebra maps.
The group law gives inverses also for nonreduced quotients. -/
def chartQuotientTorus (w : σ → TBasis →₀ ℤ) {I : Ideal (MvPolynomial σ ℂ)}
    (hI : IsHomogeneousIdeal w I) :
    (TBasis → ℂˣ) →* ((MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial σ ℂ ⧸ I)) where
  toFun τ := Ideal.quotientMapₐ I (chartWeightScale w τ) (chartWeightScale_preserves w hI τ)
  map_one' := by
    ext x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (chartWeightScale w 1 f) = Ideal.Quotient.mk I f
    have h : chartWeightScale w 1 = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      intro v
      simp [chartWeightScale, chiU_one]
    rw [h]
    rfl
  map_mul' τ υ := by
    ext x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (chartWeightScale w (τ * υ) f) =
      Ideal.Quotient.mk I (chartWeightScale w τ (chartWeightScale w υ f))
    have h : chartWeightScale w (τ * υ) = (chartWeightScale w τ).comp (chartWeightScale w υ) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp [chartWeightScale, chiU_mul, mul_left_comm, mul_comm]
    rw [h]
    rfl

namespace Isospectral
variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Apply a base map to the coefficients and simultaneously scale each
labelled plane variable by its coordinate character. -/
def orderedFamilyScale (ι : Type*) (b : R →ₐ[ℂ] S) (τ : TBasis → ℂˣ) :
    MvPolynomial (ι × Fin 2) R →ₐ[ℂ] MvPolynomial (ι × Fin 2) S :=
  ((aeval fun v : ι × Fin 2 => (chiU (orderedPlaneWeight v) τ : ℂ) • (X v : MvPolynomial _ S)).restrictScalars ℂ).comp
    (mapAlgHom b)

/-- On coefficients the simultaneous scaling is the given base map. -/
@[simp] theorem orderedFamilyScale_C (ι : Type*) (b : R →ₐ[ℂ] S) (τ : TBasis → ℂˣ) (r : R) :
    orderedFamilyScale ι b τ (C r) = C (b r) := by
  simp [orderedFamilyScale]

/-- A labelled plane coordinate retains its character after any base map. -/
@[simp] theorem orderedFamilyScale_X (ι : Type*) (b : R →ₐ[ℂ] S) (τ : TBasis → ℂˣ) (v : ι × Fin 2) :
    orderedFamilyScale ι b τ (X v) = (chiU (orderedPlaneWeight v) τ : ℂ) • X v := by
  simp [orderedFamilyScale]

/-- If a base map rescales the border entries of two chart families by
their prescribed characters, simultaneous scaling takes the ordered source
equations into the ordered target equations. Only the universal total-space
ideal is reduced. Both affine bases and their fibres may have nilpotents. -/
theorem orderedFamilyScale_preserves {ρ : YoungDiagram} (ι : Type*) [Fintype ι]
    (b : R →ₐ[ℂ] S) (τ : TBasis → ℂˣ) (p : ChartRing ρ →ₐ[ℂ] R) (q : ChartRing ρ →ₐ[ℂ] S)
    (hp : ∀ v, b (p (Ideal.Quotient.mk _ (X v))) = (chiU (chartWt ρ v) τ : ℂ) • q (Ideal.Quotient.mk _ (X v))) :
    orderedSpectrumFibreIdeal ρ ι p ≤ (orderedSpectrumFibreIdeal ρ ι q).comap (orderedFamilyScale ι b τ) := by
  let π := orderedChartPresentation ρ ι
  let P := (mapAlgHom (σ := ι × Fin 2) p).comp π
  let Q := (mapAlgHom (σ := ι × Fin 2) q).comp π
  let w := Sum.elim (orderedPlaneWeight (ι := ι)) (chartWt ρ)
  have h : (orderedFamilyScale ι b τ).comp P = Q.comp (chartWeightScale w τ) := by
    apply MvPolynomial.algHom_ext
    rintro (v | v)
    · simp [P, Q, π, orderedChartPresentation, chartWeightScale, w, Algebra.smul_def]
    · simp [P, Q, π, orderedChartPresentation, chartWeightScale, w, hp, Algebra.smul_def]
  rw [← map_orderedChartRelations ρ ι p, Ideal.map_le_iff_le_comap]
  intro f hf
  change orderedFamilyScale ι b τ (P f) ∈ orderedSpectrumFibreIdeal ρ ι q
  rw [← AlgHom.comp_apply, h, AlgHom.comp_apply, ← map_orderedChartRelations ρ ι q]
  exact Ideal.mem_map_of_mem Q ((chartWeightScale_preserves _ (orderedChartRelations_homogeneous ρ ι) τ) hf)

/-- Relabelling a block commutes with simultaneous base and plane scaling.
The labels may be injected into a larger set of variables. -/
theorem orderedFamilyScale_rename {ι κ : Type*} (j : ι → κ) (b : R →ₐ[ℂ] S) (τ : TBasis → ℂˣ)
    (f : MvPolynomial (ι × Fin 2) R) :
    orderedFamilyScale κ b τ (rename (fun v => (j v.1, v.2)) f) =
      rename (fun v => (j v.1, v.2)) (orderedFamilyScale ι b τ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f v hf => simp [hf, orderedPlaneWeight, Algebra.smul_def]

/-- With compatible scaling of both input families, the sum of their two
ordered ideals is preserved. Thus the same base action descends to both
algebras used in the block-invariant Koszul differential. -/
theorem orderedFamilyScale_preserves_product {μ ν : YoungDiagram} (ι κ : Type*) [Fintype ι] [Fintype κ]
    (b : R →ₐ[ℂ] S) (τ : TBasis → ℂˣ)
    (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    (q₁ : ChartRing μ →ₐ[ℂ] S) (q₂ : ChartRing ν →ₐ[ℂ] S)
    (h₁ : ∀ v, b (p₁ (Ideal.Quotient.mk _ (X v))) = (chiU (chartWt μ v) τ : ℂ) • q₁ (Ideal.Quotient.mk _ (X v)))
    (h₂ : ∀ v, b (p₂ (Ideal.Quotient.mk _ (X v))) = (chiU (chartWt ν v) τ : ℂ) • q₂ (Ideal.Quotient.mk _ (X v))) :
    orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ≤
      (orderedSpectrumFibreProductIdeal ι κ q₁ q₂).comap (orderedFamilyScale (ι ⊕ κ) b τ) := by
  apply sup_le <;> rw [Ideal.map_le_iff_le_comap]
  · intro f hf
    simp only [Ideal.mem_comap]
    rw [orderedFamilyScale_rename Sum.inl]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (orderedFamilyScale_preserves ι b τ p₁ q₁ h₁ hf))
  · intro f hf
    simp only [Ideal.mem_comap]
    rw [orderedFamilyScale_rename Sum.inr]
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (orderedFamilyScale_preserves κ b τ p₂ q₂ h₂ hf))

/-- At a complex fixed point simultaneous scaling specializes to the
ordered plane action used in the computed Tor character. This fixes the
parameter convention before passing to cochains. -/
theorem orderedFamilyScale_at_field (ι : Type*) (t : PlaneTorus) :
    orderedFamilyScale ι (AlgHom.id ℂ ℂ) (planeTorusParameter t) = orderedPlaneScale t := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, d⟩
  fin_cases d <;> simp [orderedPlaneScale, orderedPlaneWeight, dirWt, planeTorusParameter,
    chiU, MvPolynomial.smul_eq_C_mul]

/-- Simultaneous changes of base and plane scaling compose, multiplying
the torus parameters. In particular, parameter one gives the ordinary
specialization of the ordered polynomial algebra. -/
theorem orderedFamilyScale_comp {T : Type*} [CommRing T] [Algebra ℂ T] (ι : Type*)
    (b : R →ₐ[ℂ] S) (c : S →ₐ[ℂ] T) (τ υ : TBasis → ℂˣ) :
    (orderedFamilyScale ι c τ).comp (orderedFamilyScale ι b υ) =
      orderedFamilyScale ι (c.comp b) (τ * υ) := by
  apply MvPolynomial.algHom_ext'
  · ext1 r
    simp
  · intro v
    simp [chiU_mul, smul_smul, mul_comm]

/-- Parameter one is ordinary base change on the labelled coordinates. -/
theorem orderedFamilyScale_one (ι : Type*) (b : R →ₐ[ℂ] S) :
    orderedFamilyScale ι b 1 = mapAlgHom b := by
  apply MvPolynomial.algHom_ext'
  · ext1 r
    simp
  · intro v
    simp [chiU_one]

/-- A torus action on the coefficient algebra lifts to the ordered
quotient whenever simultaneous scaling preserves its equations. The maps
are complex-algebra automorphisms, semilinear over the base action. -/
def orderedFamilyQuotientTorus (ι : Type*) (b : (TBasis → ℂˣ) →* (R →ₐ[ℂ] R))
    (I : Ideal (MvPolynomial (ι × Fin 2) R))
    (hI : ∀ τ, I ≤ I.comap (orderedFamilyScale ι (b τ) τ)) :
    (TBasis → ℂˣ) →* ((MvPolynomial (ι × Fin 2) R ⧸ I) →ₐ[ℂ] (MvPolynomial (ι × Fin 2) R ⧸ I)) where
  toFun τ := Ideal.quotientMapₐ I (orderedFamilyScale ι (b τ) τ) (hI τ)
  map_one' := by
    apply AlgHom.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (orderedFamilyScale ι (b 1) 1 f) = Ideal.Quotient.mk I f
    rw [orderedFamilyScale_one, map_one]
    change Ideal.Quotient.mk I (MvPolynomial.map (RingHom.id R) f) = _
    rw [MvPolynomial.map_id]
  map_mul' τ υ := by
    apply AlgHom.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (orderedFamilyScale ι (b (τ * υ)) (τ * υ) f) =
      Ideal.Quotient.mk I (orderedFamilyScale ι (b τ) τ (orderedFamilyScale ι (b υ) υ f))
    rw [map_mul, ← AlgHom.comp_apply, orderedFamilyScale_comp]
    rfl

/-- An equivariant specialization of the base intertwines the two torus
actions on ordered quotient algebras. This applies to jet truncation and
to evaluation at a fixed point when the equations specialize. -/
theorem orderedFamilyQuotientTorus_specialize (ι : Type*) (b : (TBasis → ℂˣ) →* (R →ₐ[ℂ] R))
    (c : (TBasis → ℂˣ) →* (S →ₐ[ℂ] S)) (s : R →ₐ[ℂ] S) (τ : TBasis → ℂˣ)
    (hs : s.comp (b τ) = (c τ).comp s)
    (I : Ideal (MvPolynomial (ι × Fin 2) R)) (J : Ideal (MvPolynomial (ι × Fin 2) S))
    (hI : ∀ υ, I ≤ I.comap (orderedFamilyScale ι (b υ) υ))
    (hJ : ∀ υ, J ≤ J.comap (orderedFamilyScale ι (c υ) υ))
    (hIJ : I ≤ J.comap (mapAlgHom (σ := ι × Fin 2) s)) :
    let q := Ideal.quotientMapₐ J (mapAlgHom s) hIJ
    q.comp (orderedFamilyQuotientTorus ι b I hI τ) = (orderedFamilyQuotientTorus ι c J hJ τ).comp q := by
  intro q
  apply AlgHom.ext
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk J ((mapAlgHom s) (orderedFamilyScale ι (b τ) τ f)) =
    Ideal.Quotient.mk J (orderedFamilyScale ι (c τ) τ ((mapAlgHom s) f))
  rw [← orderedFamilyScale_one ι s, ← AlgHom.comp_apply, orderedFamilyScale_comp, one_mul,
    ← AlgHom.comp_apply, orderedFamilyScale_comp, mul_one, hs]

/-- On the ordered quotient, multiplication by a base scalar transforms
by the action of the same torus element on that scalar. This is the
semilinearity needed for conjugation on the relative coefficient Hom. -/
theorem orderedFamilyQuotientTorus_smul (ι : Type*) (b : (TBasis → ℂˣ) →* (R →ₐ[ℂ] R))
    (I : Ideal (MvPolynomial (ι × Fin 2) R)) (hI : ∀ τ, I ≤ I.comap (orderedFamilyScale ι (b τ) τ))
    (τ : TBasis → ℂˣ) (r : R) (x : MvPolynomial (ι × Fin 2) R ⧸ I) :
    orderedFamilyQuotientTorus ι b I hI τ (r • x) =
      b τ r • orderedFamilyQuotientTorus ι b I hI τ x := by
  rw [Algebra.smul_def r x, map_mul, Algebra.smul_def (b τ r) (orderedFamilyQuotientTorus ι b I hI τ x)]
  congr 1
  change Ideal.Quotient.mk I (orderedFamilyScale ι (b τ) τ (C r)) = _
  rw [orderedFamilyScale_C]
  rfl

/-- The relative multiplication trace of an ordered quotient transforms
by the geometric base action. This gives the trace identity used by the
augmentation over nonreduced jets as well as over a complex fibre. -/
theorem orderedFamilyQuotientTorus_trace (ι : Type*) (b : (TBasis → ℂˣ) →* (R →ₐ[ℂ] R))
    (I : Ideal (MvPolynomial (ι × Fin 2) R)) (hI : ∀ τ, I ≤ I.comap (orderedFamilyScale ι (b τ) τ))
    (τ : TBasis → ℂˣ) (x : MvPolynomial (ι × Fin 2) R ⧸ I) :
    Algebra.trace R _ (orderedFamilyQuotientTorus ι b I hI τ x) = b τ (Algebra.trace R _ x) := by
  let O := MvPolynomial (ι × Fin 2) R ⧸ I
  let e := (AlgEquiv.algHomUnitsEquiv ℂ R (b.toHomUnits τ)).toRingEquiv
  let a := (AlgEquiv.algHomUnitsEquiv ℂ O ((orderedFamilyQuotientTorus ι b I hI).toHomUnits τ)).toRingEquiv
  have h : (algebraMap R O).comp e.toRingHom = a.toRingHom.comp (algebraMap R O) := by
    apply RingHom.ext
    intro r
    change algebraMap R O (b τ r) = Ideal.Quotient.mk I (orderedFamilyScale ι (b τ) τ (C r))
    rw [orderedFamilyScale_C]
    rfl
  exact (e.symm_apply_eq.mp (Algebra.trace_eq_of_equiv_equiv e a h x).symm)

section CoefficientHom
variable {η : Type*} (b : (TBasis → ℂˣ) →* (R →ₐ[ℂ] R))
variable {I J : Ideal (MvPolynomial (η × Fin 2) R)}
variable (hI : ∀ τ, I ≤ I.comap (orderedFamilyScale η (b τ) τ))
variable (hJ : ∀ τ, J ≤ J.comap (orderedFamilyScale η (b τ) τ))
local notation "M" => MvPolynomial (η × Fin 2) R ⧸ I
local notation "N" => MvPolynomial (η × Fin 2) R ⧸ J
local notation "sM" => orderedFamilyQuotientTorus η b I hI
local notation "sN" => orderedFamilyQuotientTorus η b J hJ

/-- Conjugating a coefficient Hom by the two semilinear ordered actions
yields another linear map over the original base. The inverse action on
the source is essential when the base coordinates themselves move. -/
def orderedFamilyHomScale (τ : TBasis → ℂˣ) (f : M →ₗ[R] N) : M →ₗ[R] N where
  toFun x := sN τ (f (sM τ⁻¹ x))
  map_add' x y := by simp
  map_smul' r x := by
    rw [orderedFamilyQuotientTorus_smul, map_smul, orderedFamilyQuotientTorus_smul]
    have hr : b τ (b τ⁻¹ r) = r := by
      change (b τ * b τ⁻¹) r = r
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hr]
    rfl

/-- Evaluating the conjugated map at a translated source element gives
the translate of its original value. This also holds for a moving base. -/
theorem orderedFamilyHomScale_apply_torus (τ : TBasis → ℂˣ) (f : M →ₗ[R] N) (x : M) :
    orderedFamilyHomScale b hI hJ τ f (sM τ x) = sN τ (f x) := by
  change sN τ (f ((sM τ⁻¹ * sM τ) x)) = _
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

/-- Multiplication by a labelled coordinate on an ordered quotient has
its plane character, including when the base is a nonreduced jet. -/
theorem orderedFamilyQuotientTorus_X_smul (τ : TBasis → ℂˣ) (i : η × Fin 2) (x : M) :
    sM τ ((X i : MvPolynomial _ R) • x) =
      algebraMap ℂ R (chiU (orderedPlaneWeight i) τ : ℂ) • ((X i : MvPolynomial _ R) • sM τ x) := by
  change sM τ (Ideal.Quotient.mk I (X i) * x) = _
  rw [map_mul]
  change Ideal.Quotient.mk I (orderedFamilyScale η (b τ) τ (X i)) * sM τ x = _
  rw [orderedFamilyScale_X, IsScalarTower.algebraMap_smul R (chiU (orderedPlaneWeight i) τ : ℂ)]
  change (Ideal.Quotient.mkₐ ℂ I) ((chiU (orderedPlaneWeight i) τ : ℂ) • X i) * sM τ x =
    (chiU (orderedPlaneWeight i) τ : ℂ) • (Ideal.Quotient.mk I (X i) * sM τ x)
  rw [map_smul, smul_mul_assoc]
  rfl

/-- The coordinate commutator in the first relative Koszul differential
transforms by the coordinate character under conjugation. This supplies
the compatibility with the differential on each basis direction before
taking block invariants. -/
theorem orderedFamilyHomScale_coordinate (τ : TBasis → ℂˣ) (f : M →ₗ[R] N) (i : η × Fin 2) :
    orderedFamilyHomScale b hI hJ τ (coordinateKoszulD₀ M N f i) =
      algebraMap ℂ R (chiU (orderedPlaneWeight i) τ : ℂ) •
        coordinateKoszulD₀ M N (orderedFamilyHomScale b hI hJ τ f) i := by
  let e := AlgEquiv.algHomUnitsEquiv ℂ M ((sM).toHomUnits τ)
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  let F := orderedFamilyHomScale b hI hJ τ f
  let c := algebraMap ℂ R (chiU (orderedPlaneWeight i) τ : ℂ)
  change orderedFamilyHomScale b hI hJ τ _ (sM τ x) =
    c • ((X i : MvPolynomial _ R) • F (sM τ x) - F ((X i : MvPolynomial _ R) • sM τ x))
  rw [orderedFamilyHomScale_apply_torus]
  change sN τ ((X i : MvPolynomial _ R) • f x - f ((X i : MvPolynomial _ R) • x)) = _
  have hF (w : M) : F (sM τ w) = sN τ (f w) := orderedFamilyHomScale_apply_torus b hI hJ τ f w
  rw [map_sub, orderedFamilyQuotientTorus_X_smul b hJ, smul_sub, hF, ← F.map_smul,
    ← orderedFamilyQuotientTorus_X_smul b hI τ i x, hF]

end CoefficientHom

/-- Over an affine equivariant base, the trace-at-one functional defining
the augmentation intertwines conjugation of the relative coefficient Hom
with the base action. Its rank normalization introduces no extra character,
including over a nonreduced jet. -/
theorem orderedFamilyTraceAtOne_equivariant {μ ν lam : YoungDiagram} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    (b : (TBasis → ℂˣ) →* (R →ₐ[ℂ] R)) (τ : TBasis → ℂˣ) (d : ℕ) :
    let I := orderedSpectrumFibreIdeal lam (ι ⊕ κ) p
    let J := orderedSpectrumFibreProductIdeal ι κ p₁ p₂
    ∀ (hI : ∀ υ, I ≤ I.comap (orderedFamilyScale (ι ⊕ κ) (b υ) υ))
      (hJ : ∀ υ, J ≤ J.comap (orderedFamilyScale (ι ⊕ κ) (b υ) υ)) (f),
      orderedFamilyTraceAtOne (ι := ι) (κ := κ) p p₁ p₂ d (orderedFamilyHomScale b hI hJ τ f) =
        b τ (orderedFamilyTraceAtOne (ι := ι) (κ := κ) p p₁ p₂ d f) := by
  intro I J hI hJ f
  let O := MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ J
  change algebraMap ℂ R (d : ℂ)⁻¹ * Algebra.trace R O
    (orderedFamilyQuotientTorus _ b J hJ τ (f (orderedFamilyQuotientTorus _ b I hI τ⁻¹ 1))) =
    b τ (algebraMap ℂ R (d : ℂ)⁻¹ * Algebra.trace R O (f 1))
  rw [map_one, orderedFamilyQuotientTorus_trace, map_mul, AlgHom.commutes]

end Isospectral
end
end UnionCorr
