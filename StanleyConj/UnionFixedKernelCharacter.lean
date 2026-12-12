import StanleyConj.UnionFixedFibreAction
import StanleyConj.UnionKernelEulerTrace

/-!
# Torus characters of the fixed union kernel

We dualize the action on invariant cochains to obtain chain maps on the
actual fixed-point complex of Appendix F. The normalized trace at one is
torus invariant. In particular the canonical generator on the containment
locus has weight zero, including at collisions.
-/

open CategoryTheory MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (μ ν lam : YoungDiagram)
local notation "p" => monomialChartPoint lam
local notation "p₁" => monomialChartPoint μ
local notation "p₂" => monomialChartPoint ν
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
local notation "ρ" => fixedInvariantCochainTorus (ι := ι) (κ := κ) μ ν lam

/-- Degreewise representations commuting with the differentials act on a
complex by chain maps. The endomorphism product is composition in the
same order as composition of the linear actions. -/
private def chainActionOfDegreeActions {G : Type*} [Group G] (K : ChainComplex (ModuleCat ℂ) ℕ)
    (r : ∀ n, Representation ℂ G (K.X n))
    (h : ∀ (t : G) (j : ℕ), ModuleCat.ofHom (r (j+1) t) ≫ K.d (j+1) j =
      K.d (j+1) j ≫ ModuleCat.ofHom (r j t)) : G →* End K where
  toFun t := {
    f := fun n => ModuleCat.ofHom (r n t)
    comm' := fun _ j hij => by obtain rfl : j+1 = _ := hij; exact h t j }
  map_one' := by
    apply HomologicalComplex.hom_ext
    intro n
    exact congrArg ModuleCat.ofHom ((r n).map_one)
  map_mul' t u := by
    apply HomologicalComplex.hom_ext
    intro n
    exact congrArg ModuleCat.ofHom ((r n).map_mul t u)

/-- The contragredient of the torus action on invariant cochains acts on
the fixed dual complex by chain maps. Thus the action descends to homology
in every degree, including at a collision. -/
def fixedDualKernelTorus : PlaneTorus →* End L :=
  chainActionOfDegreeActions L (fun n => (ρ n).dual) fun t j => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ℓ
    apply LinearMap.ext
    intro a
    let l : Module.Dual ℂ (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ (j+1)) := ℓ
    simp only [orderedFibreDualKoszulComplex, dualModuleCochainComplex, ChainComplex.of_d,
      orderedFibreInvariantKoszulComplex, CochainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.comp_apply]
    exact congrArg l (fixedInvariantCochainTorus_differential μ ν lam t⁻¹ j a)

/-- The two-dimensional plane torus representation on the homology of the
fixed dual kernel. On regular principal free opens this is the fixed complex
that computes the Tor groups in `unionLeftDerivedBaseChangeIso`. -/
def fixedDualHomologyTorus (n : ℕ) : Representation ℂ PlaneTorus ((L).homology n) :=
  (ModuleCat.endRingEquiv _).toMonoidHom.comp
    (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.down ℕ) n).mapEnd L).comp
      (fixedDualKernelTorus (ι := ι) (κ := κ) μ ν lam))

/-- For a split inclusion, the trace of an operator on the summand equals
the ambient trace after projection to that summand and inclusion back. -/
private theorem trace_on_summand {V H : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (i : H →ₗ[ℂ] V) (r : V →ₗ[ℂ] H) (h : Function.LeftInverse r i) (T : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H T = LinearMap.trace ℂ V (i.comp (T.comp r)) := by
  have hi : (T.comp r).comp i = T := LinearMap.ext fun x => congrArg T (h x)
  exact ((congrArg (LinearMap.trace ℂ H) hi).symm).trans (LinearMap.trace_comp_comm' i (T.comp r))

set_option maxHeartbeats 600000 in
open Classical in
/-- In each degree, the trace on the dual kernel term is a block average
of ordinary traces on alternating cochains. The inverse torus parameter
comes from duality and the normalization is the order of the block group.
This formula computes the summands of the equivariant Euler characteristic. -/
theorem fixedDualTerm_trace_eq_block_average (n : ℕ) (t : PlaneTorus) :
    LinearMap.trace ℂ _ ((ρ n).dual t) =
      (Fintype.card (Equiv.Perm ι × Equiv.Perm κ) : ℂ)⁻¹ *
        ∑ g : Equiv.Perm ι × Equiv.Perm κ, LinearMap.trace ℂ _
          ((fixedOrderedCochainTorus (ι := ι) (κ := κ) μ ν lam n t⁻¹).comp
            (orderedCochainRepresentation p p₁ p₂ n g)) := by
  classical
  let G := Equiv.Perm ι × Equiv.Perm κ
  let E := (((ι ⊕ κ) × Fin 2) →₀ ℂ) [⋀^Fin n]→ₗ[ℂ]
    ((MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p) →ₗ[ℂ]
      (MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂))
  let A := orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n
  let r := orderedCochainAverage (ι := ι) (κ := κ) p p₁ p₂ n
  let T := fixedOrderedCochainTorus (ι := ι) (κ := κ) μ ν lam n t⁻¹
  let c : ℂ := (Fintype.card G : ℂ)⁻¹
  let B := orderedCochainRepresentation (ι := ι) (κ := κ) p p₁ p₂ n
  let := finite_orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n
  let := orderedSpectrumFibre_finite (ι := ι ⊕ κ) p
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let := finite_coordinateForms (R := ℂ) (σ := (ι ⊕ κ) × Fin 2)
    (E := (MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p) →ₗ[ℂ]
      (MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)) n
  have havg : A.subtype.comp ((ρ n t⁻¹).comp r) = c • ∑ g : G, T.comp (B g) := by
    apply LinearMap.ext
    intro a
    change T ((c • ∑ g : G, B g) a) = _
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
  rw [Representation.dual_apply, LinearMap.trace_transpose']
  have hl : Function.LeftInverse r A.subtype :=
    orderedCochainAverage_leftInverse (ι := ι) (κ := κ) p p₁ p₂ n
  let ii : ↥A →ₗ[ℂ] E := A.subtype
  let rr : E →ₗ[ℂ] ↥A := r
  let op : ↥A →ₗ[ℂ] ↥A := ρ n t⁻¹
  have hs := trace_on_summand (H := ↥A) (V := E) ii rr hl op
  refine hs.trans ?_
  rw [havg, map_smul, map_sum]
  rfl

/-- The fixed dual complex and its homology have the same alternating
torus trace. Each label contributes two Koszul directions, so the term
above twice the number of labels vanishes. The block average and the
finite-jet calculation use this same truncation of Hopf's trace formula. -/
theorem fixedDualHomology_eulerTrace_eq_terms (t : PlaneTorus) :
    let m := 2 * (Fintype.card ι + Fintype.card κ)
    ∑ n ∈ Finset.range (m+1), (-1 : ℂ)^n * LinearMap.trace ℂ _
        (fixedDualHomologyTorus (ι := ι) (κ := κ) μ ν lam n t) =
      ∑ n ∈ Finset.range (m+1), (-1 : ℂ)^n * LinearMap.trace ℂ _
        ((fixedDualKernelTorus (ι := ι) (κ := κ) μ ν lam t).f n).hom := by
  intro m
  let F := fixedDualKernelTorus (ι := ι) (κ := κ) μ ν lam t
  have hf (n : ℕ) : Module.Finite ℂ ((L).X n) := by
    let := finite_orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n
    change Module.Finite ℂ (Module.Dual ℂ (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n))
    infer_instance
  have htop : Limits.IsZero ((L).X (m+1)) :=
    isZero_orderedDualKoszulTerm_above_dimension p p₁ p₂ _ (Nat.lt_succ_self _)
  exact (alternating_trace_eq_homology L F hf m htop).symm

open Classical in
/-- The alternating torus character of the fixed-point homology equals the
finite block average of traces on the full ordered cochains. The sum stops
at twice the total number of labels. This is the fixed-complex character
needed before comparison with the tangent cone and Macdonald coefficients. -/
theorem fixedDualHomology_eulerTrace_eq_block_average (t : PlaneTorus) :
    let m := 2 * (Fintype.card ι + Fintype.card κ)
    ∑ n ∈ Finset.range (m+1), (-1 : ℂ)^n * LinearMap.trace ℂ _
        (fixedDualHomologyTorus (ι := ι) (κ := κ) μ ν lam n t) =
      ∑ n ∈ Finset.range (m+1), (-1 : ℂ)^n *
        ((Fintype.card (Equiv.Perm ι × Equiv.Perm κ) : ℂ)⁻¹ *
          ∑ g : Equiv.Perm ι × Equiv.Perm κ, LinearMap.trace ℂ _
            ((fixedOrderedCochainTorus (ι := ι) (κ := κ) μ ν lam n t⁻¹).comp
              (orderedCochainRepresentation p p₁ p₂ n g))) := by
  intro m
  refine (fixedDualHomology_eulerTrace_eq_terms (ι := ι) (κ := κ) μ ν lam t).trans ?_
  apply Finset.sum_congr rfl
  intro n _
  exact congrArg ((-1 : ℂ)^n * ·) (fixedDualTerm_trace_eq_block_average (ι := ι) (κ := κ) μ ν lam n t)

/-- The torus preserves the algebra multiplication trace on a homogeneous
ordered quotient because it acts by algebra automorphisms. -/
private theorem orderedQuotientTorus_trace {η : Type*} (I : Ideal (MvPolynomial (η × Fin 2) ℂ))
    (hI : Geo.IsHomogeneousIdeal orderedPlaneWeight I) (t : PlaneTorus) (x : MvPolynomial (η × Fin 2) ℂ ⧸ I) :
    Algebra.trace ℂ _ (orderedQuotientTorus I hI t x) = Algebra.trace ℂ _ x := by
  exact Algebra.trace_eq_of_algEquiv (orderedQuotientTorusEquiv I hI t) x

/-- Acting on a dual zero-cochain preserves the normalized trace at one.
There is no character twist in the trace trivialization. -/
theorem fixedDualKernelTorus_trace (t : PlaneTorus) :
    (ρ 0).dual t
      (orderedFibreTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂) =
      orderedFibreTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂ := by
  let U := orderedQuotientTorus _ (orderedSpectrumFibreIdeal_homogeneous lam (ι ⊕ κ))
  let W := orderedQuotientTorus _ (orderedSpectrumFibreProductIdeal_homogeneous μ ν ι κ)
  apply LinearMap.ext
  intro a
  change _ * Algebra.trace ℂ _ (W t⁻¹ (a.val _ (U t⁻¹⁻¹ 1))) = _ * Algebra.trace ℂ _ (a.val 0 1)
  have h1 : U t⁻¹⁻¹ 1 = 1 := by
    change Ideal.Quotient.mk _ (orderedPlaneScale t⁻¹⁻¹ 1) = 1
    rw [map_one, map_one]
  rw [h1, orderedQuotientTorus_trace]
  congr 2

/-- The zeroth homology class of normalized trace has weight zero. With
matching label counts it spans on the containment locus, so a collision
introduces no extra character on this generator. -/
theorem fixedDualHomologyTorus_trace (t : PlaneTorus) :
    let π := (L).pOpcycles 0 ≫ (L).isoHomologyι₀.inv
    let ℓ := orderedFibreTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂
    fixedDualHomologyTorus (ι := ι) (κ := κ) μ ν lam 0 t (π ℓ) = π ℓ := by
  intro π ℓ
  let F := fixedDualKernelTorus (ι := ι) (κ := κ) μ ν lam t
  have he : π ≫ HomologicalComplex.homologyMap F 0 = F.f 0 ≫ π := by
    dsimp only [π]
    rw [Category.assoc, ChainComplex.isoHomologyι₀_inv_naturality, HomologicalComplex.p_opcyclesMap_assoc]
  exact (congrArg (fun f : (L).X 0 ⟶ (L).homology 0 => f ℓ) he).trans
    (congrArg (fun z => π z) (fixedDualKernelTorus_trace μ ν lam t))

end
end UnionCorr.Isospectral
