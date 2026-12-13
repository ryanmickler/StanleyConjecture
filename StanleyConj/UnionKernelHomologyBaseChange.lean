import StanleyConj.UnionBlockCochains
import StanleyConj.UnionKernelAcyclicity

/-!
# Base change, normalized trace and the support of zeroth kernel homology

Both ordered coefficient algebras are finite on every chart. On an open where they
are free, all dual Koszul terms and boundaries specialize. Zeroth homology is a
cokernel, so its specialization only involves degrees zero and one. Tensor right
exactness identifies its residue fibre, including the normalized trace class, with
the closed-point calculation of Appendix F.1. The geometric source of the free opens
for the prescribed label counts is [Haiman, Theorem 6](https://arxiv.org/pdf/math/0010246v2#page=57).

On a finite-type free chart the trace class generates zeroth homology. Its
annihilator commutes with arbitrary base change, and the functions vanishing at
all complex containment points form its radical. Positive homology is treated
separately by a local acyclicity criterion under depth and finite-length hypotheses.
-/

open CategoryTheory MvPolynomial TensorProduct
open scoped TensorProduct

namespace UnionCorr.Isospectral
noncomputable section

variable {μ ν lam : YoungDiagram} {ι κ R S : Type*} [Fintype ι] [Fintype κ]
variable [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)]
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]

local notation "pₛ" => AlgHom.comp (IsScalarTower.toAlgHom ℂ R S) p
local notation "q₁" => AlgHom.comp (IsScalarTower.toAlgHom ℂ R S) p₁
local notation "q₂" => AlgHom.comp (IsScalarTower.toAlgHom ℂ R S) p₂
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
local notation "Lₛ" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) pₛ q₁ q₂

/-- On a free chart, the cokernel of the first dual boundary specializes to the
cokernel of the specialized boundary. No flatness is needed for the change of base. -/
private def orderedDualCokernelBaseChange :
    S ⊗[R] (((L).X 0) ⧸ ((L).d 1 0).hom.range) ≃ₗ[S] (((Lₛ).X 0) ⧸ ((Lₛ).d 1 0).hom.range) :=
  (isBaseChange_specializeCokernel (orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂ 0).dualMap
    (orderedFibreInvariantDifferential (ι := ι) (κ := κ) pₛ q₁ q₂ 0).dualMap
    (orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 1)
    (orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 0)
    (orderedDualCochainSpecialize_boundary (ι := ι) (κ := κ) (S := S) p p₁ p₂ 0)
    (isBaseChange_orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 1)
    (isBaseChange_orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 0)).equiv

/-- Tensoring zeroth homology of the affine dual Koszul complex gives zeroth homology
of the specialized complex whenever the two coefficient algebras are free on the
source chart. This includes restriction to a closed point where the inputs collide. -/
def orderedDualH0BaseChange : S ⊗[R] (L).homology 0 ≃ₗ[S] (Lₛ).homology 0 :=
  ((homologyZeroEquivQuotient L).baseChange R S _ _).trans
    ((orderedDualCokernelBaseChange (ι := ι) (κ := κ) (S := S) p p₁ p₂).trans
      (homologyZeroEquivQuotient Lₛ).symm)

/-- On the class of a zero-cochain the homology comparison specializes its
representative and then projects to homology. This fixes the map on generators. -/
theorem orderedDualH0BaseChange_projection
    (ℓ : Module.Dual R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0)) :
    orderedDualH0BaseChange (ι := ι) (κ := κ) (S := S) p p₁ p₂
        (1 ⊗ₜ[R] ((L).pOpcycles 0 ≫ (L).isoHomologyι₀.inv) ℓ) =
      ((Lₛ).pOpcycles 0 ≫ (Lₛ).isoHomologyι₀.inv)
        (orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 0 ℓ) := by
  apply (homologyZeroEquivQuotient Lₛ).injective
  simp only [orderedDualH0BaseChange, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.baseChange_tmul]
  refine Eq.trans ?_ (homologyZeroEquivQuotient_projection Lₛ
    (orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 0 ℓ)).symm
  rw [homologyZeroEquivQuotient_projection L ℓ]
  exact specializeCokernel_equiv_mk
    (orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂ 0).dualMap
    (orderedFibreInvariantDifferential (ι := ι) (κ := κ) pₛ q₁ q₂ 0).dualMap
    (orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 1)
    (orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 0)
    (orderedDualCochainSpecialize_boundary (ι := ι) (κ := κ) (S := S) p p₁ p₂ 0)
    (isBaseChange_orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 1)
    (isBaseChange_orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := S) p p₁ p₂ 0) ℓ

/-- The homology comparison carries the unit tensor of the rank-normalized trace
class to the trace class on the new base. In particular its normalization is
preserved by restriction to an incidence point. -/
theorem orderedDualH0BaseChange_trace (d : ℕ) :
    orderedDualH0BaseChange (ι := ι) (κ := κ) (S := S) p p₁ p₂
        (1 ⊗ₜ[R] orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ d) =
      orderedFamilyTraceClass (ι := ι) (κ := κ) pₛ q₁ q₂ d := by
  unfold orderedFamilyTraceClass
  rw [orderedDualH0BaseChange_projection, orderedDualCochainSpecialize_trace]

section ComplexPoint

variable [Algebra R ℂ] [IsScalarTower ℂ R ℂ]
local notation "u" => IsScalarTower.toAlgHom ℂ R ℂ
local notation "pc" => AlgHom.comp u p
local notation "ac" => AlgHom.comp u p₁
local notation "bc" => AlgHom.comp u p₂
local notation "B" => (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)
local notation "C" => (OrderedBlockPlane ι κ ⧸ orderedSpectrumFibreProductIdeal ι κ ac bc)

open scoped Classical in
/-- At a complex point the fibre of relative zeroth homology has dimension one
on containment and zero elsewhere, with one input label per box. The assertion
uses freeness on the source chart and applies to shared support in the fibre. -/
theorem finrank_orderedDualH0_tensor_complex
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    Module.finrank ℂ (ℂ ⊗[R] (L).homology 0) =
      if orderedSpectrumFibreIdeal lam (ι ⊕ κ) pc ≤ orderedSpectrumFibreProductIdeal ι κ ac bc
        then 1 else 0 :=
  (orderedDualH0BaseChange (ι := ι) (κ := κ) (S := ℂ) p p₁ p₂).finrank_eq.trans
    (finrank_orderedFibreDualH0 pc ac bc hι hκ)

/-- At a complex point the residue image of the relative trace generates the fibre
of zeroth homology. On containment this is the normalized trace generator. Outside
containment zeroth homology vanishes. Neither case requires disjoint input support. -/
theorem orderedTraceClass_spans_tensor_complex [Nontrivial R]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    ∀ z : ℂ ⊗[R] (L).homology 0, ∃ c : ℂ, c • ((1 : ℂ) ⊗ₜ[R]
      orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R B)) = z := by
  classical
  let e := orderedDualH0BaseChange (ι := ι) (κ := κ) (S := ℂ) p p₁ p₂
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let b := Module.finBasis R B
  let h := isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ u)
  have hd : Module.finrank ℂ C = Module.finrank R B :=
    (Module.finrank_eq_card_basis (h.basis b)).trans (Module.finrank_eq_card_basis b).symm
  intro z
  by_cases hi : orderedSpectrumFibreIdeal lam (ι ⊕ κ) pc ≤ orderedSpectrumFibreProductIdeal ι κ ac bc
  · obtain ⟨c, hc⟩ := orderedFibreDualH0_trace_spans pc ac bc hι hκ hi (e z)
    refine ⟨c, e.injective ?_⟩
    rw [map_smul, orderedDualH0BaseChange_trace, ← hd]
    exact hc
  · let := finite_orderedFamilyDualH0 (ι := ι) (κ := κ) pc ac bc
    have hz : Module.finrank ℂ ((orderedFibreDualKoszulComplex (ι := ι) (κ := κ) pc ac bc).homology 0) = 0 := by
      simpa only [if_neg hi] using finrank_orderedFibreDualH0 pc ac bc hι hκ
    refine ⟨0, e.injective ?_⟩
    rw [zero_smul, map_zero, (finrank_zero_iff_forall_zero.mp hz) (e z)]

/-- A spanning class after extension to a field quotient spans after reduction
modulo the maximal ideal of a local ring. The field quotient identifies the
maximal ideal as its kernel. Tensoring its factorization of the residue map
then transports the spanning identity on pure tensors. -/
private theorem spans_residue_of_spans_field {T K H : Type*} [CommRing T] [IsLocalRing T]
    [Field K] [Algebra T K] [AddCommGroup H] [Module T H] (hs : Function.Surjective (algebraMap T K))
    (t : H) (ht : ∀ z : K ⊗[T] H, ∃ c : K, c • ((1 : K) ⊗ₜ[T] t) = z) :
    Submodule.span (IsLocalRing.ResidueField T) {((1 : IsLocalRing.ResidueField T) ⊗ₜ[T] t)} = ⊤ := by
  let k := IsLocalRing.ResidueField T
  let a := Algebra.ofId T K
  let b := Algebra.ofId T k
  have hk : RingHom.ker a.toRingHom ≤ RingHom.ker b.toRingHom := by
    change RingHom.ker (algebraMap T K) ≤ RingHom.ker (IsLocalRing.residue T)
    rw [IsLocalRing.ker_residue, IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hs)]
  let l := AlgHom.liftOfSurjective a hs b hk
  let D := TensorProduct.map l.toLinearMap (LinearMap.id : H →ₗ[T] H)
  apply (Submodule.span_singleton_eq_top_iff k _).mpr
  intro z
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective T H k Ideal.Quotient.mk_surjective z
  obtain ⟨c, hc⟩ := ht ((1 : K) ⊗ₜ[T] x)
  have hc' : c ⊗ₜ[T] t = (1 : K) ⊗ₜ[T] x := by simpa [TensorProduct.smul_tmul'] using hc
  refine ⟨l c, ?_⟩
  have he := congrArg D hc'
  simpa [D, TensorProduct.smul_tmul'] using he

/-- At every rational closed point of a Noetherian local chart on which the ordered
algebras are free, normalized trace generates the entire zeroth dual homology module.
Containment is tested on the fibre; no containment hypothesis on the ambient local
family is needed. This yields the cyclicity step for the affine model in Appendix F.1. -/
theorem orderedTraceClass_generates_at_local_complex_point [IsLocalRing R] [IsNoetherianRing R]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    ∀ z : (L).homology 0, ∃ c : R, c • orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂
      (Module.finrank R B) = z := by
  apply orderedFamilyTraceClass_spans_of_residue
  apply spans_residue_of_spans_field (K := ℂ)
  · intro c
    exact ⟨algebraMap ℂ R c, by rw [← IsScalarTower.algebraMap_apply]; rfl⟩
  · exact orderedTraceClass_spans_tensor_complex p p₁ p₂ hι hκ

/-- At a rational closed point on a free chart, the local zeroth homology module is
zero exactly when the product fibre fails to lie in the output fibre. The
zero-dimensional fibre gives local vanishing by Nakayama, even at collisions. -/
theorem orderedDualH0_subsingleton_iff_not_containment [IsLocalRing R] [IsNoetherianRing R]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    Subsingleton ((L).homology 0) ↔
      ¬ orderedSpectrumFibreIdeal lam (ι ⊕ κ) pc ≤ orderedSpectrumFibreProductIdeal ι κ ac bc := by
  classical
  let H := (L).homology 0
  let k := IsLocalRing.ResidueField R
  let := finite_orderedFamilyDualH0 (ι := ι) (κ := κ) p p₁ p₂
  have hd := finrank_orderedDualH0_tensor_complex p p₁ p₂ hι hκ
  constructor
  · intro h hi
    let := h
    simp only [if_pos hi, Module.finrank_zero_of_subsingleton, zero_ne_one] at hd
  · intro hi
    have hz : Module.finrank ℂ (ℂ ⊗[R] H) = 0 := by simpa only [if_neg hi] using hd
    let : Module.IsTorsionFree ℂ (ℂ ⊗[R] H) := DivisionSemiring.to_moduleIsTorsionFree
    let : Subsingleton (ℂ ⊗[R] H) := Module.finrank_zero_iff.mp hz
    have hs : Function.Surjective (algebraMap R ℂ) := fun c =>
      ⟨algebraMap ℂ R c, by rw [← IsScalarTower.algebraMap_apply]; rfl⟩
    have ht := spans_residue_of_spans_field hs (0 : H) (fun z => ⟨0, Subsingleton.elim _ z⟩)
    apply (IsLocalRing.subsingleton_tensorProduct (R := R) (M := H)).mp
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨c, hc⟩ := (Submodule.span_singleton_eq_top_iff k _).mp ht z
    simpa using hc.symm

/-- A chosen generator identifies a module with the quotient by its annihilator.
The isomorphism takes the residue class of one to that generator. -/
private def cyclicQuotientEquiv {T H : Type*} [CommRing T] [AddCommGroup H] [Module T H]
    (t : H) (hs : ∀ x : H, ∃ r : T, r • t = x) : (T ⧸ Module.annihilator T H) ≃ₗ[T] H := by
  let v := LinearMap.toSpanSingleton T H t
  have h : Module.annihilator T H = v.ker := by
    rw [← Submodule.annihilator_top, ← (Submodule.span_singleton_eq_top_iff T t).mpr hs]
    exact Submodule.annihilator_span_singleton t
  exact (Submodule.quotEquivOfEq _ _ h).trans (v.quotKerEquivOfSurjective hs)

/-- Locally at a rational closed point of the free charts, zeroth homology is the
quotient of the ambient ring by its annihilator. The isomorphism takes the class
of one to normalized trace. Identifying this ideal with the reduced union ideal
is the remaining scheme-theoretic support question. -/
def orderedDualH0QuotientEquiv [IsLocalRing R] [IsNoetherianRing R]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    (R ⧸ Module.annihilator R ((L).homology 0)) ≃ₗ[R] (L).homology 0 :=
  cyclicQuotientEquiv _ (orderedTraceClass_generates_at_local_complex_point p p₁ p₂ hι hκ)

/-- Under the local quotient presentation the residue class of a scalar acts
on the normalized trace by that scalar. In particular the quotient generator
has the normalization already computed on containment fibres. -/
theorem orderedDualH0QuotientEquiv_mk [IsLocalRing R] [IsNoetherianRing R]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) (r : R) :
    orderedDualH0QuotientEquiv p p₁ p₂ hι hκ (Ideal.Quotient.mk _ r) =
      r • orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R B) := rfl

end ComplexPoint

section Affine

/-- The weak Nullstellensatz identifies the residue algebra at each maximal ideal
of a finite-type complex algebra with the ground field. -/
def complexResidueEquiv {T : Type*} [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T]
    (I : Ideal T) [I.IsMaximal] : (T ⧸ I) ≃ₐ[ℂ] ℂ :=
  closedPointResidueEquiv ℂ I

/-- A section of a finite module on a finite-type complex affine scheme generates
the module if its image spans every complex fibre. A proper span would survive
in a simple quotient, whose residue field is complex by the weak Nullstellensatz.
See the [Stacks Project, Theorem 10.34.1](https://stacks.math.columbia.edu/tag/00FV). -/
theorem spans_of_spans_complex_fibres {T H : Type*} [CommRing T] [Algebra ℂ T]
    [Algebra.FiniteType ℂ T] [AddCommGroup H] [Module T H] [Module.Finite T H] (t : H)
    (ht : ∀ (z : T →ₐ[ℂ] ℂ), letI := z.toRingHom.toAlgebra
      ∀ v : ℂ ⊗[T] H, ∃ c : ℂ, c • ((1 : ℂ) ⊗ₜ[T] t) = v) :
    ∀ x : H, ∃ c : T, c • t = x := by
  classical
  apply (Submodule.span_singleton_eq_top_iff T t).mp
  by_contra h
  obtain ⟨U, hU, htU⟩ := (eq_top_or_exists_le_coatom (Submodule.span T {t})).resolve_left h
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hU)
  let s := complexResidueEquiv I
  let z := s.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)
  let : Algebra T ℂ := z.toRingHom.toAlgebra
  let e' : (T ⧸ I) ≃ₐ[T] ℂ := { s.toRingEquiv with commutes' := fun _ => rfl }
  let q := e'.toLinearEquiv.toLinearMap.comp (e.toLinearMap.comp U.mkQ)
  have hs : Function.Surjective q := e'.surjective.comp (e.surjective.comp U.mkQ_surjective)
  have hqt : q t = 0 := by
    have ht0 : U.mkQ t = 0 := (Submodule.Quotient.mk_eq_zero U).mpr (htU (Submodule.mem_span_singleton_self t))
    simp [q, ht0]
  obtain ⟨x, hx⟩ := hs 1
  obtain ⟨c, hc⟩ := ht z ((1 : ℂ) ⊗ₜ[T] x)
  have hc' := congrArg (q.liftBaseChange ℂ) hc
  simp only [map_smul, LinearMap.liftBaseChange_one_tmul, hqt, smul_zero, hx, zero_ne_one] at hc'

variable [Algebra.FiniteType ℂ R]
local notation "B" => (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)

/-- The normalized trace generates zeroth dual homology over an entire finite-type
complex affine chart on which both ordered algebras are free. This follows by
testing all closed fibres and includes charts meeting the collision locus. -/
theorem orderedTraceClass_generates_on_affine
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    ∀ x : (L).homology 0, ∃ r : R, r • orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂
      (Module.finrank R B) = x := by
  let := Algebra.FiniteType.isNoetherianRing ℂ R
  let := finite_orderedFamilyDualH0 (ι := ι) (κ := κ) p p₁ p₂
  apply spans_of_spans_complex_fibres
  intro z
  let : Algebra R ℂ := z.toRingHom.toAlgebra
  let : IsScalarTower ℂ R ℂ := IsScalarTower.of_algebraMap_eq' z.comp_algebraMap.symm
  let : Nontrivial R := z.toRingHom.domain_nontrivial
  exact orderedTraceClass_spans_tensor_complex p p₁ p₂ hι hκ

/-- On a finite-type free chart the affine zeroth homology is the coordinate
module of the closed subscheme defined by its annihilator, with trace as generator.
This presentation also holds over nonreduced affine bases. -/
def orderedDualH0AffineQuotientEquiv
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    (R ⧸ Module.annihilator R ((L).homology 0)) ≃ₗ[R] (L).homology 0 :=
  cyclicQuotientEquiv _ (orderedTraceClass_generates_on_affine p p₁ p₂ hι hκ)

/-- The class of a scalar in the affine quotient presentation acts on normalized
trace by that scalar. This specifies the trivialization on every containment family. -/
theorem orderedDualH0AffineQuotientEquiv_mk
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) (r : R) :
    orderedDualH0AffineQuotientEquiv p p₁ p₂ hι hκ (Ideal.Quotient.mk _ r) =
      r • orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R B) := rfl

/-- On a finite-type free affine family satisfying scheme-theoretic containment
and with positive input rank, normalized trace trivializes degree-zero dual
homology. Evaluation on the canonical restriction map provides its inverse. -/
def orderedDualH0EquivOfContainment [Nontrivial R]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (hd : 0 < Module.finrank R B)
    (hi : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) :
    R ≃ₗ[R] (L).homology 0 :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ _) ⟨
    (orderedFamilyTraceClass_split p p₁ p₂ hd hi).injective,
    orderedTraceClass_generates_on_affine p p₁ p₂ hι hκ⟩

/-- In the containment trivialization a scalar maps to its multiple of trace. -/
theorem orderedDualH0EquivOfContainment_apply [Nontrivial R]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (hd : 0 < Module.finrank R B)
    (hi : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) (r : R) :
    orderedDualH0EquivOfContainment p p₁ p₂ hι hκ hd hi r =
      r • orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R B) := rfl

/-- On a finite-type free chart, formation of the annihilator of affine zeroth
homology commutes with every base change. The normalized trace presents the
module as a cyclic quotient, so tensoring extends its defining ideal. -/
theorem orderedDualH0_annihilator_baseChange
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    Module.annihilator S ((Lₛ).homology 0) = (Module.annihilator R ((L).homology 0)).map (algebraMap R S) := by
  let I := Module.annihilator R ((L).homology 0)
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toLinearEquiv.trans
    (((orderedDualH0AffineQuotientEquiv p p₁ p₂ hι hκ).baseChange R S _ _).trans
      (orderedDualH0BaseChange (ι := ι) (κ := κ) (S := S) p p₁ p₂))
  exact e.annihilator_eq.symm.trans Ideal.annihilator_quotient

/-- A complex point of a finite-type free chart lies in the zero locus of the
zeroth-homology annihilator exactly when its ordered output ideal is contained in
the input product ideal. This tests the support at collisions as well. -/
theorem orderedDualH0_annihilator_le_ker_iff
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (z : R →ₐ[ℂ] ℂ) :
    Module.annihilator R ((L).homology 0) ≤ RingHom.ker z.toRingHom ↔
      orderedSpectrumFibreIdeal lam (ι ⊕ κ) (z.comp p) ≤ orderedSpectrumFibreProductIdeal ι κ (z.comp p₁) (z.comp p₂) := by
  classical
  let : Algebra R ℂ := z.toRingHom.toAlgebra
  let : IsScalarTower ℂ R ℂ := IsScalarTower.of_algebraMap_eq' z.comp_algebraMap.symm
  let H := (orderedFibreDualKoszulComplex (ι := ι) (κ := κ) (z.comp p) (z.comp p₁) (z.comp p₂)).homology 0
  rw [← Ideal.map_eq_bot_iff_le_ker]
  change (Module.annihilator R ((L).homology 0)).map (algebraMap R ℂ) = ⊥ ↔ _
  rw [← orderedDualH0_annihilator_baseChange p p₁ p₂ hι hκ]
  change Module.annihilator ℂ H = ⊥ ↔ _
  have hd := finrank_orderedFibreDualH0 (z.comp p) (z.comp p₁) (z.comp p₂) hι hκ
  let := finite_orderedFamilyDualH0 (ι := ι) (κ := κ) (z.comp p) (z.comp p₁) (z.comp p₂)
  by_cases hi : orderedSpectrumFibreIdeal lam (ι ⊕ κ) (z.comp p) ≤ orderedSpectrumFibreProductIdeal ι κ (z.comp p₁) (z.comp p₂)
  · have hp : 0 < Module.finrank ℂ H := by rw [show Module.finrank ℂ H = 1 from (hd.trans (if_pos hi))]; decide
    let : Nontrivial H := Module.finrank_pos_iff.mp hp
    exact iff_of_true (Module.annihilator_eq_bot.mpr inferInstance) hi
  · have hz : Module.finrank ℂ H = 0 := hd.trans (if_neg hi)
    let : Subsingleton H := Module.finrank_zero_iff.mp hz
    rw [Module.annihilator_eq_top_iff.mpr ‹Subsingleton H›]
    exact iff_of_false top_ne_bot hi

/-- The radical of an ideal in a finite-type complex algebra consists of the
functions vanishing at all its complex points. This is the ideal form of the
[Hilbert Nullstellensatz](https://stacks.math.columbia.edu/tag/00FV). -/
theorem mem_radical_iff_forall_complex_points (I : Ideal R) (r : R) :
    r ∈ I.radical ↔ ∀ z : R →ₐ[ℂ] ℂ, I ≤ RingHom.ker z.toRingHom → z r = 0 := by
  constructor
  · rintro ⟨n, hn⟩ z hi
    have hz := hi hn
    change z (r ^ n) = 0 at hz
    exact (pow_eq_zero_iff'.mp (by simpa only [map_pow] using hz)).1
  · intro h
    let : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℂ)
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    rintro J ⟨hle, hm⟩
    let e := complexResidueEquiv J
    let z := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ J)
    have hk (x : R) : z x = 0 ↔ x ∈ J := by
      change e (Ideal.Quotient.mk J x) = 0 ↔ _
      rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
    apply (hk r).mp
    exact h z (fun x hx => (hk x).mpr (hle hx))

/-- A function belongs to the radical of the zeroth-homology annihilator exactly
when it vanishes at every complex containment point on the free affine chart.
The Nullstellensatz determines the reduced support while allowing nilpotents in
the homology quotient. See the [Stacks Project, Theorem 10.34.1](https://stacks.math.columbia.edu/tag/00FV). -/
theorem mem_radical_orderedDualH0_annihilator_iff
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) (r : R) :
    r ∈ (Module.annihilator R ((L).homology 0)).radical ↔ ∀ z : R →ₐ[ℂ] ℂ,
      orderedSpectrumFibreIdeal lam (ι ⊕ κ) (z.comp p) ≤ orderedSpectrumFibreProductIdeal ι κ (z.comp p₁) (z.comp p₂) →
      z r = 0 := by
  rw [mem_radical_iff_forall_complex_points]
  simp_rw [orderedDualH0_annihilator_le_ker_iff p p₁ p₂ hι hκ]

end Affine

section LocalAcyclicity

open IsLocalRing RingTheory.Sequence

/-- The Peskine–Szpiro acyclicity criterion for the actual affine dual kernel
complex. Freeness of the coefficient algebras supplies finite flat terms and
the exterior rank gives amplitude `2N`. At a local ring with the indicated
regular sequence and finite-length positive homology, the complex is exact in
positive degrees and its nonzero zeroth homology satisfies the stated depth bound.
See [Peskine–Szpiro, I, Lemma 1.8](https://numdam.org/articles/10.1007/BF02685877/). -/
theorem orderedDualKernel_local_acyclicity {ι κ R : Type} [Fintype ι] [Fintype κ]
    [CommRing R] [Algebra ℂ R] [IsLocalRing R] [IsNoetherianRing R]
    (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)]
    [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]
    (rs : List R) (hm : ∀ r ∈ rs, r ∈ maximalIdeal R) (hr : IsWeaklyRegular R rs)
    (hn : 2 * (Fintype.card ι + Fintype.card κ) ≤ rs.length)
    (hf : ∀ i, 0 < i → IsFiniteLength R ((orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology i)) :
    let K := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
    (∀ i, 0 < i → K.ExactAt i) ∧ (Nontrivial (K.homology 0) →
      ∃ s : List R, s.length = rs.length - 2 * (Fintype.card ι + Fintype.card κ) ∧
        (∀ r ∈ s, r ∈ maximalIdeal R) ∧ IsRegular (K.homology 0) s) := by
  intro K
  apply kernel_acyclicity_of_flat_terms K _ rs hm hr hn
    (isZero_orderedDualKoszulTerm_above_dimension p p₁ p₂) hf
  · exact fun i _ => (orderedDualKoszulTerm_finite_projective (ι := ι) (κ := κ) p p₁ p₂ i).1
  · intro i _
    let : Module.Projective R (K.X i) := (orderedDualKoszulTerm_finite_projective (ι := ι) (κ := κ) p p₁ p₂ i).2
    infer_instance

end LocalAcyclicity

end
end UnionCorr.Isospectral
