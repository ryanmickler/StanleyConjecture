import StanleyConj.UnionKernelHomologyBaseChange

/-!
# The affine kernel and scheme-theoretic containment

On a chart with free ordered coefficient algebras, dualizing twice recovers
the invariant cochains. Consequently a functional on zeroth homology is evaluation
at an equivariant map from the output algebra to the input product. This allows
one to test containment using maps of affine bases, including nilpotent thickenings.
-/

open CategoryTheory MvPolynomial

namespace UnionCorr.Isospectral
noncomputable section

variable {μ ν lam : YoungDiagram} {ι κ R : Type*} [Fintype ι] [Fintype κ]
variable [CommRing R] [Algebra ℂ R]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)

local notation "A" => MvPolynomial ((ι ⊕ κ) × Fin 2) R
local notation "M" => (A ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
local notation "N" => (A ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
local notation "C₀" => orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0
local notation "C₁" => orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 1

/-- On an affine base where the ordered algebras are free, each invariant cochain
module is finite. The Reynolds projection exhibits it as a quotient of the
finite module of all coordinate forms, over an arbitrary complex algebra. -/
theorem finite_orderedInvariantCochains_of_free [Module.Free R M] [Module.Free R N] (n : ℕ) :
    Module.Finite R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) := by
  let := orderedSpectrumFibre_finite (ι := ι ⊕ κ) p
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let := finite_coordinateForms (σ := (ι ⊕ κ) × Fin 2) (R := R) (E := M →ₗ[R] N) n
  exact Module.Finite.of_surjective _ (orderedCochainAverage_leftInverse (ι := ι) (κ := κ) p p₁ p₂ n).surjective

set_option maxHeartbeats 800000 in
/-- On a free chart every functional on zeroth dual homology is evaluation at a
unique equivariant map of the two ordered modules. A functional lifts to the
bidual of the degree-zero term. The boundary relation makes its representing
cochain closed, since the degree-one term is also reflexive. -/
theorem orderedFamilyDualH0Evaluate_bijective [Module.Free R M] [Module.Free R N] :
    Function.Bijective (orderedFamilyDualH0Evaluate (ι := ι) (κ := κ) p p₁ p₂) := by
  let f := orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂ 0
  let e := orderedFibreHomEquivInvariantKernel (ι := ι) (κ := κ) p p₁ p₂
  let q := ((L).pOpcycles 0 ≫ (L).isoHomologyι₀.inv).hom
  let := finite_orderedInvariantCochains_of_free (ι := ι) (κ := κ) p p₁ p₂ 0
  let := finite_orderedInvariantCochains_of_free (ι := ι) (κ := κ) p p₁ p₂ 1
  let := projective_orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0
  let := projective_orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 1
  have he (φ : orderedFibreHom ι κ p p₁ p₂) (a : Module.Dual R C₀) :
      orderedFamilyDualH0Evaluate p p₁ p₂ φ (q a) = a (e φ).val :=
    orderedFamilyDualH0Evaluate_projection p p₁ p₂ φ a
  constructor
  · intro u v huv
    apply e.injective
    apply Subtype.ext
    apply (Module.evalEquiv R C₀).injective
    apply LinearMap.ext
    intro a
    exact (he u a).symm.trans ((LinearMap.congr_fun huv (q a)).trans (he v a))
  · intro ψ
    let ℓ : Module.Dual R (Module.Dual R C₀) := ψ.comp q
    let x := (Module.evalEquiv R C₀).symm ℓ
    have hx (a : Module.Dual R C₀) : a x = ψ (q a) := Module.apply_evalEquiv_symm_apply R C₀ a ℓ
    have hx0 : f x = 0 := by
      apply (Module.evalEquiv R C₁).injective
      rw [map_zero]
      apply LinearMap.ext
      intro b
      change f.dualMap b x = 0
      rw [hx]
      have hq : q (f.dualMap b) = 0 := by
        apply (homologyZeroEquivQuotient L).injective
        rw [map_zero]
        change homologyZeroEquivQuotient L (((L).pOpcycles 0 ≫ (L).isoHomologyι₀.inv) _) = _
        refine (homologyZeroEquivQuotient_projection L (f.dualMap b)).trans ?_
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, rfl⟩
      rw [hq, map_zero]
    let z : f.ker := ⟨x, hx0⟩
    refine ⟨e.symm z, LinearMap.ext fun y => ?_⟩
    have surj : Function.Surjective q :=
      (ModuleCat.epi_iff_surjective ((L).pOpcycles 0 ≫ (L).isoHomologyι₀.inv)).mp inferInstance
    obtain ⟨a, rfl⟩ := surj y
    refine (he (e.symm z) a).trans ?_
    rw [e.apply_symm_apply]
    exact hx a

/-- The coefficient ideal of containment. Its generators are evaluations of all
base-linear functionals on the images of output relations in the input product
algebra. In a free basis these are exactly the coefficients that must vanish
for the product family to lie in the output family. This is the zero-scheme
construction for sections of a vector bundle, as in the
[Stacks Project, §42.44](https://stacks.math.columbia.edu/tag/0FA8). -/
def orderedContainmentIdeal : Ideal R :=
  Ideal.span {r | ∃ f ∈ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p,
    ∃ ℓ : Module.Dual R N, ℓ (Ideal.Quotient.mk _ f) = r}

/-- A vector of a free module specializes to zero precisely when every dual
coordinate specializes to zero. Extending a functional gives the forward
implication. A specialized basis gives the converse for arbitrary test rings. -/
private theorem specialize_eq_zero_iff_dual {T S V W : Type*}
    [CommRing T] [CommRing S] [Algebra T S] [AddCommGroup V] [Module T V]
    [AddCommGroup W] [Module T W] [Module S W] [IsScalarTower T S W]
    [Module.Free T V] {u : V →ₗ[T] W} (h : IsBaseChange S u) (x : V) :
    u x = 0 ↔ ∀ a : Module.Dual T V, algebraMap T S (a x) = 0 := by
  constructor
  · intro hx a
    let f := (Algebra.linearMap T S).comp a
    exact (h.lift_eq f x).symm.trans ((congrArg (h.lift f) hx).trans (map_zero _))
  · intro hx
    let b := Module.Free.chooseBasis T V
    apply (h.basis b).repr.injective
    ext i
    simpa only [Module.Basis.coord_apply, h.basis_repr_comp_apply, map_zero, Finsupp.zero_apply] using hx (b.coord i)

variable {S : Type*} [CommRing S] [Algebra ℂ S]
local notation "I" => orderedSpectrumFibreIdeal lam (ι ⊕ κ) p
local notation "J" => orderedSpectrumFibreProductIdeal ι κ p₁ p₂

/-- For every map of affine complex bases, killing the coefficient ideal is
equivalent to scheme-theoretic containment after base change. The input algebra
is free on the source chart. The test ring may have nilpotents. -/
theorem orderedContainmentIdeal_le_ker_iff [Module.Free R N] (g : R →ₐ[ℂ] S) :
    orderedContainmentIdeal (ι := ι) (κ := κ) p p₁ p₂ ≤ RingHom.ker g.toRingHom ↔
      orderedSpectrumFibreIdeal lam (ι ⊕ κ) (g.comp p) ≤ orderedSpectrumFibreProductIdeal ι κ (g.comp p₁) (g.comp p₂) := by
  let : Algebra R S := g.toRingHom.toAlgebra
  let hJ := map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ g
  have hb (f : A) : MvPolynomial.map g.toRingHom f ∈ orderedSpectrumFibreProductIdeal ι κ (g.comp p₁) (g.comp p₂) ↔
      ∀ a : Module.Dual R N, g (a (Ideal.Quotient.mk J f)) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact specialize_eq_zero_iff_dual (isBaseChange_polynomialQuotientSpecialize hJ) (Ideal.Quotient.mk J f)
  rw [← map_orderedSpectrumFibreIdeal p g, Ideal.map_le_iff_le_comap, orderedContainmentIdeal, Ideal.span_le]
  constructor
  · intro h f hf
    exact (hb f).mpr (fun a => h ⟨f, hf, a, rfl⟩)
  · rintro h _ ⟨f, hf, a, rfl⟩
    exact (hb f).mp (h hf) a

/-- With one input label per box, a free input product algebra on a nonempty
finite-type affine chart has positive rank. At a maximal ideal the residue
algebra is complex and both ordered input fibres are nonempty. -/
theorem orderedSpectrumFibreProduct_finrank_pos [Nontrivial R] [Algebra.FiniteType ℂ R] [Module.Free R N]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    0 < Module.finrank R N := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let z := (complexResidueEquiv m).toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)
  let : Algebra R ℂ := z.toRingHom.toAlgebra
  let h := isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ z)
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let C := OrderedBlockPlane ι κ ⧸ orderedSpectrumFibreProductIdeal ι κ (z.comp p₁) (z.comp p₂)
  let : Nontrivial C := Ideal.Quotient.nontrivial_iff.mpr (orderedSpectrumFibreProductIdeal_ne_top_of_card _ _ hι hκ)
  let b := Module.finBasis R N
  let := Module.Finite.of_basis (h.basis b)
  have hd : Module.finrank ℂ C = Module.finrank R N :=
    (Module.finrank_eq_card_basis (h.basis b)).trans (Module.finrank_eq_card_basis b).symm
  exact hd ▸ (Module.finrank_pos_iff.mpr ‹Nontrivial C›)

/-- For a positive-rank free input product, every base function vanishing on the
intersection of the ordered families belongs to the coefficient ideal of containment.
In the product algebra its scalar value equals the image of an output relation.
Normalized trace extracts this scalar as one of the defining coefficients. -/
theorem comap_orderedFibre_sup_le_containmentIdeal [Nontrivial R] [Module.Free R N]
    (hd : 0 < Module.finrank R N) :
    (I ⊔ J).comap (C : R →+* A) ≤ orderedContainmentIdeal (ι := ι) (κ := κ) p p₁ p₂ := by
  intro t ht
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ht
  have he : Ideal.Quotient.mk J a = algebraMap R N t := by
    change Ideal.Quotient.mk J a = Ideal.Quotient.mk J (C t)
    rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let ℓ : Module.Dual R N := algebraMap ℂ R (Module.finrank R N : ℂ)⁻¹ • Algebra.trace R N
  apply Ideal.subset_span
  refine ⟨a, ha, ℓ, ?_⟩
  have hn : (Module.finrank R N : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [he]
  change algebraMap ℂ R _ * Algebra.trace R N (algebraMap R N t) = t
  rw [Algebra.trace_algebraMap, nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℂ R), ← map_mul,
    inv_mul_cancel₀ hn, map_one, one_mul]

/-- Evaluation of normalized trace on a relative equivariant map recovers its
value at one as a base scalar. The fixed-function calculation works before
reduction, and positive rank cancels the dimension factor in the trace. -/
theorem orderedFamilyDualH0Evaluate_trace_apply_one [Nontrivial R] [Module.Free R N]
    (hd : 0 < Module.finrank R N) (φ : orderedFibreHom ι κ p p₁ p₂) :
    algebraMap R N (orderedFamilyDualH0Evaluate p p₁ p₂ φ
      (orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R N))) = φ.val 1 := by
  have hfix (g : Equiv.Perm ι × Equiv.Perm κ) : orderedSpectrumFibreProductRelabel g p₁ p₂ (φ.val 1) = φ.val 1 := by
    simpa only [map_one] using (φ.property g 1).symm
  obtain ⟨c, hc⟩ := productFibre_eq_scalar_of_fixed p₁ p₂ _ hfix
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  rw [← hc]
  apply congrArg (algebraMap R N)
  unfold orderedFamilyTraceClass
  rw [orderedFamilyDualH0Evaluate_projection]
  change algebraMap ℂ R (Module.finrank R N : ℂ)⁻¹ * Algebra.trace R N (φ.val 1) = c
  have hn : (Module.finrank R N : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← hc, Algebra.trace_algebraMap, nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℂ R),
    ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

/-- On a finite-type free affine chart the homology annihilator is zero exactly
when the ordered input product is contained scheme-theoretically in the output.
When the annihilator vanishes, the functional taking the trace generator to one
comes from a map of ordered modules taking one to one. It forces ideal containment. -/
theorem orderedDualH0_annihilator_eq_bot_iff_containment [Algebra.FiniteType ℂ R] [Module.Free R M] [Module.Free R N]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    Module.annihilator R ((L).homology 0) = ⊥ ↔ I ≤ J := by
  cases subsingleton_or_nontrivial R with
  | inl hs => exact iff_of_true (Subsingleton.elim _ _) (le_of_eq (Subsingleton.elim _ _))
  | inr hn =>
    have hd := orderedSpectrumFibreProduct_finrank_pos p₁ p₂ hι hκ
    let t := orderedFamilyTraceClass (ι := ι) (κ := κ) p p₁ p₂ (Module.finrank R N)
    let E := orderedDualH0AffineQuotientEquiv p p₁ p₂ hι hκ
    constructor
    · intro h
      let q : (R ⧸ Module.annihilator R ((L).homology 0)) →ₐ[R] R :=
        Ideal.Quotient.liftₐ _ (Algebra.ofId R R) (fun r hr => (show r ∈ (⊥ : Ideal R) from h ▸ hr))
      let ψ := q.toLinearMap.comp E.symm.toLinearMap
      obtain ⟨φ, hφ⟩ := (orderedFamilyDualH0Evaluate_bijective (ι := ι) (κ := κ) p p₁ p₂).surjective ψ
      have ht : E (Ideal.Quotient.mk _ 1) = t := (orderedDualH0AffineQuotientEquiv_mk p p₁ p₂ hι hκ 1).trans (one_smul _ _)
      have h₁ : orderedFamilyDualH0Evaluate p p₁ p₂ φ t = 1 := by
        rw [hφ, ← ht]
        change q (E.symm (E _)) = 1
        rw [E.symm_apply_apply]
        rfl
      apply quotientIdeal_le_of_isUnit_apply_one φ.val
      rw [← orderedFamilyDualH0Evaluate_trace_apply_one p p₁ p₂ hd φ, show
        orderedFamilyDualH0Evaluate p p₁ p₂ φ (orderedFamilyTraceClass p p₁ p₂ (Module.finrank R N)) = 1 from h₁, map_one]
      exact isUnit_one
    · intro h
      rw [← (orderedDualH0EquivOfContainment p p₁ p₂ hι hκ hd h).annihilator_eq]
      exact Module.annihilator_eq_bot.mpr inferInstance

/-- On a finite-type free chart the annihilator of zeroth dual homology is exactly
the ideal generated by the coefficients of the output relations in the input
product algebra. Both inclusions are tested over quotient rings, so the identity
retains nilpotents at collisions. Equality with the reduced union ideal is a
further geometric assertion. -/
theorem orderedDualH0_annihilator_eq_containmentIdeal [Algebra.FiniteType ℂ R] [Module.Free R M] [Module.Free R N]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    Module.annihilator R ((L).homology 0) = orderedContainmentIdeal (ι := ι) (κ := κ) p p₁ p₂ := by
  have h (K : Ideal R) : Module.annihilator R ((L).homology 0) ≤ K ↔
      orderedContainmentIdeal (ι := ι) (κ := κ) p p₁ p₂ ≤ K := by
    let z := Ideal.Quotient.mkₐ ℂ K
    have hM := isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreIdeal (ι := ι ⊕ κ) p z)
    have hN := isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ z)
    let := hM.free
    let := hN.free
    have hk : RingHom.ker z.toRingHom = K := Ideal.mk_ker
    have ha := orderedDualH0_annihilator_baseChange (S := R ⧸ K) p p₁ p₂ hι hκ
    have hb := orderedDualH0_annihilator_eq_bot_iff_containment (z.comp p) (z.comp p₁) (z.comp p₂) hι hκ
    rw [← hk, ← Ideal.map_eq_bot_iff_le_ker, orderedContainmentIdeal_le_ker_iff p p₁ p₂ z]
    exact ha ▸ hb
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

/-- The annihilator cuts out the scheme-theoretic containment functor on every
affine test ring over a finite-type free chart. In particular this criterion
applies to infinitesimal deformations through a collision point. -/
theorem orderedDualH0_annihilator_le_ker_iff_containment [Algebra.FiniteType ℂ R]
    [Module.Free R M] [Module.Free R N]
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (g : R →ₐ[ℂ] S) :
    Module.annihilator R ((L).homology 0) ≤ RingHom.ker g.toRingHom ↔
      orderedSpectrumFibreIdeal lam (ι ⊕ κ) (g.comp p) ≤ orderedSpectrumFibreProductIdeal ι κ (g.comp p₁) (g.comp p₂) := by
  rw [orderedDualH0_annihilator_eq_containmentIdeal p p₁ p₂ hι hκ]
  exact orderedContainmentIdeal_le_ker_iff p p₁ p₂ g

end
end UnionCorr.Isospectral
