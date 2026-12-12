import StanleyConj.UnionKernelHomologyBaseChange
import StanleyConj.UnionFibreIncidence

/-!
# The reduced support of affine kernel homology on disjoint inputs

On a finite-type chart where the two ordered coefficient algebras are free, closed
points determine the radical of the zeroth-homology annihilator. On the disjoint
open, the ordered-fibre calculation identifies exactly these points with the union
graph. This compares the annihilator with the project's defining ideal `unionIdeal`.
The geometric disjoint splitting is [Haiman, Lemma 3.3.1](https://arxiv.org/pdf/math/0010246v2#page=9).
-/

open MvPolynomial

namespace UnionCorr.Isospectral
noncomputable section

variable {μ ν lam : YoungDiagram} {R : Type*} [CommRing R] [Algebra ℂ R]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)

/-- The ambient coordinates of a triple of Hilbert-chart families, in the same
input-input-output order as the polynomials defining the union correspondence. -/
def tripleFamilyCoordinates : TVar μ ν lam → R :=
  Sum.elim (chartHomEquiv μ p₁).1 (Sum.elim (chartHomEquiv ν p₂).1 (chartHomEquiv lam p).1)

/-- A complex point kills the pullback of the union ideal precisely when its
three specialized families give a point on the reduced union correspondence. -/
theorem map_unionIdeal_le_ker_iff (z : R →ₐ[ℂ] ℂ) :
    (unionIdeal μ ν lam).map (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom ≤ RingHom.ker z.toRingHom ↔
      tripleFamilyCoordinates (z.comp p) (z.comp p₁) (z.comp p₂) ∈ zeroLocus ℂ (unionIdeal μ ν lam) := by
  let a : MvPolynomial (TVar μ ν lam) ℂ →ₐ[ℂ] R := aeval (tripleFamilyCoordinates p p₁ p₂)
  have ha : z.comp a = aeval (tripleFamilyCoordinates (z.comp p) (z.comp p₁) (z.comp p₂)) := by
    apply MvPolynomial.algHom_ext
    rintro (v | v | v) <;> simp only [a, AlgHom.comp_apply, aeval_X] <;> rfl
  rw [Ideal.map_le_iff_le_comap]
  change (∀ ⦃f⦄, f ∈ unionIdeal μ ν lam → (z.comp a) f = 0) ↔ _
  rw [ha]
  rfl

/-- At a point with disjoint inputs of matching lengths, containment of the
ordered fibres is equivalent to vanishing of the pulled-back union ideal.
The inputs may individually have repeated support. -/
theorem map_unionIdeal_le_ker_iff_containment_of_disjoint (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (z : R →ₐ[ℂ] ℂ)
    (hc : IsCoprime (chartFamilyEquiv μ (z.comp p₁)).1 (chartFamilyEquiv ν (z.comp p₂)).1) :
    (unionIdeal μ ν lam).map (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom ≤ RingHom.ker z.toRingHom ↔
      orderedSpectrumFibreIdeal lam (Cell μ ⊕ Cell ν) (z.comp p) ≤
        orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) (z.comp p₁) (z.comp p₂) := by
  rw [map_unionIdeal_le_ker_iff]
  let w := tripleFamilyCoordinates (z.comp p) (z.comp p₁) (z.comp p₂)
  have h := mem_unionZeroLocus_iff_fibre_containment_of_disjoint (z := w) e
    (chartHomEquiv μ (z.comp p₁)).2 (chartHomEquiv ν (z.comp p₂)).2 (chartHomEquiv lam (z.comp p)).2 hc
  change w ∈ zeroLocus ℂ (unionIdeal μ ν lam) ↔
    orderedSpectrumFibreIdeal lam _ ((chartHomEquiv lam).symm (chartHomEquiv lam (z.comp p))) ≤
      orderedSpectrumFibreProductIdeal _ _ ((chartHomEquiv μ).symm (chartHomEquiv μ (z.comp p₁)))
        ((chartHomEquiv ν).symm (chartHomEquiv ν (z.comp p₂))) at h
  simpa only [Equiv.symm_apply_apply] using h

/-- Over a finite-type free chart whose complex fibres all have disjoint inputs,
the radical of the homology annihilator equals the radical of the pulled-back
union ideal. This identifies the reduced closed subschemes even after a change
to a nonreduced base. It uses Haiman's disjoint factorization through the
ordered-fibre incidence criterion and the Hilbert Nullstellensatz. -/
theorem radical_orderedDualH0_annihilator_eq_union_of_disjoint [Algebra.FiniteType ℂ R]
    [Module.Free R (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (Cell μ ⊕ Cell ν) p)]
    [Module.Free R (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂)]
    (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (hc : ∀ z : R →ₐ[ℂ] ℂ, IsCoprime (chartFamilyEquiv μ (z.comp p₁)).1 (chartFamilyEquiv ν (z.comp p₂)).1) :
    (Module.annihilator R ((orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν) p p₁ p₂).homology 0)).radical =
      ((unionIdeal μ ν lam).map (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom).radical := by
  ext r
  rw [mem_radical_orderedDualH0_annihilator_iff p p₁ p₂ rfl rfl, mem_radical_iff_forall_complex_points]
  simp_rw [map_unionIdeal_le_ker_iff_containment_of_disjoint p p₁ p₂ e _ (hc _)]

end
end UnionCorr.Isospectral
