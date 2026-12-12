import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# Product ideals in the proof of Theorem F.1

The affine algebra in Step 5 of Appendix F of `union_correspondence_note.tex`:
the ideal of a product of nonempty closed subschemes determines the two factor
ideals by contraction. For finite subschemes, equality of lengths and containment
of the products imply equality of the factors.
-/

open scoped TensorProduct
open Algebra.TensorProduct

namespace UnionCorr

section ProductIdeal

section ProductAlgebra

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- The ideal of the product of the closed subschemes defined by `I` and `J`. -/
def productIdeal (I : Ideal A) (J : Ideal B) : Ideal (A ⊗[K] B) :=
  I.map (includeLeft : A →ₐ[K] A ⊗[K] B) ⊔ J.map (includeRight : B →ₐ[K] A ⊗[K] B)

/-- The ideal cutting out the product subscheme is the kernel of the tensor product of the two
quotient maps. -/
theorem productIdeal_eq_ker (I : Ideal A) (J : Ideal B) :
    productIdeal (K := K) I J =
      RingHom.ker (map (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ K J)) := by
  rw [map_ker _ _ Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective]
  change productIdeal (K := K) I J =
    (RingHom.ker (Ideal.Quotient.mk I)).map (includeLeft : A →ₐ[K] A ⊗[K] B) ⊔
      (RingHom.ker (Ideal.Quotient.mk J)).map (includeRight : B →ₐ[K] A ⊗[K] B)
  rw [Ideal.mk_ker, Ideal.mk_ker, productIdeal]

/-- The coordinate algebra of the product is the tensor product of the coordinate algebras. -/
noncomputable def productIdealQuotientEquiv (I : Ideal A) (J : Ideal B) :
    ((A ⊗[K] B) ⧸ productIdeal (K := K) I J) ≃ₐ[K] (A ⧸ I) ⊗[K] (B ⧸ J) :=
  (Ideal.quotientEquivAlgOfEq K (productIdeal_eq_ker I J)).trans <|
    Ideal.quotientKerAlgEquivOfSurjective
      (map_surjective (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ K J)
        Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective)

/-- On a representative in the ambient tensor product, the product-quotient isomorphism applies the
two quotient maps to the tensor factors. -/
theorem productIdealQuotientEquiv_mk (I : Ideal A) (J : Ideal B) (z : A ⊗[K] B) :
    productIdealQuotientEquiv I J (Ideal.Quotient.mk _ z) =
      map (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ K J) z := by
  simp only [productIdealQuotientEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

end ProductAlgebra

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- Contraction to the left factor recovers `I` when the right subscheme is nonempty. -/
theorem comap_includeLeft_productIdeal (I : Ideal A) (J : Ideal B) (hJ : J ≠ ⊤) :
    Ideal.comap (includeLeft : A →ₐ[K] A ⊗[K] B) (productIdeal (K := K) I J) = I := by
  have : Nontrivial (B ⧸ J) := (Ideal.Quotient.nontrivial_iff (I := J)).2 hJ
  have hinj : Function.Injective (includeLeft : (A ⧸ I) →ₐ[K] (A ⧸ I) ⊗[K] (B ⧸ J)) :=
    includeLeft_injective (algebraMap K (B ⧸ J)).injective
  ext x
  rw [productIdeal_eq_ker, Ideal.mem_comap, RingHom.mem_ker, includeLeft_apply, map_tmul, map_one]
  change includeLeft (R := K) (S := K) (B := B ⧸ J) (Ideal.Quotient.mk I x) = 0 ↔ x ∈ I
  rw [← map_zero (includeLeft : (A ⧸ I) →ₐ[K] (A ⧸ I) ⊗[K] (B ⧸ J)), hinj.eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Contraction to the right factor recovers `J` when the left subscheme is nonempty. -/
theorem comap_includeRight_productIdeal (I : Ideal A) (J : Ideal B) (hI : I ≠ ⊤) :
    Ideal.comap (includeRight : B →ₐ[K] A ⊗[K] B) (productIdeal (K := K) I J) = J := by
  have : Nontrivial (A ⧸ I) := (Ideal.Quotient.nontrivial_iff (I := I)).2 hI
  have hinj : Function.Injective (includeRight : (B ⧸ J) →ₐ[K] (A ⧸ I) ⊗[K] (B ⧸ J)) :=
    includeRight_injective (algebraMap K (A ⧸ I)).injective
  ext x
  rw [productIdeal_eq_ker, Ideal.mem_comap, RingHom.mem_ker, includeRight_apply, map_tmul, map_one]
  change includeRight (R := K) (A := A ⧸ I) (Ideal.Quotient.mk J x) = 0 ↔ x ∈ J
  rw [← map_zero (includeRight : (B ⧸ J) →ₐ[K] (A ⧸ I) ⊗[K] (B ⧸ J)), hinj.eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Containment of products is equivalent to containment in each factor if the
contained product has nonempty factors. The inclusions of ideals are reversed. -/
theorem productIdeal_le_iff {I I' : Ideal A} {J J' : Ideal B}
    (hI' : I' ≠ ⊤) (hJ' : J' ≠ ⊤) :
    productIdeal (K := K) I J ≤ productIdeal (K := K) I' J' ↔ I ≤ I' ∧ J ≤ J' := by
  rw [productIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
    comap_includeLeft_productIdeal I' J' hJ', comap_includeRight_productIdeal I' J' hI']

/-- A product of two nonempty affine closed subschemes determines its factors in their
respective ambient schemes. No finiteness assumption is needed. -/
theorem factors_eq_of_productIdeal_eq {I I' : Ideal A} {J J' : Ideal B}
    (hI : I ≠ ⊤) (hI' : I' ≠ ⊤) (hJ : J ≠ ⊤) (hJ' : J' ≠ ⊤)
    (h : productIdeal (K := K) I J = productIdeal (K := K) I' J') :
    I = I' ∧ J = J' := by
  constructor
  · rw [← comap_includeLeft_productIdeal (K := K) I J hJ, h,
      comap_includeLeft_productIdeal I' J' hJ']
  · rw [← comap_includeRight_productIdeal (K := K) I J hI, h,
      comap_includeRight_productIdeal I' J' hI']

/-- The length of the product of two finite schemes over `K` is the product of their lengths. -/
theorem finrank_quotient_productIdeal (I : Ideal A) (J : Ideal B) :
    Module.finrank K ((A ⊗[K] B) ⧸ productIdeal (K := K) I J) =
      Module.finrank K (A ⧸ I) * Module.finrank K (B ⧸ J) :=
  (productIdealQuotientEquiv (K := K) I J).toLinearEquiv.finrank_eq.trans
    Module.finrank_tensorProduct

end ProductIdeal

/-- The equal-length argument of Step 5 of Theorem F.1, from the staging proof
`ClaimK.step5_eq_of_le_of_finrank_eq`: if `S ⧸ L` is finite dimensional, then
inclusion of ideals of equal colength is equality. -/
theorem ideal_eq_of_le_of_finrank_eq {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    {L L' : Ideal S} (hle : L ≤ L') [FiniteDimensional K (S ⧸ L)]
    (hrank : Module.finrank K (S ⧸ L) = Module.finrank K (S ⧸ L')) : L = L' := by
  refine le_antisymm hle fun x hx => ?_
  let φ := (Ideal.Quotient.factorₐ K hle).toLinearMap
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk L z, rfl⟩
  have : FiniteDimensional K (S ⧸ L') := Module.Finite.of_surjective φ hsurj
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  have h0 : φ (Ideal.Quotient.mk L x) = φ 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj h0)

/-- **Theorem F.1, Step 5 (affine algebra).** If one product of nonempty closed subschemes
is contained in the other and the two products have the same finite length, then the two
factor ideals are equal. The ideal inclusion is in the direction opposite to the inclusion of
schemes. -/
theorem factors_eq_of_productIdeal_le_of_finrank_eq
    {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {I I' : Ideal A} {J J' : Ideal B} [FiniteDimensional K (A ⧸ I)] [FiniteDimensional K (B ⧸ J)]
    (hI' : I' ≠ ⊤) (hJ' : J' ≠ ⊤)
    (hle : productIdeal (K := K) I J ≤ productIdeal (K := K) I' J')
    (hrank : Module.finrank K (A ⧸ I) * Module.finrank K (B ⧸ J) =
      Module.finrank K (A ⧸ I') * Module.finrank K (B ⧸ J')) :
    I = I' ∧ J = J' := by
  let e := productIdealQuotientEquiv (K := K) I J
  have : FiniteDimensional K ((A ⊗[K] B) ⧸ productIdeal (K := K) I J) :=
    Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.surjective
  have h : productIdeal (K := K) I J = productIdeal (K := K) I' J' := by
    apply ideal_eq_of_le_of_finrank_eq (K := K) hle
    simpa only [finrank_quotient_productIdeal] using hrank
  obtain ⟨hI, hJ⟩ := (productIdeal_le_iff hI' hJ').mp hle
  exact factors_eq_of_productIdeal_eq (ne_top_of_le_ne_top hI' hI) hI'
    (ne_top_of_le_ne_top hJ' hJ) hJ' h

end UnionCorr
