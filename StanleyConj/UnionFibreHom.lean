import StanleyConj.UnionChartDensity
import StanleyConj.UnionFKSupport

/-!
# Equivariant homomorphisms between the ordered fibres

Appendix F, Theorem F.1, Steps 4–5 of the union correspondence note uses the
degree-zero equivariant Hom from the output isospectral fibre to the product
of the input fibres. Both carry the action permuting labels within the two blocks.
Bridgeland–King–Reid, arXiv:math/9908027v2, §6, Step 3, use the scalar image
of one to compute Hom between two clusters of the same group. In the two-block
case the source and target can have different lengths, and containment is the criterion.
-/

open MvPolynomial
open scoped TensorProduct

namespace UnionCorr.Isospectral

noncomputable section

open scoped Classical

variable {μ ν lam : YoungDiagram} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The subgroup of permutations preserving each ordered block. -/
private abbrev BlockGroup (ι κ : Type*) := Equiv.Perm ι × Equiv.Perm κ
/-- The polynomial ring on the coordinates of both ordered blocks in their common ambient plane
power. -/
abbrev OrderedBlockPlane (ι κ : Type*) := MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ
/-- The permutation of the full label set induced by independent permutations in the two blocks. -/
private abbrev blockLabels (g : BlockGroup ι κ) := g.1.sumCongr g.2
section FamilyRelabel

variable {R : Type*} [CommRing R]

local notation "A" => MvPolynomial ((ι ⊕ κ) × Fin 2) R

/-- The ambient polynomial action of a block permutation, fixing each plane direction. -/
private abbrev blockRename (g : BlockGroup ι κ) : A →ₐ[R] A :=
  rename (R := R) (Prod.map (blockLabels g) id)

variable [Algebra ℂ R]

/-- Permute the two blocks of the product fibre independently. -/
def orderedSpectrumFibreProductRelabel (g : Equiv.Perm ι × Equiv.Perm κ)
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R) :
    let J := orderedSpectrumFibreProductIdeal ι κ p q
    (A ⧸ J) ≃ₐ[R] (A ⧸ J) :=
  let E := orderedSpectrumFibreProductQuotientEquiv (ι := ι) (κ := κ) p q
  E.trans ((Algebra.TensorProduct.congr (orderedSpectrumFibreRelabel g.1 p)
    (orderedSpectrumFibreRelabel g.2 q)).trans E.symm)

/-- Independent permutations on the two tensor factors act on a polynomial representative by the
corresponding permutation of the ambient labels. -/
theorem orderedSpectrumFibreProductRelabel_mk (g : Equiv.Perm ι × Equiv.Perm κ)
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R) (f : A) :
    orderedSpectrumFibreProductRelabel g p q (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (rename (Prod.map (g.1.sumCongr g.2) id) f) := by
  let J := orderedSpectrumFibreProductIdeal ι κ p q
  let E := orderedSpectrumFibreProductQuotientEquiv (ι := ι) (κ := κ) p q
  let T := Algebra.TensorProduct.congr (orderedSpectrumFibreRelabel g.1 p)
    (orderedSpectrumFibreRelabel g.2 q)
  let u := E.toAlgHom.comp (Ideal.Quotient.mkₐ R J)
  have he : T.toAlgHom.comp u = u.comp (blockRename g) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i | j, d⟩
    · change T (E (Ideal.Quotient.mk _ (X (Sum.inl i, d)))) = E (Ideal.Quotient.mk _ (blockRename g _))
      rw [rename_X]
      change _ = E (Ideal.Quotient.mk _ (X (Sum.inl (g.1 i), d)))
      simp only [E, T, orderedSpectrumFibreProductQuotientEquiv_inl, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, orderedSpectrumFibreRelabel_mk,
        rename_X, map_one]
      rfl
    · change T (E (Ideal.Quotient.mk _ (X (Sum.inr j, d)))) = E (Ideal.Quotient.mk _ (blockRename g _))
      rw [rename_X]
      change _ = E (Ideal.Quotient.mk _ (X (Sum.inr (g.2 j), d)))
      simp only [E, T, orderedSpectrumFibreProductQuotientEquiv_inr, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, orderedSpectrumFibreRelabel_mk,
        rename_X, map_one]
      rfl
  exact E.symm_apply_eq.mpr (AlgHom.congr_fun he f)

end FamilyRelabel

/-- Every function on the product fibre fixed by both permutation groups is a scalar, from the
affine base, by the tensor-product invariant calculation. This holds over nonreduced bases. -/
theorem productFibre_eq_scalar_of_fixed {R : Type*} [CommRing R] [Algebra ℂ R]
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R)
    (x : MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p q)
    (hx : ∀ g : BlockGroup ι κ, orderedSpectrumFibreProductRelabel g p q x = x) :
    ∃ c : R, algebraMap R _ c = x := by
  let E := orderedSpectrumFibreProductQuotientEquiv (ι := ι) (κ := κ) p q
  obtain ⟨c, hc⟩ := orderedSpectrumFibreTensor_eq_scalar_of_fixed p q (E x) fun g h =>
    E.symm_apply_eq.mp (hx (g, h))
  exact ⟨c, E.injective ((E.commutes c).trans hc)⟩

section FamilyHom

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Hom from the ordered output algebra to the two-input product over the common
ambient polynomial ring. The two blocks act independently, and equivariance is
imposed over the whole affine base. -/
def orderedFibreHom (ι κ : Type*) [Fintype ι] [Fintype κ] (p : ChartRing lam →ₐ[ℂ] R)
    (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R) :
    Submodule R ((MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p) →ₗ[MvPolynomial ((ι ⊕ κ) × Fin 2) R]
      (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)) where
  carrier := {φ | ∀ (g : BlockGroup ι κ) x,
    φ (orderedSpectrumFibreRelabel (blockLabels g) p x) = orderedSpectrumFibreProductRelabel g p₁ p₂ (φ x)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' := by
    intro a b ha hb g x
    change a _ + b _ = _
    rw [ha g, hb g, LinearMap.add_apply, map_add]
  smul_mem' := by
    intro c a ha g x
    change c • a _ = _
    rw [ha g, LinearMap.smul_apply, map_smul]

/-- Restriction of functions to the product subscheme is equivariant for the
block permutations over any affine base on which the ideal containment holds. It is the distinguished element of the degree-zero Hom
in Appendix F, Steps 4 and 7. -/
def orderedFibreRestriction (p : ChartRing lam →ₐ[ℂ] R)
    (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    (h : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) :
    orderedFibreHom ι κ p p₁ p₂ := by
  refine ⟨(Ideal.Quotient.factorₐ (MvPolynomial ((ι ⊕ κ) × Fin 2) R) h).toLinearMap, ?_⟩
  intro g x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (orderedSpectrumFibreProductRelabel_mk g p₁ p₂ f).symm

end FamilyHom

/-- With the prescribed numbers of labels, each input fibre is nonempty and their tensor product
over the field is nonzero. -/
theorem orderedSpectrumFibreProductIdeal_ne_top_of_card (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ≠ ⊤ := by
  let L := orderedSpectrumFibreIdeal μ ι p₁
  let M := orderedSpectrumFibreIdeal ν κ p₂
  let _ : Nontrivial (_ ⧸ L) := Ideal.Quotient.nontrivial_iff.mpr (orderedSpectrumFibreIdeal_ne_top_of_card p₁ hι)
  let _ : Nontrivial (_ ⧸ M) := Ideal.Quotient.nontrivial_iff.mpr (orderedSpectrumFibreIdeal_ne_top_of_card p₂ hκ)
  exact Ideal.Quotient.nontrivial_iff.mp
    (orderedSpectrumFibreProductQuotientEquiv p₁ p₂).toEquiv.nontrivial

/-- Evaluation at one followed by normalized multiplication trace. This
functional is defined on all complex-linear maps, so it can be restricted to
the degree-zero cocycles. On a nonzero finite algebra it returns the scalar
whenever the image of one is scalar. -/
def normalizedTraceAtOne (A B : Type*) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] :
    (A →ₗ[ℂ] B) →ₗ[ℂ] ℂ :=
  (Module.finrank ℂ B : ℂ)⁻¹ • ((Algebra.trace ℂ B).comp (LinearMap.applyₗ 1))

/-- Normalization cancels the dimension factor in the trace of scalar multiplication. -/
theorem normalizedTraceAtOne_of_scalar {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [Nontrivial B] [Module.Finite ℂ B]
    (φ : A →ₗ[ℂ] B) {c : ℂ} (hc : φ 1 = algebraMap ℂ B c) :
    normalizedTraceAtOne A B φ = c := by
  have hn : (Module.finrank ℂ B : ℂ) ≠ 0 := by
    exact_mod_cast ((Module.finrank_pos_iff_of_free ℂ B).mpr inferInstance).ne'
  change (Module.finrank ℂ B : ℂ)⁻¹ * Algebra.trace ℂ B (φ 1) = c
  rw [hc, Algebra.trace_algebraMap, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- The canonical functional on the equivariant Hom obtained by taking
the normalized trace of the image of one. It is defined even off the
containment locus, where the equivariant Hom vanishes. -/
def orderedFibreHomAtOne (ι κ : Type*) [Fintype ι] [Fintype κ] (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ) :
    orderedFibreHom ι κ p p₁ p₂ →ₗ[ℂ] ℂ :=
  let A := OrderedBlockPlane ι κ
  let M := A ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p
  let N := A ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂
  (normalizedTraceAtOne M N).comp ((LinearMap.restrictScalarsₗ ℂ A M N ℂ).comp
    (orderedFibreHom ι κ p p₁ p₂).subtype)

/-- With the prescribed label counts, the value of an equivariant module map
at one is the scalar extracted by the canonical functional. This uses only
finiteness of the two fibres and the computation of their block invariants. -/
theorem orderedFibreHomAtOne_spec (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (φ : orderedFibreHom ι κ p p₁ p₂) :
    algebraMap ℂ _ (orderedFibreHomAtOne ι κ p p₁ p₂ φ) = φ.val 1 := by
  let B := OrderedBlockPlane ι κ ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂
  let : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr (orderedSpectrumFibreProductIdeal_ne_top_of_card p₁ p₂ hι hκ)
  let := orderedSpectrumFibre_finite (ι := ι) p₁
  let := orderedSpectrumFibre_finite (ι := κ) p₂
  let : Module.Finite ℂ B := Module.Finite.equiv
    (orderedSpectrumFibreProductQuotientEquiv p₁ p₂).symm.toLinearEquiv
  obtain ⟨c, hc⟩ := productFibre_eq_scalar_of_fixed p₁ p₂ (φ.val 1) fun g => by
    rw [← φ.property g, map_one]
  exact (congrArg (algebraMap ℂ B)
    (normalizedTraceAtOne_of_scalar (φ.val.restrictScalars ℂ) hc.symm)).trans hc

/-- The distinguished dual functional takes value one on restriction.
This is the closed-fibre normalization required of the unit section in Step 7. -/
theorem orderedFibreHomAtOne_restriction (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (h : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) :
    orderedFibreHomAtOne ι κ p p₁ p₂ (orderedFibreRestriction p p₁ p₂ h) = 1 := by
  let B := OrderedBlockPlane ι κ ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂
  let : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr (orderedSpectrumFibreProductIdeal_ne_top_of_card p₁ p₂ hι hκ)
  apply (algebraMap ℂ B).injective
  rw [map_one, orderedFibreHomAtOne_spec p p₁ p₂ hι hκ]
  rfl

/-- Degree zero in Theorem F.1, Step 4. The equivariant Hom is generated by
restriction when the product fibre is contained in the output fibre and vanishes
otherwise. This computation applies also when the two input supports meet. -/
theorem finrank_orderedFibreHom (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    Module.finrank ℂ (orderedFibreHom ι κ p p₁ p₂) =
      if orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂
        then 1 else 0 := by
  classical
  let A := OrderedBlockPlane ι κ
  let I := orderedSpectrumFibreIdeal lam (ι ⊕ κ) p
  let J := orderedSpectrumFibreProductIdeal ι κ p₁ p₂
  let H := orderedFibreHom ι κ p p₁ p₂
  let F := orderedFibreHomAtOne ι κ p p₁ p₂
  have hs (φ : H) : algebraMap ℂ (A ⧸ J) (F φ) = φ.val 1 :=
    orderedFibreHomAtOne_spec p p₁ p₂ hι hκ φ
  change Module.finrank ℂ H = if I ≤ J then 1 else 0
  split_ifs with h
  · let u := orderedFibreRestriction p p₁ p₂ h
    have hu : F u = 1 := orderedFibreHomAtOne_restriction p p₁ p₂ hι hκ h
    have hu₀ : u ≠ 0 := by
      intro he
      rw [he, map_zero] at hu
      exact (zero_ne_one : (0 : ℂ) ≠ 1) hu
    apply (finrank_eq_one_iff_of_nonzero' u hu₀).mpr
    intro v
    refine ⟨F v, Subtype.ext (LinearMap.ext fun x => ?_)⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change F v • Ideal.Quotient.mk J a = v.val (Ideal.Quotient.mk I a)
    rw [quotientHom_apply_mk, ← hs v, Algebra.smul_def, mul_comm]
  · have hz (v : H) : v = 0 := by
      have hc : F v = 0 := by
        by_contra hn
        exact h (quotientIdeal_le_of_isUnit_apply_one v.val
          (hs v ▸ (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ (A ⧸ J))))
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [quotientHom_apply_mk, ← hs v, hc, map_zero, mul_zero]
      rfl
    let : Subsingleton H := subsingleton_of_forall_eq 0 hz
    exact Module.finrank_zero_of_subsingleton

/-- Over the disjoint-input locus the affine equivariant Hom has dimension one
exactly on the graph of the union, and dimension zero off that graph. -/
theorem finrank_orderedFibreHom_of_disjoint (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    Module.finrank ℂ (orderedFibreHom ι κ p p₁ p₂) =
      if (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1
        then 1 else 0 := by
  classical
  rw [finrank_orderedFibreHom p p₁ p₂ hι hκ]
  simp only [orderedSpectrumFibreIdeal_le_product_iff_eq_inf p p₁ p₂ hc hι hκ]

end
end UnionCorr.Isospectral
