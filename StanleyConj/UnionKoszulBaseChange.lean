import StanleyConj.UnionKoszulComplex
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Scalar extension of coordinate Koszul cochains

A coordinate alternating form is specified by its values on increasing tuples of basis
directions. Pulling back coefficients extends these values separately. The determinant
description of exterior coordinates shows that the resulting form commutes with evaluation
on arbitrary specialized directions, including under nonflat changes of the base.
-/

open Module TensorProduct
open scoped TensorProduct

namespace UnionCorr.Isospectral

noncomputable section

section Exterior

variable {R S σ E F : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] [Module S F]
variable [IsScalarTower R S F] [Fintype σ]

/-- Scalar extension of a coordinate vector applies the ring map to each coefficient.
In particular each standard direction retains its label. -/
def specializeDirections : (σ →₀ R) →ₗ[R] (σ →₀ S) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap R S)

omit [Fintype σ] in
/-- Each coordinate basis vector specializes to the basis vector with the same label. -/
theorem specializeDirections_single (i : σ) :
    specializeDirections (S := S) (Finsupp.single i (1 : R)) = Finsupp.single i 1 := by
  simp [specializeDirections, Finsupp.mapRange.linearMap_apply]

/-- Scalar restriction on alternating forms is compatible with multiplication in
the coefficient algebra, since the two scalar actions both act on the value. -/
instance coordinateFormScalarTower {T V ι : Type*} [AddCommGroup V] [Module S V]
    [CommRing T] [Algebra T S] [Module T F] [IsScalarTower T S F] :
    IsScalarTower T S (V [⋀^ι]→ₗ[S] F) where
  smul_assoc t s a := AlternatingMap.ext fun v => smul_assoc t s (a v)

variable (R σ E) in
/-- Evaluation on increasing exterior basis tuples identifies forms of degree `n`
with one coefficient per `n`-element subset of the coordinate labels. -/
private def exteriorCoefficients [LinearOrder σ] (n : ℕ) :
    ((σ →₀ R) [⋀^Fin n]→ₗ[R] E) ≃ₗ[R] (Set.powersetCard σ n → E) :=
  exteriorPower.alternatingMapLinearEquiv.trans
    (((Finsupp.basisSingleOne : Basis σ R (σ →₀ R)).exteriorPower n).constr R).symm

/-- With a finite set of directions and a free value module, the coordinate
forms are free in every degree. The exterior basis realizes them as a finite
product of copies of the value module. -/
theorem free_coordinateForms [Module.Free R E] (n : ℕ) :
    Module.Free R ((σ →₀ R) [⋀^Fin n]→ₗ[R] E) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact Module.Free.of_equiv (exteriorCoefficients (R := R) (σ := σ) (E := E) n).symm

/-- With a finite set of directions and a finite value module, the coordinate forms
are finite over the base, with no Noetherian hypothesis. -/
theorem finite_coordinateForms [Module.Finite R E] (n : ℕ) :
    Module.Finite R ((σ →₀ R) [⋀^Fin n]→ₗ[R] E) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact Module.Finite.equiv (exteriorCoefficients (R := R) (σ := σ) (E := E) n).symm

/-- Extend a form by extending its values in an exterior basis. Its evaluation formula
below shows that the construction is independent of how the labels are ordered. -/
def specializeCoordinateForm (f : E →ₗ[R] F) (n : ℕ) :
    ((σ →₀ R) [⋀^Fin n]→ₗ[R] E) →ₗ[R] ((σ →₀ S) [⋀^Fin n]→ₗ[S] F) := by
  classical
  letI : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact ((exteriorCoefficients (σ := σ) (R := S) (E := F) n).symm.toLinearMap.restrictScalars R).comp
    ((f.compLeft _).comp (exteriorCoefficients (σ := σ) (R := R) (E := E) n).toLinearMap)

/-- If the value module commutes with base change, so does the complete space of
coordinate forms in any degree. This includes degrees above the number of labels. -/
theorem isBaseChange_specializeCoordinateForm {f : E →ₗ[R] F} (h : IsBaseChange S f) (n : ℕ) :
    IsBaseChange S (specializeCoordinateForm (σ := σ) (S := S) f n) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact (IsBaseChange.iff_of_equiv_comm (exteriorCoefficients (σ := σ) (R := R) (E := E) n)
    (exteriorCoefficients (σ := σ) (R := S) (E := F) n) (LinearMap.ext fun a => by
      change _ = (exteriorCoefficients (σ := σ) (R := S) (E := F) n) ((exteriorCoefficients (σ := σ) (R := S) (E := F) n).symm _)
      rw [LinearEquiv.apply_symm_apply])).mpr (h.finitePow _)

/-- Applying a specialized form to specialized directions gives the specialization of
its original value. The exterior coordinates of a decomposable wedge are determinants,
so the coefficient ring map carries these coordinates to the corresponding minors. -/
theorem specializeCoordinateForm_apply (f : E →ₗ[R] F) (n : ℕ)
    (a : (σ →₀ R) [⋀^Fin n]→ₗ[R] E) (v : Fin n → σ →₀ R) :
    specializeCoordinateForm (S := S) f n a (fun i => specializeDirections (S := S) (v i)) =
      f (a v) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  let b := (Finsupp.basisSingleOne : Basis σ R (σ →₀ R))
  let c := (Finsupp.basisSingleOne : Basis σ S (σ →₀ S))
  let w := fun i => specializeDirections (S := S) (v i)
  let x := exteriorPower.ιMulti R n v
  let y := exteriorPower.ιMulti S n w
  let A := exteriorPower.alternatingMapLinearEquiv a
  let B := exteriorPower.alternatingMapLinearEquiv (specializeCoordinateForm (S := S) f n a)
  have hc (t : Set.powersetCard σ n) : B (c.exteriorPower n t) = f (A (b.exteriorPower n t)) :=
    congrFun ((exteriorCoefficients (σ := σ) (R := S) (E := F) n).apply_symm_apply
      (fun t => f (A (b.exteriorPower n t)))) t
  have hm (t : Set.powersetCard σ n) :
      (c.exteriorPower n).repr y t = algebraMap R S ((b.exteriorPower n).repr x t) := by
    simp only [x, y, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    rw [RingHom.map_det]
    congr 1
  suffices B y = f (A x) by
    simpa only [A, B, x, y, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] using this
  rw [← (c.exteriorPower n).sum_repr y, ← (b.exteriorPower n).sum_repr x]
  simp only [map_sum, map_smul, hm, IsScalarTower.algebraMap_smul, LinearMap.map_smul_of_tower, hc]

end Exterior

section Retract

variable {R S E F P Q : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup E] [AddCommGroup F] [AddCommGroup P] [AddCommGroup Q]
variable [Module R E] [Module R F] [Module S F] [IsScalarTower R S F]
variable [Module R P] [Module R Q] [Module S Q] [IsScalarTower R S Q]

/-- The projection to a direct summand is a cokernel of the complementary
idempotent. This presentation lets tensor right exactness handle nonflat bases. -/
private theorem splitProjection_exact (i : P →ₗ[R] E) (r : E →ₗ[R] P)
    (hr : Function.LeftInverse r i) : Function.Exact ((LinearMap.id : E →ₗ[R] E) - i.comp r) r := by
  intro x
  constructor
  · intro hx
    exact ⟨x, by simp [hx]⟩
  · rintro ⟨y, rfl⟩
    simp [hr (r y)]

/-- Base change of a module restricts to base change of a direct summand when both
the inclusion and the retraction commute with specialization. Applied to permutation
averaging, this transports invariant cochains without a flatness assumption on the base. -/
theorem isBaseChange_of_compatible_retractions {f : E →ₗ[R] F} (hf : IsBaseChange S f)
    (j : P →ₗ[R] Q) (i : P →ₗ[R] E) (r : E →ₗ[R] P) (i' : Q →ₗ[S] F) (r' : F →ₗ[S] Q)
    (hr : Function.LeftInverse r i) (hr' : Function.LeftInverse r' i')
    (hi : ∀ x, f (i x) = i' (j x)) (hj : ∀ x, j (r x) = r' (f x)) :
    IsBaseChange S j := by
  apply IsBaseChange.of_right_exact S f f j (f := LinearMap.id - i.comp r)
    (f' := LinearMap.id - i'.comp r') (g := r) (g' := r')
  · exact LinearMap.ext fun x => (map_sub f x (i (r x))).trans (by rw [hi, hj]; rfl)
  · exact LinearMap.ext hj
  · exact hf
  · exact hf
  · exact splitProjection_exact i r hr
  · exact hr.surjective
  · exact splitProjection_exact i' r' hr'
  · exact hr'.surjective

/-- Dualization commutes with specialization for a compatible direct summand of a
finite free module. Dualizing the splitting exchanges its inclusion and retraction,
so the ambient finite-free dual comparison descends to the summand. -/
theorem isBaseChange_dual_of_retractions [Module.Free R E] [Module.Finite R E]
    {f : E →ₗ[R] F} (hf : IsBaseChange S f) {j : P →ₗ[R] Q} (hj : IsBaseChange S j)
    (i : P →ₗ[R] E) (r : E →ₗ[R] P) (i' : Q →ₗ[S] F) (r' : F →ₗ[S] Q)
    (hr : Function.LeftInverse r i) (hr' : Function.LeftInverse r' i')
    (hi : ∀ x, f (i x) = i' (j x)) (hp : ∀ x, j (r x) = r' (f x)) :
    IsBaseChange S hj.toDual := by
  apply isBaseChange_of_compatible_retractions hf.dual hj.toDual
    r.dualMap i.dualMap r'.dualMap i'.dualMap
  · intro ℓ
    exact LinearMap.ext fun x => congrArg ℓ (hr x)
  · intro ℓ
    exact LinearMap.ext fun x => congrArg ℓ (hr' x)
  · intro ℓ
    apply hf.algHom_ext
    intro x
    rw [hf.toDual_comp_apply]
    change algebraMap R S (ℓ (r x)) = hj.toDual ℓ (r' (f x))
    rw [← hp, hj.toDual_comp_apply]
  · intro ℓ
    apply hj.algHom_ext
    intro x
    rw [hj.toDual_comp_apply]
    change algebraMap R S (ℓ (i x)) = hf.toDual ℓ (i' (j x))
    rw [← hi, hf.toDual_comp_apply]

end Retract


section Cokernel

variable {R S U V U' V' : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup U] [AddCommGroup V] [AddCommGroup U'] [AddCommGroup V']
variable [Module R U] [Module R V] [Module R U'] [Module R V']
variable [Module S U'] [Module S V'] [IsScalarTower R S U'] [IsScalarTower R S V']
variable (d : U →ₗ[R] V) (d' : U' →ₗ[S] V') (u : U →ₗ[R] U') (v : V →ₗ[R] V')
variable (hc : ∀ x, v (d x) = d' (u x))

/-- The induced specialization on cokernels sends a class to the class of its
specialized representative. Commutation with the boundary makes it well defined. -/
def specializeCokernel : (V ⧸ d.range) →ₗ[R] (V' ⧸ d'.range) :=
  d.range.liftQ ((d'.range.mkQ.restrictScalars R).comp v) (by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u x, (hc x).symm⟩)

omit [IsScalarTower R S U'] in
/-- Specialization of a cokernel commutes with projection of an element to its class. -/
theorem specializeCokernel_mk (x : V) :
    specializeCokernel d d' u v hc (d.range.mkQ x) = d'.range.mkQ (v x) := rfl

/-- When the two terms commute with base change, so does the cokernel of their
boundary. Tensor right exactness allows arbitrary specializations. See the
[Stacks Project, Lemma 10.12.10](https://stacks.math.columbia.edu/tag/00DF). -/
theorem isBaseChange_specializeCokernel (hu : IsBaseChange S u) (hv : IsBaseChange S v) :
    IsBaseChange S (specializeCokernel d d' u v hc) :=
  IsBaseChange.of_right_exact S u v _ (LinearMap.ext hc)
    (LinearMap.ext (specializeCokernel_mk d d' u v hc)) hu hv
    (LinearMap.exact_map_mkQ_range d) d.range.mkQ_surjective
    (LinearMap.exact_map_mkQ_range d') d'.range.mkQ_surjective

/-- Under cokernel base change a unit tensor of a class is the class of the
specialized representative. This gives a formula before either quotient is unfolded. -/
theorem specializeCokernel_equiv_mk (hu : IsBaseChange S u) (hv : IsBaseChange S v) (x : V) :
    (isBaseChange_specializeCokernel d d' u v hc hu hv).equiv ((1 : S) ⊗ₜ[R] d.range.mkQ x) =
      d'.range.mkQ (v x) :=
  (IsBaseChange.equiv_tmul (isBaseChange_specializeCokernel d d' u v hc hu hv) 1 _).trans
    ((one_smul S _).trans (specializeCokernel_mk d d' u v hc x))

end Cokernel

end
end UnionCorr.Isospectral
