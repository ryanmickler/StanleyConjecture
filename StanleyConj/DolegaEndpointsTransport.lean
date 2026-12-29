import StanleyConj.DolegaEndpointsTrace
import StanleyConj.DolegaEndpointsTensorAction

/-!
# The trace on the component of an allocation as a trace on a tensor product

This file identifies the fibre at the origin of the component of an allocation in (3) of
`notes/macdonald_cumulants/schur_positivity.md` with the tensor product of the fibres of its blocks.
Under this isomorphism the joint action of the scaling and a permutation that fixes the allocation
is the tensor product of the actions on the blocks. The two traces are therefore equal.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical Refinement MvPolynomial Equiv
open scoped TensorProduct

variable {σ L B : Type} [Fintype σ]
    {J : Ideal (Plane (MvPolynomial σ ℂ) L)} {K : Ideal (Plane ℂ L)}

/-- The fibre at the origin of a quotient by J is the quotient by the ideal of J with the shifts set
to zero. -/
theorem reduced_equiv (h : J.map (MvPolynomial.map (originMap σ)) = K) :
    ∃ e : Reduced σ (Plane (MvPolynomial σ ℂ) L ⧸ J) ≃ₗ[ℂ] (Plane ℂ L ⧸ K),
      ∀ p, e (reduce σ (Ideal.Quotient.mk J p)) =
        Ideal.Quotient.mk K (MvPolynomial.map (originMap σ) p) := by
  let M := Plane (MvPolynomial σ ℂ) L ⧸ J
  let _ := Module.restrictScalars ℂ (MvPolynomial σ ℂ) M
  let _ := IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) M
  let f : M →ₗ[ℂ] (Plane ℂ L ⧸ K) := {
    toFun := specializeMap J K h
    map_add' := map_add _
    map_smul' r x := by
      change specializeMap J K h ((C r : MvPolynomial σ ℂ) • x) =
        r • specializeMap J K h x
      rw [Algebra.smul_def (R := MvPolynomial σ ℂ)
        (A := Plane (MvPolynomial σ ℂ) L ⧸ J), map_mul,
        Algebra.smul_def (R := ℂ) (A := Plane ℂ L ⧸ K)]
      change specializeMap J K h (Ideal.Quotient.mk J (C (C r))) * _ =
        Ideal.Quotient.mk K (C r) * _
      rw [specializeMap_mk, MvPolynomial.map_C, originMap_C] }
  have hk : relations σ M = f.ker :=
    Submodule.ext fun x => (specializeMap_zero_iff J K h x).symm
  refine ⟨(Submodule.quotEquivOfEq _ _ hk).trans
    (f.quotKerEquivOfSurjective (specializeMap_surj J K h)), fun p => ?_⟩
  rw [LinearEquiv.trans_apply]
  change f.quotKerEquivOfSurjective _ (Submodule.quotEquivOfEq _ _ hk
    (Submodule.Quotient.mk (Ideal.Quotient.mk J p))) = _
  rw [Submodule.quotEquivOfEq_mk]
  rfl

variable [Fintype B] {b : L → B} (F : Blocks ℂ b)

/-- If this ideal is the ideal of a tensor product, the fibre at the origin is the tensor product.
-/
theorem tensor_reduced_equiv (h : J.map (MvPolynomial.map (originMap σ)) = tensorIdeal F) :
    ∃ e : Reduced σ (Plane (MvPolynomial σ ℂ) L ⧸ J) ≃ₗ[ℂ] Tensor F,
      ∀ p, e (reduce σ (Ideal.Quotient.mk J p)) = atTensor F σ p := by
  obtain ⟨e, he⟩ := reduced_equiv h
  refine ⟨e.trans (tensorEquiv F).toLinearEquiv, fun p => ?_⟩
  rw [LinearEquiv.trans_apply, he]
  exact tensorEquiv_mk F _

/-- The trace on the fibre at the origin of the operator that scales the variables and renames the
labels is the trace of the tensor product of the actions on the blocks. -/
theorem trace_as_tensor
    (h : J.map (MvPolynomial.map (originMap σ)) = tensorIdeal F)
    (T : Module.End ℂ (Reduced σ (Plane (MvPolynomial σ ℂ) L ⧸ J)))
    (z : Fin 2 → ℂ) (k : Perm L) (hk : ∀ l, b (k l) = b l)
    (hT : ∀ p, T (reduce σ (Ideal.Quotient.mk J p)) =
      reduce σ (Ideal.Quotient.mk J (Reference.transform z σ k p)))
    (g : ∀ i, BlockRing F i ≃ₐ[ℂ] BlockRing F i)
    (hg : ∀ i (v : {l // b l = i} × Fin 2), g i (Ideal.Quotient.mk _ (X v)) =
      z v.2 • Ideal.Quotient.mk (F i) (X (⟨k v.1, (hk v.1).trans v.1.property⟩, v.2))) :
    LinearMap.trace ℂ _ T =
      LinearMap.trace ℂ _ (PiTensorProduct.map fun i => (g i).toLinearMap) := by
  obtain ⟨e, he⟩ := tensor_reduced_equiv F h
  have hc : e.conj T = (tensorAction g).toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨x, rfl⟩ := reduce_surjective σ _ x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change e (T (e.symm (e _))) = tensorAction g (e _)
    rw [LinearEquiv.symm_apply_apply, hT, he, he]
    exact atTensor_transform F g z k hk hg p
  rw [← LinearMap.trace_conj' (N := Tensor F) T e, hc]
  rfl

end
end Dolega.Endpoints
