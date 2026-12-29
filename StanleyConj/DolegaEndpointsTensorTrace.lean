import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# The trace of a tensor product of operators

The trace of a tensor product of finitely many operators on finite-dimensional complex vector spaces
is the product of their traces. The empty tensor product has trace one.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical Module PiTensorProduct
open scoped TensorProduct

variable {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]

/-- If an isomorphism commutes with a tensor product of operators and another operator on pure
tensors, the two operators have the same trace. -/
theorem trace_on_pure {N : Type} [AddCommGroup N] [Module ℂ N]
    (f : ∀ i, End ℂ (A i)) (e : (⨂[ℂ] i, A i) ≃ₗ[ℂ] N) (g : End ℂ N)
    (h : ∀ x : ∀ i, A i, e (tprod ℂ fun i => f i (x i)) = g (e (tprod ℂ x))) :
    LinearMap.trace ℂ _ (PiTensorProduct.map f) = LinearMap.trace ℂ _ g := by
  have he : e.toLinearMap.comp (PiTensorProduct.map f) = g.comp e.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change e (PiTensorProduct.map f (tprod ℂ x)) = g (e (tprod ℂ x))
    rw [map_tprod]
    exact h x
  rw [← LinearMap.trace_conj' (N := N) (PiTensorProduct.map f) e]
  have hc : e.conj (PiTensorProduct.map f) = g := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change e (PiTensorProduct.map f (e.symm (e x))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun he x
  rw [hc]

/-- The trace of a tensor product of operators is the product of their traces. -/
theorem trace_piTensorProduct [Fintype I] [∀ i, FiniteDimensional ℂ (A i)]
    (f : ∀ i, End ℂ (A i)) :
    LinearMap.trace ℂ _ (PiTensorProduct.map f) = ∏ i, LinearMap.trace ℂ _ (f i) := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ (B : J → Type) [∀ j, AddCommGroup (B j)] [∀ j, Module ℂ (B j)]
      [∀ j, FiniteDimensional ℂ (B j)] (g : ∀ j, End ℂ (B j)),
      LinearMap.trace ℂ _ (PiTensorProduct.map g) = ∏ j, LinearMap.trace ℂ _ (g j))
    ?_ ?_ ?_ I A f
  · intro J K _ e ih B _ _ _ g
    let _ := Fintype.ofEquiv K e.symm
    refine Eq.trans (trace_on_pure g (reindex ℂ B e.symm)
      (PiTensorProduct.map (fun j => g (e j))) (fun x => by simp)) ?_
    exact (ih (fun j => B (e j)) (fun j => g (e j))).trans
      (e.prod_comp (fun j => LinearMap.trace ℂ _ (g j)))
  · intro B _ _ _ g
    refine Eq.trans (trace_on_pure g (isEmptyEquiv _) (LinearMap.id : End ℂ ℂ)
      (fun x => by simp)) ?_
    simp
  · intro J _ ih B _ _ _ g
    let e : Option J ≃ J ⊕ Unit := Equiv.optionEquivSumPUnit J
    let D := fun j => B (e.symm j)
    let E := (reindex ℂ B e).trans (tmulEquivDep ℂ D).symm
    let F := PiTensorProduct.map (fun j : J => g (some j))
    let G := PiTensorProduct.map (fun _ : Unit => g none)
    refine Eq.trans (trace_on_pure g E (TensorProduct.map F G) ?_) ?_
    · intro x
      simp only [E, LinearEquiv.trans_apply, reindex_tprod, tmulEquivDep_symm_apply]
      change _ = (TensorProduct.map F G)
        (tprod ℂ (fun j : J => x (some j)) ⊗ₜ[ℂ] tprod ℂ (fun _ : Unit => x none))
      simp only [F, G, TensorProduct.map_tmul, map_tprod]
      rfl
    · have hg : LinearMap.trace ℂ _ G = LinearMap.trace ℂ _ (g none) :=
        trace_on_pure (fun _ : Unit => g none) (subsingletonEquiv ()) (g none) (fun x => by simp)
      refine (LinearMap.trace_tensorProduct' F G).trans ?_
      rw [hg, Fintype.prod_option, mul_comm (LinearMap.trace ℂ _ (g none))]
      exact congrArg (fun v => v * LinearMap.trace ℂ _ (g none))
        (ih (fun j => B (some j)) (fun j => g (some j)))

end
end Dolega.Endpoints
