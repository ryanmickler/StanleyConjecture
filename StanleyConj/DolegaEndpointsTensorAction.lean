import StanleyConj.DolegaEndpointsSpecialization
import StanleyConj.DolegaEndpointsEvaluation

/-!
# The action on a tensor product of fibres

Let a permutation of the labels preserve every block. This file shows that the scaling and the
permutation act on the tensor product of the fibres of the blocks as the tensor product of their
actions on the blocks. This is used for the component of a fixed allocation in (3) of
`notes/macdonald_cumulants/schur_positivity.md` at the origin.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical Refinement PiTensorProduct MvPolynomial Equiv
open scoped TensorProduct

variable {B L σ : Type}

/-- The tensor product of algebra automorphisms. -/
def tensorAction {A : B → Type} [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
    (g : ∀ i, A i ≃ₐ[ℂ] A i) : (⨂[ℂ] i, A i) →ₐ[ℂ] (⨂[ℂ] i, A i) :=
  liftAlgHom ((tprod ℂ).compLinearMap fun i => (g i).toLinearMap)
    (by
      change tprod ℂ (fun i => g i 1) = _
      simp only [map_one]
      rfl)
    (by
      intro x y
      change tprod ℂ (fun i => g i (x i * y i)) =
        tprod ℂ (fun i => g i (x i)) * tprod ℂ (fun i => g i (y i))
      rw [tprod_mul_tprod]
      apply congrArg (tprod ℂ)
      funext i
      exact map_mul _ _ _)

/-- It commutes with the inclusions of the factors. -/
theorem tensorAction_single {A : B → Type} [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
    (g : ∀ i, A i ≃ₐ[ℂ] A i) (i : B) (x : A i) :
    tensorAction g (singleAlgHom (R := ℂ) (A := A) i x) =
      singleAlgHom (R := ℂ) (A := A) i (g i x) := by
  change PiTensorProduct.map (fun i => (g i).toLinearMap)
    (tprod ℂ (Pi.mulSingle i x)) = tprod ℂ (Pi.mulSingle i (g i x))
  rw [PiTensorProduct.map_tprod]
  apply congrArg (tprod ℂ)
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.mulSingle_eq_of_ne h]

variable {b : L → B} (F : Blocks ℂ b)

/-- The algebra of one block over the complex numbers. -/
abbrev BlockRing (i : B) := Plane ℂ {l // b l = i} ⧸ F i

variable (g : ∀ i, BlockRing F i ≃ₐ[ℂ] BlockRing F i) (z : Fin 2 → ℂ) (k : Perm L)
  (h : ∀ l, b (k l) = b l)
  (hg : ∀ i (v : {l // b l = i} × Fin 2), g i (Ideal.Quotient.mk _ (X v)) =
    z v.2 • Ideal.Quotient.mk (F i) (X (⟨k v.1, (h v.1).trans v.1.property⟩, v.2)))

include hg in
/-- It scales the coordinates and renames the labels by k. -/
theorem tensorAction_coordinate (v : L × Fin 2) :
    tensorAction g (coordinate F v) = z v.2 • coordinate F (k v.1, v.2) := by
  let i := b v.1
  let w : {l // b l = i} × Fin 2 := (⟨v.1, rfl⟩, v.2)
  let w' : {l // b l = i} × Fin 2 := (⟨k v.1, h v.1⟩, v.2)
  change tensorAction g (coordinate F (w.1.val, w.2)) =
    z v.2 • coordinate F (w'.1.val, w'.2)
  rw [coordinate_block F i w, coordinate_block F i w', tensorAction_single, hg, map_smul]

/-- The value of a polynomial over the ring of shifts in the tensor product at the origin. -/
def atTensor (σ : Type) : Plane (MvPolynomial σ ℂ) L →+* Tensor F :=
  (aeval (R := ℂ) (coordinate F)).toRingHom.comp (MvPolynomial.map (originMap σ))

/-- The value of a coefficient is its value at the origin. -/
theorem atTensor_C (r : MvPolynomial σ ℂ) :
    atTensor F σ (C r) = Algebra.ofId ℂ (Tensor F) (originMap σ r) := by
  simp [atTensor, Algebra.ofId]

/-- The value of a coordinate. -/
theorem atTensor_X (v) : atTensor F σ (X v) = coordinate F v := by
  simp [atTensor]

include hg in
/-- Setting the shifts to zero commutes with the actions of the scaling and k. -/
theorem atTensor_transform (p : Plane (MvPolynomial σ ℂ) L) :
    atTensor F σ (Reference.transform z σ k p) = tensorAction g (atTensor F σ p) := by
  induction p using MvPolynomial.induction_on with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    apply congrArg (fun r => tensorAction g (atTensor F σ p) * r)
    rw [Reference.transform, eval₂Hom_X', map_mul, atTensor_C, originMap_C,
      atTensor_X, atTensor_X, tensorAction_coordinate F g z k h hg]
    exact (Algebra.smul_def (R := ℂ) (A := Tensor F) _ _).symm
  | C r =>
    have e : originMap σ ((aeval (fun i : σ => C (z 0) * X i)) r) = originMap σ r := by
      induction r using MvPolynomial.induction_on with
      | C c => rw [aeval_C]; rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, originMap_X, mul_zero,
          map_mul, originMap_X]
    rw [Reference.transform, eval₂Hom_C, RingHom.comp_apply, atTensor_C, atTensor_C,
      show (tensorAction g) (Algebra.ofId ℂ (Tensor F) _) = _ from (tensorAction g).commutes _]
    exact congrArg (Algebra.ofId ℂ (Tensor F)) e

end
end Dolega.Endpoints
