import StanleyConj.DolegaEndpointsReference
import StanleyConj.DolegaRefinementTensor

/-!
# Ring maps from a tensor product that change the base

The scaling in §3 of `notes/macdonald_cumulants/schur_positivity.md` also acts on the shifts, so it
is not linear over their polynomial ring. This file constructs a ring map from a tensor product over
a base ring from ring maps on the factors that agree on the base. In particular, scalings of the
ordered covers of the inputs give a scaling of their tensor product.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical PiTensorProduct Refinement MvPolynomial
open scoped TensorProduct

variable {B S T : Type} [Fintype B] [CommRing S] [CommRing T]

/-- Ring maps on the factors that agree with one ring map on the base give a ring map on the tensor
product. -/
theorem tensor_map (A : B → Type) [∀ i, CommRing (A i)] [∀ i, Algebra S (A i)]
    (b : S →+* T) (f : ∀ i, A i →+* T)
    (h : ∀ i r, f i (algebraMap S (A i) r) = b r) :
    ∃ F : (⨂[S] i, A i) →+* T,
      (∀ r, F (algebraMap S _ r) = b r) ∧
      ∀ i x, F (singleAlgHom (R := S) (A := A) i x) = f i x := by
  let : Algebra S T := b.toAlgebra
  let g : ∀ i, A i →ₐ[S] T := fun i => { (f i) with commutes' := h i }
  let m : MultilinearMap S A T :=
    (MultilinearMap.mkPiAlgebra S B T).compLinearMap fun i => (g i).toLinearMap
  have hm (x : ∀ i, A i) : m x = ∏ i, f i (x i) := rfl
  let F := liftAlgHom m (by simp [hm]) (by
    intro x y
    simp [hm, Finset.prod_mul_distrib])
  refine ⟨F.toRingHom, F.commutes, fun i x => ?_⟩
  change F (tprod S (MonoidHom.mulSingle A i x)) = _
  have he (v) : F (tprod S v) = ∏ j, f j (v j) := by
    change lift m (tprod S v) = _
    rw [lift.tprod, hm]
  rw [he, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj]
  · simp

variable {σ L : Type} {b : L → B} (F : Blocks (MvPolynomial σ ℂ) b)

/-- Scalings of the factors that agree on the shifts give a scaling of the tensor product. -/
theorem reference_of_blocks (z : Fin 2 → ℂ) (s : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hs : ∀ i, s (X i) = C (z 0) * X i)
    (g : ∀ i, (Plane (MvPolynomial σ ℂ) {l // b l = i} ⧸ F i) →+*
      (Plane (MvPolynomial σ ℂ) {l // b l = i} ⧸ F i))
    (hg : ∀ i r, g i (Ideal.Quotient.mk _ (C r)) = Ideal.Quotient.mk _ (C (s r)))
    (hx : ∀ i v, g i (Ideal.Quotient.mk _ (X v)) =
      Ideal.Quotient.mk _ (C (C (z v.2)) * X v)) :
    Nonempty (Reference z σ (coordinate F)) := by
  let A := fun i => Plane (MvPolynomial σ ℂ) {l // b l = i} ⧸ F i
  let j (i) := singleAlgHom (R := MvPolynomial σ ℂ) (A := A) i
  let a := (Algebra.ofId (MvPolynomial σ ℂ) (Tensor F)).toRingHom
  have h (i) (r : MvPolynomial σ ℂ) :
      j i (Ideal.Quotient.mk (F i) (C r)) = a r := (j i).commutes r
  obtain ⟨p, hp, hj⟩ := tensor_map (T := Tensor F) (S := MvPolynomial σ ℂ) A (a.comp s.toRingHom)
    (fun i => (j i).toRingHom.comp (g i)) (by
      intro i r
      change j i (g i (Ideal.Quotient.mk _ (C r))) = a (s r)
      rw [hg, h])
  have e (r) : p (a r) = a (s r) := hp r
  refine ⟨⟨p, ?_, ?_, ?_⟩⟩
  · intro r
    change p (a (C r)) = a (C r)
    rw [e, show s (C r) = C r from s.commutes r]
  · intro i
    change p (a (X i)) = a (C (z 0)) * a (X i)
    rw [e, hs, map_mul]
  · rintro ⟨l, d⟩
    let v : {k // b k = b l} × Fin 2 := (⟨l, rfl⟩, d)
    change p (j (b l) (Ideal.Quotient.mk _ (X v))) =
      a (C (z d)) * j (b l) (Ideal.Quotient.mk _ (X v))
    have ej (i) (x : A i) : p (j i x) = j i (g i x) := hj i x
    rw [ej, hx, map_mul, map_mul, h]

end
end Dolega.Endpoints
