import StanleyConj.UnionBlockCochains
import StanleyConj.UnionKoszulContraction
import Mathlib.LinearAlgebra.Contraction

/-!
# Duality for the coefficient of the ordered Koszul complex

We use the argument at the two ends of the ordered complex from the
unpublished working note *Finite intersections and duality for the
Macdonald pairing*, §2, Proposition 2 (13 December 2026), listed in
`notes/grojnowski_union/gorenstein.md`.
After choosing bases of the two value lines, their characters on the
block group must agree. We work on the residue fibre throughout.
-/

open MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K M N G : Type} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K M]
  (B : M ≃ₗ[K] Module.Dual K M) (C : N ≃ₗ[K] Module.Dual K N)

local notation "E" => (M →ₗ[K] N)

/-- The dual of the coefficient Hom identifies with that Hom when both
modules have perfect pairings. Only the source needs to be finite. -/
def coefficientDuality : Module.Dual K E ≃ₗ[K] E :=
  (dualTensorHomEquiv K M N).dualMap.trans
    ((TensorProduct.lift.equiv (.id K) (Module.Dual K M) N K).symm.trans
      (B.symm.arrowCongr C.symm))

/-- The map corresponding to a functional is determined by testing it
on rank-one operators using the source pairing. -/
theorem coefficientDuality_apply (F : Module.Dual K E) (x : M) (y : N) :
    C (coefficientDuality B C F x) y = F ((B x).smulRight y) := by
  change C (C.symm _) y = _
  rw [C.apply_symm_apply]
  rfl

variable [Group G] (U : Representation K G M) (W : Representation K G N)

/-- The two value-line characters cancel on Hom. Consequently a functional
invariant under simultaneous conjugation gives precisely an equivariant map. -/
theorem coefficientDuality_equivariant_iff (χ : G → Kˣ)
    (hB : ∀ g x y, B (U g x) (U g y) = (χ g : K) * B x y)
    (hC : ∀ g x y, C (W g x) (W g y) = (χ g : K) * C x y)
    (F : Module.Dual K E) :
    (∀ g a, F (Representation.linHom U W g a) = F a) ↔
      ∀ g x, coefficientDuality B C F (U g x) = W g (coefficientDuality B C F x) := by
  let ρ := Representation.linHom U W
  have test (g : G) (x : M) (y : N) :
      (B (U g x)).smulRight (W g y) = (χ g : K) • ρ g ((B x).smulRight y) := by
    apply LinearMap.ext
    intro z
    change B (U g x) z • W g y = (χ g : K) • W g (B x (U g⁻¹ z) • y)
    have h := hB g x (U g⁻¹ z)
    rw [Representation.self_inv_apply] at h
    rw [h, mul_smul, map_smul]
  constructor
  · intro h g x
    apply C.injective
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := (show Function.Surjective (W g) from fun w =>
      ⟨W g⁻¹ w, W.self_inv_apply g w⟩) z
    rw [hC, coefficientDuality_apply, coefficientDuality_apply, test, map_smul, smul_eq_mul]
    exact congrArg ((χ g : K) * ·) (h g _)
  · intro h g
    suffices he : F.comp (ρ g) = F from fun a => LinearMap.congr_fun he a
    apply (coefficientDuality B C).injective
    apply LinearMap.ext
    intro x
    apply C.injective
    apply LinearMap.ext
    intro y
    have t := congrArg (fun z => C z (W g y)) (h g x)
    rw [hC, coefficientDuality_apply, coefficientDuality_apply, test, map_smul, smul_eq_mul] at t
    rw [coefficientDuality_apply, coefficientDuality_apply]
    exact mul_left_cancel₀ (χ g).ne_zero t

section Coordinates
variable {σ : Type} [Module (MvPolynomial σ K) M] [Module (MvPolynomial σ K) N]
  [IsScalarTower K (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) N]
local notation "A" => MvPolynomial σ K
local notation "D" => coordinateKoszulAction (σ := σ) (R := K) M N

/-- When the two multiplication actions are self-adjoint, killing all
coordinate differences on the dual is equivalent to polynomial linearity
of the corresponding Hom. This tests the entire top boundary. -/
theorem coefficientDuality_linear_iff
    (hB : ∀ (f : A) x y, B (f • x) y = B x (f • y))
    (hC : ∀ (f : A) x y, C (f • x) y = C x (f • y))
    (F : Module.Dual K E) :
    (∀ v a, F (D v a) = 0) ↔
      ∀ (f : A) x, coefficientDuality B C F (f • x) = f • coefficientDuality B C F x := by
  let P := Finsupp.linearCombination K (X : σ → A)
  have test (v : σ →₀ K) (x : M) (y : N) :
      C (coefficientDuality B C (F.comp (D v)) x) y =
        C (P v • coefficientDuality B C F x) y - C (coefficientDuality B C F (P v • x)) y := by
    have h : D v ((B x).smulRight y) =
        (B x).smulRight (P v • y) - (B (P v • x)).smulRight y := by
      apply LinearMap.ext
      intro z
      change P v • (B x z • y) - B x (P v • z) • y =
        B x z • (P v • y) - B (P v • x) z • y
      rw [hB, smul_comm (P v)]
    rw [hC, coefficientDuality_apply, coefficientDuality_apply, coefficientDuality_apply,
      LinearMap.comp_apply, h, map_sub]
  constructor
  · intro h
    apply (mem_ker_coordinateKoszulD₀_iff (σ := σ) M N _).mp
    rw [LinearMap.mem_ker]
    funext i
    apply LinearMap.ext
    intro x
    have hx : coefficientDuality B C F ((X i : A) • x) = (X i : A) • coefficientDuality B C F x := by
      apply C.injective
      apply LinearMap.ext
      intro y
      have t := test (Finsupp.single i 1) x y
      rw [show F.comp (D (Finsupp.single i 1)) = 0 from LinearMap.ext (h _),
        map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] at t
      simpa [P] using (sub_eq_zero.mp t.symm).symm
    exact sub_eq_zero.mpr hx.symm
  · intro h v
    suffices he : F.comp (D v) = 0 from fun a => LinearMap.congr_fun he a
    apply (coefficientDuality B C).injective
    apply LinearMap.ext
    intro x
    apply C.injective
    apply LinearMap.ext
    intro y
    rw [test, h, sub_self, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end Coordinates
end
end UnionCorr.Isospectral
