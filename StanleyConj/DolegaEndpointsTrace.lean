import StanleyConj.DolegaEndpointsOrigin

/-!
# Traces on the fibre at the origin of a product

This file proves that the trace of an operator on the fibre of a product of modules at the origin is
the sum of the traces of its diagonal parts. The operator need not preserve the factors. It is
applied to the product over allocations in (3) of `notes/macdonald_cumulants/schur_positivity.md`.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical Module

variable (σ : Type) [Fintype σ]

/-- The fibre at the origin of a module over the ring of shifts, as a complex vector space. -/
abbrev Reduced (M : Type) [AddCommGroup M] [Module (MvPolynomial σ ℂ) M] :=
  let _ := Module.restrictScalars ℂ (MvPolynomial σ ℂ) M
  let _ := IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) M
  Origin σ M

/-- The map from a module to its fibre at the origin. -/
def reduce {M : Type} [AddCommGroup M] [Module (MvPolynomial σ ℂ) M] (x : M) :
    Reduced σ M := by
  let _ := Module.restrictScalars ℂ (MvPolynomial σ ℂ) M
  let _ := IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) M
  exact atZero σ M x

/-- This map is surjective. -/
theorem reduce_surjective (M : Type) [AddCommGroup M] [Module (MvPolynomial σ ℂ) M] :
    Function.Surjective (reduce σ (M := M)) := by
  let _ := Module.restrictScalars ℂ (MvPolynomial σ ℂ) M
  let _ := IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) M
  exact (relations σ M).mkQ_surjective

/-- The fibre at the origin of a finite module is finite-dimensional. -/
theorem finite_reduced (M : Type) [AddCommGroup M] [Module (MvPolynomial σ ℂ) M]
    [Module.Finite (MvPolynomial σ ℂ) M] : FiniteDimensional ℂ (Reduced σ M) := by
  let _ := Module.restrictScalars ℂ (MvPolynomial σ ℂ) M
  let _ := IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) M
  exact finite_origin σ M

variable {M N : Type} [AddCommGroup M] [Module (MvPolynomial σ ℂ) M]
  [AddCommGroup N] [Module (MvPolynomial σ ℂ) N]

/-- The map of the fibres at the origin given by a linear map over the ring of shifts. -/
def induced (f : M →ₗ[MvPolynomial σ ℂ] N) : Reduced σ M →ₗ[ℂ] Reduced σ N := by
  let _ := Module.restrictScalars ℂ (MvPolynomial σ ℂ) M
  let _ := IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) M
  let _ := Module.restrictScalars ℂ (MvPolynomial σ ℂ) N
  let _ := IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) N
  refine (relations σ M).mapQ (relations σ N) (f.restrictScalars ℂ) ?_
  intro x hx
  change f x ∈ killed N (Finset.univ : Finset σ)
  have h : (killed M (Finset.univ : Finset σ)).map f ≤ killed N (Finset.univ : Finset σ) := by
    rw [killed, killed, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact h (Submodule.mem_map_of_mem hx)

/-- It commutes with the maps to the fibres. -/
theorem induced_reduce (f : M →ₗ[MvPolynomial σ ℂ] N) (x : M) :
    induced σ f (reduce σ x) = reduce σ (f x) := rfl

variable {B : Type} (A : B → Type) [∀ i, AddCommGroup (A i)]
    [∀ i, Module (MvPolynomial σ ℂ) (A i)]

/-- The part of an operator on the fibre of a product that maps the fibre of the factor i to itself.
-/
def diagonal (T : End ℂ (Reduced σ (∀ i, A i))) (i : B) : End ℂ (Reduced σ (A i)) :=
  (induced σ (LinearMap.proj i)).comp (T.comp (induced σ (LinearMap.single _ A i)))

/-- The trace of an operator on the fibre of a product is the sum of the traces of its diagonal
parts. -/
theorem trace_diagonal [Fintype B] [∀ i, Module.Finite (MvPolynomial σ ℂ) (A i)]
    (T : End ℂ (Reduced σ (∀ i, A i))) :
    LinearMap.trace ℂ _ T = ∑ i, LinearMap.trace ℂ _ (diagonal σ A T i) := by
  let j (i : B) : Reduced σ (A i) →ₗ[ℂ] Reduced σ (∀ i, A i) := induced σ (LinearMap.single _ A i)
  let p (i : B) : Reduced σ (∀ i, A i) →ₗ[ℂ] Reduced σ (A i) := induced σ (LinearMap.proj i)
  have e : T = ∑ i, (T.comp (j i)).comp (p i) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := reduce_surjective σ (∀ i, A i) y
    rw [LinearMap.sum_apply]
    change T (reduce σ x) = ∑ i, T (reduce σ (Pi.single i (x i)))
    rw [← map_sum]
    let _ := Module.restrictScalars ℂ (MvPolynomial σ ℂ) (∀ i, A i)
    let _ := IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) (∀ i, A i)
    change T (atZero σ _ x) = T (∑ i, atZero σ _ (Pi.single i (x i)))
    rw [← map_sum, Finset.univ_sum_single]
  have := finite_reduced σ (∀ i, A i)
  conv_lhs => rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := finite_reduced σ (A i)
  exact LinearMap.trace_comp_comm' (p i) (T.comp (j i))

end
end Dolega.Endpoints
