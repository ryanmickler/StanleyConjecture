import StanleyConj.DolegaGraded
import StanleyConj.DolegaExactTop

/-!
# Exactness of the multiplicity complexes

The contractions of §4 of `notes/macdonald_cumulants/schur_positivity.md` are linear over the ring
of shifts, while the multiplicity spaces of §6 are vector spaces over the ground field. This file
restricts scalars to the ground field and applies `StanleyConj.DolegaGraded`. If the complex is
contractible away from the origin of the shifts and its terms are flat, every projected complex is
exact below the last degree, and the last cokernels are nonzero in finitely many degrees only.
-/

namespace Dolega
noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ]
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)]
  [∀ i, Module (MvPolynomial σ K) (C i)] [∀ i, IsScalarTower K (MvPolynomial σ K) (C i)]
  (d : ∀ i, C i →ₗ[MvPolynomial σ K] C (i + 1))

/-- The cochain differential on the underlying spaces over the ground field. -/
abbrev underlying (i : ℕ) := (d i).restrictScalars K

omit [Fintype σ] in
/-- Restricting scalars preserves boundaries, including the zero subspace
of boundaries in degree zero. -/
theorem underlying_boundaries (i : ℕ) :
    boundaries (underlying d) i = (Exact.boundaries d i).restrictScalars K := by
  cases i <;> rfl

/-- Local contractions and flatness imply exactness over the ground field
in every degree below the number of independent horizontal translations. -/
theorem exactBelow_underlying (hd : Exact.IsComplex d)
    (hf : ∀ i ≤ Fintype.card σ, Module.Flat (MvPolynomial σ K) (C i))
    (hc : Exact.ContractsOffOrigin d) : ExactBelow (underlying d) (Fintype.card σ) := by
  intro i hi
  rw [underlying_boundaries, ← Exact.exact_of_contractsOffOrigin d hd hf hc i hi]
  rfl

/-- The ungraded cokernel is finite over the ground field if the last
term is finite over the shifts and the differential out of it is zero. -/
theorem finite_underlying [Module.Finite (MvPolynomial σ K) (C (Fintype.card σ))]
    (hn : d (Fintype.card σ) = 0) (hc : Exact.ContractsOffOrigin d) :
    FiniteDimensional K (C (Fintype.card σ) ⧸ boundaries (underlying d) (Fintype.card σ)) := by
  rw [underlying_boundaries]
  exact Exact.finite_top_of_variable_powers d _ hn
    (Exact.powerTorsion_of_contractsOffOrigin d hc _ le_rfl)

variable {ι : Type*} {V : ι → ℕ → Type*} [∀ b i, AddCommGroup (V b i)]
  [∀ b i, Module K (V b i)] {δ : ∀ b i, V b i →ₗ[K] V b (i+1)}

/-- All projected complexes are exact below the top, and their top
dimensions have finite support. The homotopies are required only on
localizations of the whole complex away from the shift origin. -/
theorem graded_of_contractions [Module.Finite (MvPolynomial σ K) (C (Fintype.card σ))]
    (G : GradedRetracts (underlying d) δ) (hd : Exact.IsComplex d)
    (hf : ∀ i ≤ Fintype.card σ, Module.Flat (MvPolynomial σ K) (C i))
    (hn : d (Fintype.card σ) = 0) (hc : Exact.ContractsOffOrigin d) :
    (∀ b, ExactBelow (δ b) (Fintype.card σ)) ∧
    (Function.support fun b =>
      Module.finrank K (V b (Fintype.card σ) ⧸ boundaries (δ b) (Fintype.card σ))).Finite := by
  let := finite_underlying d hn hc
  exact ⟨G.exactBelow (exactBelow_underlying d hd hf hc), G.finite_support _⟩

end
end Dolega
