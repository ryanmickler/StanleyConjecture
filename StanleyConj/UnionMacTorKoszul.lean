import StanleyConj.UnionKoszulContraction
import StanleyConj.UnionKoszulBaseChange
import StanleyConj.UnionMacTorWeights
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Koszul Tor of an affine cone at the origin

Let P be the polynomial algebra on V and B = P/I. We use the Koszul
definition of Tor against the origin. In m variables its term of homological
degree m − n is Altⁿ(V,B) ⊗ det V. The determinant is a line with a chosen
basis. Its action will enter in the equivariant construction. In these
coordinates contraction on exterior powers becomes the cochain differential
given by multiplication by the variables.

The complex has finite terms over P. Inserting a coordinate vector exhibits
multiplication by its variable as null-homotopic, so homology is finite over ℂ.
-/

open Module MvPolynomial UnionCorr.Isospectral
namespace UnionCorr.ConeTor
noncomputable section

variable {σ : Type} (I : Ideal (MvPolynomial σ ℂ))
local notation "P" => MvPolynomial σ ℂ
local notation "B" => (P ⧸ I)

/-- The Koszul term in cohomological degree n, using the coordinate volume form. -/
abbrev Cochain (n : ℕ) := (σ →₀ ℂ) [⋀^Fin n]→ₗ[ℂ] B

/-- A linear form in the coordinates, evaluated in the quotient. -/
def coord : (σ →₀ ℂ) →ₗ[ℂ] B :=
  Finsupp.linearCombination ℂ (fun i => Ideal.Quotient.mk I (X i))

/-- Multiplication by a linear form on the cone. -/
def operators : (σ →₀ ℂ) →ₗ[ℂ] End ℂ B :=
  (LinearMap.mul ℂ B).comp (coord I)

/-- The Koszul differential for multiplication by the coordinates. -/
def d (n : ℕ) : Cochain I n →ₗ[ℂ] Cochain I (n+1) :=
  koszulCochainDifferential (operators I) n

/-- Cycles in degree n. -/
def cycles (n : ℕ) := LinearMap.ker (d I n)

/-- Boundaries in degree n, including the zero subspace at the left endpoint. -/
def boundaries : (n : ℕ) → Submodule ℂ (Cochain I n)
  | 0 => ⊥
  | n+1 => LinearMap.range (d I n)

/-- Commutativity of the coordinate operators makes every boundary a cycle. -/
theorem bd_le (n : ℕ) : boundaries I n ≤ cycles I n := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    apply LinearMap.range_le_ker_iff.mpr
    apply koszulCochainDifferential_sq
    intro x y
    ext v
    exact mul_left_comm (coord I x) (coord I y) v

/-- Boundaries viewed inside the cycles. -/
def cycleRelations (n : ℕ) : Submodule ℂ (cycles I n) := (boundaries I n).comap (cycles I n).subtype


section
variable (V : Type) [AddCommGroup V] [Module ℂ V] (p : Submodule ℂ V)

/-- The quotient of a complex vector space by a subspace. -/
abbrev Factor := V ⧸ p

/-- The canonical projection to the quotient. -/
def proj : V →ₗ[ℂ] Factor V p := p.mkQ

/-- Every quotient class has a representative. -/
theorem proj_surj : Function.Surjective (proj V p) := p.mkQ_surjective

/-- The kernel of the quotient projection is the subspace. -/
theorem proj_zero (x : V) : proj V p x = 0 ↔ x ∈ p := by
  rw [← LinearMap.mem_ker, proj, Submodule.ker_mkQ]
end

/-- Homology of the coordinate Koszul complex in cohomological indexing. -/
abbrev Homology (n : ℕ) := Factor (cycles I n) (cycleRelations I n)

/-- The canonical projection of cycles onto homology. -/
abbrev projection (n : ℕ) := proj (cycles I n) (cycleRelations I n)

variable [Fintype σ]

/-- Coordinates of an alternating form on increasing tuples of basis vectors. -/
def coefficients [LinearOrder σ] (n : ℕ) :
    Cochain I n ≃ₗ[ℂ] (Set.powersetCard σ n → B) :=
  exteriorPower.alternatingMapLinearEquiv.trans
    (((Finsupp.basisSingleOne : Basis σ ℂ (σ →₀ ℂ)).exteriorPower n).constr ℂ).symm

omit [Fintype σ] in
/-- Each exterior coefficient is a single evaluation of the form. -/
theorem coefficients_apply [LinearOrder σ] {n : ℕ} (a : Cochain I n)
    (s : Set.powersetCard σ n) :
    coefficients I n a s = a (fun j => Finsupp.single (s.val.orderEmbOfFin s.property j) 1) := by
  simp [coefficients, exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- There are no exterior coefficients above the ambient dimension. -/
theorem above_card {n : ℕ} (h : Fintype.card σ < n) (a : Cochain I n) : a = 0 := by
  apply (Finsupp.basisSingleOne : Basis σ ℂ (σ →₀ ℂ)).ext_alternating
  intro v hv
  have := Fintype.card_le_of_injective v hv
  simp only [Fintype.card_fin] at this
  omega

end
end UnionCorr.ConeTor
