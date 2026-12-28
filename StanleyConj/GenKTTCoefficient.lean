import StanleyConj.GenKTTAction
import StanleyConj.GenKTTNormalization
import StanleyConj.GenKTTProduct

/-!
# Geometric KTT and the equivariant Macdonald coefficient

This file proves the product formula (2) of `notes/geometric_ktt/gktt_weights.md` as an identity
of characters, starting from the simultaneous coordinates of (1). Let `D` be a `Refinement`, that
is, a pair of compatible gradings of the two child cones by one character lattice. Then `D.parent`
is a grading of the cone of `T` by the same lattice. For each lattice weight, the coefficient in
the equivariant Macdonald coefficient `G_T` is `t^Δ` times the coefficient in the product
`G_A G_B` (`equivariantMacPair_split`).

No torus element is substituted here, and the dilation degree is kept. `GenKTTEvaluation`
evaluates the identity and obtains the corrections `γ_A` and `γ_B`.
-/

open MvPolynomial Geo SymFun

noncomputable section
namespace UnionCorr.KTT.SplitCoordinates

variable {T A B : Triple} {S : SplitCoordinates T A B} {L : Type}

/-- The ideal of the cone of `T` is the ideal of the product of the cones of `A` and `B` after
renaming the variables along the inverse of `join`. -/
theorem parent_equations (S : SplitCoordinates T A B) :
    S.parent.coneIdeal =
      (prodIdeal S.left.coneIdeal S.right.coneIdeal).comap (rename S.join.symm) := by
  rw [← S.equations]
  ext f
  simp [Ideal.mem_comap, rename_rename]

namespace Refinement

variable (D : S.Refinement L)

/-- The grading of the cone of `T` given by a refinement. A coordinate of `T` has the lattice
weight of the matching coordinate of `A` or `B`. The map `D.physical` sends these lattice
weights to the plane weights of `T`. -/
def parent : ConeGrading S.parent L where
  weight i := Sum.elim D.left.weight D.right.weight (S.join.symm i)
  homogeneous := by
    classical
    rw [S.parent_equations]
    exact KPolyFinite.isHomogeneousIdeal_comap_rename S.join.symm _ _
      (isHomogeneousIdeal_prodIdeal _ _ _ _ D.left.homogeneous D.right.homogeneous)
  physical := D.physical
  restrict_weight := by
    intro i
    obtain ⟨j, rfl⟩ := S.join.surjective i
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl k => exact D.left_eq k
    | inr k => exact D.right_eq k

/-- When the coordinates of `T` are indexed by those of `A` and `B`, their lattice weights are
the lattice weights of the children. -/
theorem parent_weight :
    (fun i => D.parent.weight (S.join i)) = Sum.elim D.left.weight D.right.weight := by
  funext i
  simp [parent]

/-- The K-polynomial of the cone of `T`, as a character of the lattice torus, is the product of
the K-polynomials of the cones of `A` and `B`. The statement is written for coefficients: the
coefficient of `γ` is the convolution of the coefficients of the children. The dilation degree
makes the grading positive, which ensures finiteness although some plane weights are negative. -/
theorem geometricKCharacter_split (γ : L →₀ ℤ) :
    geometricKCharacter D.parent γ =
      ∑ᶠ α, geometricKCharacter D.left α * geometricKCharacter D.right (γ - α) := by
  classical
  rw [geometricKCharacter_apply, ← Window.kPoly_comap_renameEquiv S.join, D.parent_weight,
    S.equations]
  apply kPoly_prodIdeal _ _ _ _ _ D.left.homogeneous D.right.homogeneous
  rw [← D.parent_weight]
  obtain ⟨f, hf⟩ := D.parent.positive
  exact ⟨f, fun i => hf (S.join i)⟩

/-- Suppose the signed monomial of Claim K for `T` is `m` times the product of those for `A`
and `B`, and that in each triple the output size is the sum of the input sizes. Then the
equivariant Macdonald coefficient of `T` is `m` times the product of those of `A` and `B`,
coefficient by coefficient. The proof does not use Claim K. -/
theorem coefficient_of_factor (hs : T.2.2.size = T.1.size + T.2.1.size)
    (hA : A.2.2.size = A.1.size + A.2.1.size)
    (hB : B.2.2.size = B.1.size + B.2.1.size)
    (m : QQt) (hm : macClaimKFactor T.1 T.2.1 T.2.2 =
      m * macClaimKFactor A.1 A.2.1 A.2.2 * macClaimKFactor B.1 B.2.1 B.2.2)
    (γ : L →₀ ℤ) :
    equivariantMacPair D.parent γ =
      m * ∑ᶠ α, equivariantMacPair D.left α * equivariantMacPair D.right (γ - α) := by
  classical
  have hh := D.geometricKCharacter_split γ
  simp only [geometricKCharacter_apply] at hh
  simp only [equivariantMacPair_apply D.parent hs, equivariantMacPair_apply D.left hA,
    equivariantMacPair_apply D.right hB, hh, hm]
  have hzero : ∀ α ∉ (geometricKCharacter D.left).support,
      kPoly D.left.weight S.left.coneIdeal α = 0 :=
    fun α ha => Finsupp.notMem_support_iff.mp ha
  rw [finsum_eq_sum_of_support_subset _ (s := (geometricKCharacter D.left).support)
    (fun α hα => by by_contra ha; exact hα (by simp [hzero α ha])),
    finsum_eq_sum_of_support_subset _ (s := (geometricKCharacter D.left).support)
    (fun α hα => by by_contra ha; exact hα (by simp [hzero α ha])),
    Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Int.cast_mul]
  ring

end Refinement

variable {μ ν lam : YoungDiagram} {I J K : Finset ℕ}
    {C : SplitCoordinates (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K)}

/-- **Equivariant Macdonald factorization, coefficientwise.** Let `|λ| = |μ| + |ν|`, and let
`(I, J, K)` be a row splitting of `T = (μ, ν; λ)` with factors `A` and `B`. Suppose that `T`,
`A` and `B` have simultaneous coordinates, and let `D` be a refinement. For every lattice
weight `γ`, the coefficient of `γ` in `G_T` is `t^Δ` times the coefficient of `γ` in the
product `G_A G_B`.

The exponent `Δ = columnOverlap lam K` counts the pairs of cells in one column of `λ`, one cell
in a selected row and the other in a remaining row. There is no further power of `q`, since the
exponents `n(μ') + n(ν')` in the signed monomials add. No Horn condition is needed. -/
theorem equivariantMacPair_split (D : C.Refinement L) (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) (γ : L →₀ ℤ) :
    equivariantMacPair D.parent γ = macT ^ columnOverlap lam K *
      ∑ᶠ α, equivariantMacPair D.left α * equivariantMacPair D.right (γ - α) := by
  apply D.coefficient_of_factor hs hspl _ _ (macClaimKFactor_split μ ν lam I J K)
  simp only [fac2]
  unfold IsSplitting at hspl
  have := size_subRows_add μ I
  have := size_subRows_add ν J
  have := size_subRows_add lam K
  omega

end UnionCorr.KTT.SplitCoordinates
