import StanleyConj.GenKTTAmbientTheorem
import StanleyConj.GenKTTFactorization

/-!
# The equivariant Geometric KTT product

Let `T` be a triple on the union correspondence with an essential Horn splitting into `A` and `B`.
The main theorem, `equivariantMacdonald_factorization`, expresses the equivariant Macdonald
coefficient of `T` as a power of `t` times the product of the coefficients of `A` and `B`, with a
correction to the vertical scaling of each. This is equation (2) of
`notes/geometric_ktt/gktt_weights.md`. The proof applies the simultaneous coordinates of
`geometricKTT_holds` to the formulas of `GenKTTCoefficient`, `GenKTTEvaluation` and
`GenKTTFactorization`.

One choice of coordinates serves all three conclusions of the theorem: the identity of characters,
its values at independent torus elements for `A` and `B`, and the formula for the Macdonald
coefficient. The theorem does not assert that the two tori are maximal.
-/

open Geo SymFun
noncomputable section
namespace UnionCorr.KTT
variable {μ ν lam : YoungDiagram} {I J K : Finset ℕ}

/-- **Simultaneous coordinates at a positive Horn index.** Let `|λ| = |μ| + |ν|`, and let
`(I, J, K)` be a row splitting of `T = (μ, ν; λ)` with factors `A` and `B`. Suppose that `I`,
`J` and `K` have the same number of elements and that the coefficient `c^{p(K)}_{p(I) p(J)}` is
positive. It need not be one. If the monomial point of `T` lies on the union correspondence and
the Littlewood–Richardson coefficient of `T` is the product of those of `A` and `B`, then `T`,
`A` and `B` have simultaneous coordinates. For an essential index this factorization is
the theorem of King, Tollu and Toumazet. -/
theorem splitCoordinates_of_factorization (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsPositiveHorn I J K)
    (hon : OnUnion μ ν lam)
    (hm : lrCoeff μ ν lam = (fac1 μ ν lam I J K).multiplicity *
      (fac2 μ ν lam I J K).multiplicity) :
    Nonempty (SplitCoordinates (μ,ν,lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K)) :=
  splitCoordinates_of_positive_horn flagAllocation_holds ambientSeparation_holds
    hs hspl hH hon hm

/-- **The equivariant Geometric KTT product**, for the equivariant Macdonald coefficient.

**Hypotheses.** Let `μ`, `ν`, `λ` be partitions with `|λ| = |μ| + |ν|`, and let `I`, `J`, `K`
be finite sets of row numbers, counted from 0. Rows beyond the length of a partition have
length zero. Write `ρ_I` for the partition formed by the rows of `ρ` with numbers in `I`, and
`p(I)` for the partition with parts `i_a - a`, where `i_0 < i_1 < …` are the elements of `I`.
Assume that

* `|λ_K| = |μ_I| + |ν_J|` (`IsSplitting`);
* `I`, `J` and `K` have the same number of elements, and the Littlewood–Richardson coefficient
  `c^{p(K)}_{p(I) p(J)}` is one (`IsEssentialHorn`);
* the monomial point of `T = (μ, ν; λ)` lies on the union correspondence.

**Notation.** Let `A = (μ_I, ν_J; λ_K)`, and let `B` be the triple formed by the remaining
rows. For a torus that acts diagonally on the ambient tangent space of `T` and preserves the
tangent cone of the union correspondence, the equivariant Macdonald coefficient `G_T` is the
K-polynomial of the cone, a finite sum of characters, times
`(-1)^|λ| q^(n(μ') + n(ν')) t^(n(λ) + |λ|)`. The coefficients `G_A` and `G_B` are defined in
the same way. Let `a_j` and `b_j` be the heights of column `j` in the output diagrams of `A`
and `B`, and put `Δ = Σ_j a_j b_j`. This is `columnOverlap lam K`.

The value `G(q, t; ζ)` is taken at the product of a torus element `ζ` with the action of the
plane on the triple. Here `ζ` is an additive map from the character lattice to plane weights.
It replaces each character by a monomial in `q` and `t`, where the weight `(a, b)` gives
`q^a t^(-b)`.

**Conclusions.** There are simultaneous coordinates `S` for `T`, `A` and `B`, and compatible
gradings `D` of the two child cones by the direct sum of two copies of one character lattice,
such that the following hold. In the proof the weights of `A` lie in the first copy and those
of `B` in the second (`SplitCoordinates.independent`).

1. *Characters.* The coefficient of every character `γ` in `G_T` is `t^Δ` times its coefficient
   in the product `G_A G_B`.
2. *Independent torus elements.* For all `ζ_A` and `ζ_B`, given on the first and on the second
   copy, `G_T(q, t; ζ_A, ζ_B) = t^Δ G_A(q, t; γ_A(t⁻¹) ζ_A) G_B(q, t; γ_B(t⁻¹) ζ_B)`.
3. *The Macdonald coefficient.* For every family of Macdonald symmetric functions,
   `⟨J_μ J_ν, J_λ⟩ = t^Δ G_A(q, t; γ_A(t⁻¹)) G_B(q, t; γ_B(t⁻¹))`.

The corrections `γ_A` and `γ_B` are one-parameter groups that preserve the cones of `A` and
`B`. Their weights are the vertical weights transported from `T` minus the child's own vertical
weights. Because of the corrections, the two factors in 3 need not be the Macdonald
coefficients of `A` and `B`. The theorem does not assert that the tori acting on the two cones
are maximal.

The proof depends on the seven published results listed in the section "The cited results" of
`notes/geometric_ktt/geometric_ktt.md`, which are admitted in Lean. -/
theorem equivariantMacdonald_factorization (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K)
    (hon : OnUnion μ ν lam) :
    ∃ (S : SplitCoordinates (μ,ν,lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K))
      (D : S.Refinement ProductBasis),
      (∀ γ : ProductBasis →₀ ℤ, equivariantMacPair D.parent γ =
        macT ^ columnOverlap lam K *
          ∑ᶠ α, equivariantMacPair D.left α * equivariantMacPair D.right (γ - α)) ∧
      (∀ ζA ζB : (JointBasis →₀ ℤ) →+ PlaneDegree,
        evalEquivariantMacPair D.parent (D.physical + together ζA ζB) =
          macT ^ columnOverlap lam K *
            evalEquivariantMacPair D.left (verticalTwist D.left.physical D.gammaA + ζA.comp projA) *
            evalEquivariantMacPair D.right (verticalTwist D.right.physical D.gammaB + ζB.comp projB)) ∧
      (∀ {P : YoungDiagram → SymFun QQt}, IsMacdonaldP macQ macT P →
        macPair macQ macT P μ ν lam = macT ^ columnOverlap lam K *
          evalEquivariantMacPair D.left (verticalTwist D.left.physical D.gammaA) *
          evalEquivariantMacPair D.right (verticalTwist D.right.physical D.gammaB)) := by
  obtain ⟨S⟩ := geometricKTT_holds μ ν lam I J K hs hspl hH hon
  obtain ⟨ha,hb⟩ := children_onUnionOfSize hs hspl hH hon
  exact ⟨S,S.independent ha.2 hb.2,
    SplitCoordinates.equivariantMacPair_split _ hs hspl,
    S.eval_independent hs hspl ha.2 hb.2,
    fun hP => SplitCoordinates.macPair_split _ hs hspl hP⟩

end UnionCorr.KTT
