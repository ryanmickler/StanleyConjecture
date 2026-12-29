import StanleyConj.GenKTTHorizontalProduct
import StanleyConj.GenKTTConeProduct
import StanleyConj.GenKTTHorizontalWeights
import StanleyConj.GenKTTWeightPresentation

/-!
# Geometric KTT for every essential Horn splitting

This file proves R. Mickler's Statement 1.2 in `ktt_tangent_cones_note.tex` (unpublished, 8
December 2026) in the form `KTTStatement` of `GenKTT`. The main theorem is `kttStatement_holds`.

Parts (a) and (b) are proved in `GenKTTSupport` and `GenKTTConeProduct`. Here we prove part (c),
the comparison of the actions of the torus of the plane. The product isomorphism of
`GenKTTHorizontalProduct` preserves horizontal weights. It comes from the Hamiltonian argument of
`notes/geometric_ktt/horn_separation.md`, §§2–6. The vertical scalings of the two cones are then
conjugated into one torus of linear symmetries, using their actions on the linear forms of the
cone ring. This argument does not need simultaneous coordinates on the ambient Hilbert tangent
spaces, which are constructed separately in `GenKTTAmbientTheorem`.
-/

namespace UnionCorr.KTT
open MvPolynomial Geo StanleySmooth StanleySmooth.Horn

variable {T A B : Triple} {μ ν lam : YoungDiagram} {I J K : Finset ℕ}

/-- Adding the dilation degree does not change the horizontal weights of the chart coordinates. -/
theorem Triple.graded_horizontal (T : Triple) :
    (fun i => T.graded i .e1) = T.horizontal := by
  funext i
  simp [Triple.graded,wT',Triple.horizontal,Triple.w]

/-- Suppose there is a horizontal isomorphism `e` from the coordinate ring of the tangent cone
of `T` to that of the product of the tangent cones of `A` and `B`. Then
`TwistedStableIso T A B` holds, which is the conclusion of Statement 1.2(c). The proof replaces
`e` by another isomorphism for which both vertical scalings are diagonal in one family of
linear forms. The twist is the difference of the two vertical weights on this family. -/
theorem twistedStableIso_of_horizontal
    {e : (MvPolynomial T.V ℂ ⧸ T.tc) ≃ₐ[ℂ]
      (MvPolynomial (A.V ⊕ B.V) ℂ ⧸ prodIdeal A.tc B.tc)}
    (he : HorizontalIso T.horizontal (Sum.elim A.horizontal B.horizontal) e) :
    TwistedStableIso T A B := by
  classical
  have hI : IsHomogeneousIdeal T.graded T.tc := LinCone.tc_homogeneous T.1 T.2.1 T.2.2
  have hJ : IsHomogeneousIdeal (Sum.elim A.graded B.graded) (prodIdeal A.tc B.tc) :=
    isHomogeneousIdeal_prodIdeal A.graded B.graded A.tc B.tc
      (LinCone.tc_homogeneous A.1 A.2.1 A.2.2) (LinCone.tc_homogeneous B.1 B.2.1 B.2.2)
  have h : HorizontalIso (fun i => T.graded i .e1)
      (fun i => Sum.elim A.graded B.graded i .e1) e := by
    have hx : (fun i => Sum.elim A.graded B.graded i .e1) =
        Sum.elim A.horizontal B.horizontal := by
      funext i
      cases i with
      | inl j => exact congrFun A.graded_horizontal j
      | inr j => exact congrFun B.graded_horizontal j
    rwa [hx,T.graded_horizontal]
  obtain ⟨f,n,x,r,s,t,hx,hy⟩ := h.jointWeights hI hJ (Sum.rec A.graded_degree B.graded_degree)
  exact twistedStableIso_of_jointWeights hI hJ f x r s t hx hy

/-- **Product and twist for a row union.** Let the rows of `T` be the rows of `A` and `B`
together, in each of the three diagrams. Suppose that in `A` and in `B` the size of the output
is the sum of the sizes of the inputs, that the monomial points of `A` and `B` lie on their
union correspondences, and that the tangent dimension of `T` is the sum of those of `A` and
`B`. Then the conclusions of parts (b) and (c) of Statement 1.2 hold for `T`, `A` and `B`.
There is no hypothesis on Littlewood–Richardson coefficients or Horn inequalities. -/
theorem RowUnion.product_and_twist (h : RowUnion T [A,B])
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize)
    (he : T.tangentDim = A.tangentDim + B.tangentDim) :
    ConeProdIso T A B ∧ TwistedStableIso T A B := by
  obtain ⟨e,he⟩ := h.horizontalProduct ha hb he
  exact ⟨⟨e,he.linear⟩,twistedStableIso_of_horizontal he⟩

/-- **Statement 1.2(c).** For every essential Horn splitting of a triple `T` whose monomial
point lies on the union correspondence, `TwistedStableIso` holds for `T` and its two factors.
In common linear coordinates the horizontal scalings of the two cones agree, and their vertical
scalings differ by a one-parameter group that preserves the cone. The proof adds no free
variables on either side. The Littlewood–Richardson coefficients of the triples are arbitrary. -/
theorem kttTwistedEquivariance_holds : KTTTwistedEquivariance := by
  intro μ ν lam I J K hs hspl hH hon
  obtain ⟨ha,hb⟩ := children_onUnionOfSize hs hspl hH hon
  exact ((rowUnion_factors _ _ _ _ _ _).product_and_twist ha hb
    (tangentDim_split_of_essential hs hspl hH hon)).2

/-- **Geometric KTT** (R. Mickler, Statement 1.2 of `ktt_tangent_cones_note.tex`). King, Tollu
and Toumazet proved that a positive Littlewood–Richardson coefficient is a product of two
others when an essential Horn inequality is an equality. This theorem is the corresponding
statement for tangent cones of the union correspondence.

**Hypotheses.** Let `μ`, `ν`, `λ` be partitions with `|λ| = |μ| + |ν|`, and let `I`, `J`, `K`
be finite sets of row numbers, counted from 0. Rows beyond the length of a partition have
length zero. Write `ρ_I` for the partition formed by the rows of `ρ` with numbers in `I`. Write
`p(I)` for the partition with parts `i_a - a`, where `i_0 < i_1 < …` are the elements of `I`.
Assume that

* `|λ_K| = |μ_I| + |ν_J|` (`IsSplitting`);
* `I`, `J` and `K` have the same number of elements, and the Littlewood–Richardson coefficient
  `c^{p(K)}_{p(I) p(J)}` is one (`IsEssentialHorn`).

**Notation.** Put `T = (μ, ν; λ)` and `A = (μ_I, ν_J; λ_K)`, and let `B` be the triple formed
by the remaining rows of `μ`, `ν` and `λ`. The union correspondence of `T` lies in the product
of the Hilbert schemes of `|μ|`, `|ν|` and `|λ|` points in the plane. It is the closure of the
set of triples `(X, Y, X ∪ Y)` in which `X` and `Y` have no common point. The monomial ideals
of `μ`, `ν`, `λ` give the monomial point of `T`. The tangent cone of `T` is that of the union
correspondence at the monomial point. It is a scheme and may be nonreduced.

**Conclusions.**

* (a) The monomial point of `T` lies on its union correspondence if and only if those of `A`
  and `B` lie on theirs.
* (b) In that case a linear isomorphism identifies the tangent cone of `T` with the product of
  the tangent cones of `A` and `B`, as schemes.
* (c) In that case there are also common linear coordinates for the two cones in which their
  horizontal scalings agree and the vertical scaling of `T` is that of `A` and `B` times a
  one-parameter group. This group preserves the cone and is diagonal in the same coordinates,
  so it commutes with both scalings.

In (c) the definition `TwistedStableIso` allows free variables to be added to both cones, and
the proof adds none. The isomorphism in (c) need not be the one in (b). The
Littlewood–Richardson coefficients of `T`, `A` and `B` may be larger than one, and `A` or `B`
may be empty.

The proof depends on seven published results that are admitted in Lean. The section "The cited
results" of `notes/geometric_ktt/geometric_ktt.md` lists them. -/
theorem kttStatement_holds : KTTStatement :=
  kttStatement_iff_twisted.mpr kttTwistedEquivariance_holds

end UnionCorr.KTT
