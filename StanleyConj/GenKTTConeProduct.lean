import StanleyConj.GenKTTDisjointCone
import StanleyConj.GenKTTMoveCone
import StanleyConj.GenKTTProductLinear

/-!
# Geometric KTT, Statement 1.2(b)

This file proves part (b) of Statement 1.2 of R. Mickler's unpublished
`ktt_tangent_cones_note.tex`, version of 8 December 2026: at an essential Horn splitting the
tangent cone of `T` is linearly isomorphic to the product of the tangent cones of `A` and `B`. The
proof follows §§2–6 of `notes/geometric_ktt/horn_separation.md`. It moves from the monomial point
of `T` to a point where `A` and `B` have disjoint supports, uses the product decomposition there,
and translates `A` back to the origin.

Part (a), the equivalence of support, is proved in `GenKTTSupport`. With (a) and (b) proved, the
statement is equivalent to part (c) (`kttStatement_iff_twisted`), which is proved in
`GenKTTTheorem`.
-/

noncomputable section
namespace UnionCorr.KTT
open MvPolynomial StanleySmooth StanleySmooth.Horn

variable {T A B : Triple} {μ ν lam : YoungDiagram} {I J K : Finset ℕ}

/-- **Product criterion for a row union.** Let the rows of `T` be the rows of `A` and `B`
together, in each of the three diagrams. Suppose that in `A` and in `B` the size of the output
is the sum of the sizes of the inputs, that the monomial points of `A` and `B` lie on their
union correspondences, and that the tangent dimension of `T` is the sum of those of `A` and
`B`. Then the tangent cone of `T`, as a scheme, is linearly isomorphic to the product of the
tangent cones of `A` and `B`. There is no hypothesis on Littlewood–Richardson coefficients or
Horn inequalities. -/
theorem RowUnion.coneProdIso (h : RowUnion T [A,B])
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize)
    (he : T.tangentDim = A.tangentDim + B.tangentDim) : ConeProdIso T A B := by
  obtain ⟨z,_,J,⟨E⟩⟩ := h.coneTransport ha hb he
  obtain ⟨e,he⟩ := E.quotient
  obtain ⟨f,hf⟩ := J.disjointCone ha hb
  obtain ⟨g,hg⟩ := A.displaced_cone_iso
  have hi : IsLinearIso (AlgEquiv.refl (R := ℂ) (A₁ := MvPolynomial B.V ℂ ⧸ B.coneAt 0)) :=
    fun i => ⟨_,isHomogeneous_X ℂ i,rfl⟩
  obtain ⟨u,hu⟩ := hg.prod hi
  have hlin := (he.trans hf).trans hu
  unfold ConeProdIso
  rw [Triple.tc,show B.tc = B.coneAt 0 from (tcAt_zero _).symm, ← tcAt_zero]
  exact ⟨_,hlin⟩

/-- **Geometric KTT, Statement 1.2(b).** Let `|λ| = |μ| + |ν|`, let `(I, J, K)` be an essential
Horn splitting of `T = (μ, ν; λ)` with factors `A` and `B`, and let the monomial point of `T`
lie on the union correspondence. Then the tangent cone of `T`, as a scheme, is linearly
isomorphic to the product of the tangent cones of `A` and `B`. The Littlewood–Richardson
coefficient of `T` is arbitrary. -/
theorem coneProdIso_of_essential (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K)
    (hon : OnUnion μ ν lam) :
    ConeProdIso (μ,ν,lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K) := by
  obtain ⟨ha,hb⟩ := children_onUnionOfSize hs hspl hH hon
  exact (rowUnion_factors _ _ _ _ _ _).coneProdIso ha hb
    (tangentDim_split_of_essential hs hspl hH hon)

/-- Part (c) of Statement 1.2 as a separate statement: for every essential Horn splitting of a
triple `T` whose monomial point lies on the union correspondence, `TwistedStableIso` holds for
`T` and its two factors. It is proved by `kttTwistedEquivariance_holds` in `GenKTTTheorem`. -/
def KTTTwistedEquivariance : Prop :=
  ∀ (μ ν lam : YoungDiagram) (I J K : Finset ℕ), lam.size = μ.size + ν.size →
    IsSplitting μ ν lam I J K → IsEssentialHorn I J K → OnUnion μ ν lam →
    TwistedStableIso (μ,ν,lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K)

/-- Since parts (a) and (b) are proved, Statement 1.2 is equivalent to its part (c). -/
theorem kttStatement_iff_twisted : KTTStatement ↔ KTTTwistedEquivariance := by
  constructor
  · intro h μ ν lam I J K hs hspl hH hon
    exact ((h μ ν lam I J K hs hspl hH).2 hon).2
  intro h μ ν lam I J K hs hspl hH
  exact ⟨onUnion_iff_of_isEssentialHorn hs hspl hH,fun hon =>
    ⟨coneProdIso_of_essential hs hspl hH hon,h μ ν lam I J K hs hspl hH hon⟩⟩

end UnionCorr.KTT
