import StanleyConj.S6GeomDefs

/-!
# The geometric Weyl group at `C = 2` is intrinsic to `Y_3`

This file is the `C = 2` case of the unified definition of the geometric Weyl group. Its source is
`positivity_notes.md` (`stanley/hidden_structure_2/`, version of 10 December 2026), §58, Theorem
58.4 (b) (refereed) and the route of §58.8 (not refereed), ours and unpublished. The Johnson graph
`J(6,3)` and its automorphisms are as in `PairPoint` and `JohnsonAut` below. The geometric
symmetry group acts on the tangent cone.
The geometric Weyl group `W_T = N(S_T)/Z(S_T)`, the normalizer modulo the centralizer of a maximal
torus `S_T` of the geometric symmetry group that contains the image of the torus of the plane,
acts on the weights (`S6GeomDefs.lean`, "The names"). The statement: the permutations of the 20
coordinates of `V'_3 ⊕ ℂ` that preserve `Yideal 3` after a rescaling of the coordinates are
exactly the geometric Weyl group `geomWeylGroup` (`S_6 × ℤ_2`). This is the monomial form
(Lemma 58.2) of `W_T` for `n = 3`, and it does not refer to `GL_6`.

* `monSymm I`: the coordinate permutations `e` with nonzero scalars `c` such that the substitution
  `sHom e c` (`X m ↦ c m · X (e m)`) maps `I` into itself.
* `PairPoint`: a point with exactly two nonzero coordinates `m ≠ m'` lies on `Y_3` exactly when the
  3-subsets `plSet m`, `plSet m'` have two common elements (the edges of the Johnson graph `J(6,3)`).
* `JohnsonAut`: a permutation of the coordinates that preserves this relation lies in
  `geomWeylGroup` (the automorphisms of `J(6,3)`, proved from finite facts on subsets of `Fin 6`).
* `MonSymmY3`: `monSymm (Yideal 3) = geomWeylGroup`.
-/

open MvPolynomial

namespace UnionCorr

namespace S6

noncomputable section

/-- **The monomial symmetries of an ideal**: the coordinate permutations that preserve it after a
rescaling of the coordinates by nonzero scalars. -/
def monSymm (I : Ideal (MvPolynomial (YCoord 3) ℂ)) : Set (Equiv.Perm (YCoord 3)) :=
  {e | ∃ c : YCoord 3 → ℂ, (∀ m, c m ≠ 0) ∧ ∀ f ∈ I, sHom e c f ∈ I}

/-- **Points with two nonzero coordinates**: the point with the nonzero values `a`, `a'` at the
coordinates `m ≠ m'` and `0` elsewhere lies on `Y_3` exactly when `plSet m` and `plSet m'` have
two common elements. -/
def PairPoint : Prop :=
  ∀ (m m' : YCoord 3) (a a' : ℂ), m ≠ m' → a ≠ 0 → a' ≠ 0 →
    ((fun k => if k = m then a else if k = m' then a' else 0) ∈ zeroLocus ℂ (Yideal 3) ↔
      (plSet m ∩ plSet m').card = 2)

/-- **The automorphisms of the Johnson graph `J(6,3)`**: a permutation of the 20 coordinates that
maps pairs of 3-subsets with two common elements to such pairs lies in `geomWeylGroup`. -/
def JohnsonAut : Prop :=
  ∀ e : Equiv.Perm (YCoord 3),
    (∀ m m', (plSet m ∩ plSet m').card = 2 → (plSet (e m) ∩ plSet (e m')).card = 2) →
      e ∈ geomWeylGroup

/-- **The geometric Weyl group at `C = 2` is intrinsic**: the monomial symmetries of `Yideal 3`
are exactly `geomWeylGroup` (`positivity_notes.md`, Theorem 58.4 (b)). -/
def MonSymmY3 : Prop :=
  ∀ e : Equiv.Perm (YCoord 3), e ∈ monSymm (Yideal 3) ↔ e ∈ geomWeylGroup

end

end S6

end UnionCorr
