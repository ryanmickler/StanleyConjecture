import StanleyConj.KTTYn

/-!
# The `S_6 × ℤ_2` symmetry of the germ at `C = 2`: definitions and statements

This file states that `Y_3`, the affine cone over the Grassmannian `Gr(3,6)` in its Plücker
embedding in `Λ³ℂ⁶` (`ℂ⁶ = ℂ³ ⊕ ℂ³`), is the cone of decomposable vectors, and that its class is
invariant under the Weyl group `S_6` of `GL_6` and under the duality `Λ³ℂ⁶ ≅ (Λ³ℂ⁶)^* ⊗ det`, which
sends a 3-subset to its complement. Together they are `S_6 × ℤ_2`, of order `1440`, the
automorphism group of the Johnson graph `J(6,3)`, and the lattice group `G_3` of order `72` is a
subgroup. For `C = 2` the tangent cone of the union correspondence `𝔏` at an L-shaped triple is,
modulo its vertex space, the cone `TC_0 Y_3 = Y_3`. The proofs are in `S6Symmetry.lean` and
`S6Plucker.lean`.

**Sources.** `positivity_notes.md` (`stanley/hidden_structure_2/`, version of 10 December 2026),
ours and unpublished: §10.7 (`Y_3` and `Gr(3,6)`) and §14, Proposition 14.2 (the invariance).

Here `V'_3 ⊕ ℂ` is the space with the 20 coordinates `YCoord 3`: `a_p`, the entries `A_ij` and
`B_ji` (`i, j < 3`) of two `3 × 3` matrices, and `b_p` (`UnionGerm.lean`). `Y_3` is the closure of
the set of points with `b_p ≠ 0`, `A = adj(B)/b_p` and `a_p = -det(B)/b_p²`, and `Yideal 3` is its
vanishing ideal. The 20 coordinates are labelled by the 3-subsets `J ⊆ {0, …, 5}` (§14): `a_p` by
`{0,1,2}`, `A_ij` by `({0,1,2} \ {i}) ∪ {3 + j}`, `B_ji` by the complement of that set, `b_p` by
`{3,4,5}`. With the weights `x̂_0, …, x̂_5` of the six basis vectors, the weight of the coordinate of
`J` is `w_J = Σ_{k ∈ J} x̂_k` (`plWt`). `classG` is the class of `Y_3` in these weights.

* `plSet`: the labelling. `plWt`: the weights `w_J` in `ℤ^6`.
* `S6Invariance`: `classG` is invariant under every permutation of the six variables.
* `ComplementInvariance`: `classG` is invariant under the substitution
  `x̂_k ↦ (1/3) Σ_l x̂_l - x̂_k`, which sends every `w_J` to `w_{J^c} = Σ_l x̂_l - w_J`.
* `YPlucker`: for a fixed choice of signs `ε_m ∈ {±1}` of the coordinates, the zero set of
  `Yideal 3` is the set of points `z` for which `(ε_m z_m)` is a decomposable vector (the cone
  over `Gr(3,6)`). It is used by the proof and stated here so that it can be checked separately.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace S6

noncomputable section

open Classical

/-- The 3-subset of `Fin 6` labelling a coordinate of `V'_3 ⊕ ℂ` (`positivity_notes.md` §14). -/
def plSet : YCoord 3 → Finset (Fin 6)
  | .ap => {0, 1, 2}
  | .c (.A i j) => ((({0, 1, 2} : Finset (Fin 6)).erase (Fin.castLE (by omega) i)) ∪
      {Fin.natAdd 3 j})
  | .c (.B j i) => (((({0, 1, 2} : Finset (Fin 6)).erase (Fin.castLE (by omega) i)) ∪
      {Fin.natAdd 3 j}))ᶜ
  | .c .Bp => {3, 4, 5}

/-- The weight `w_J = Σ_{k ∈ J} x̂_k` of the coordinate labelled by `J`, in the lattice `ℤ^6` of the
maximal torus of `GL_6`. -/
def plWt (m : YCoord 3) : Fin 6 →₀ ℤ := ∑ k ∈ plSet m, Finsupp.single k 1

/-- **The class of `Y_3` in the weights of the maximal torus of `GL_6`**: the multidegree of
`Yideal 3` when the coordinate labelled by `J` has the weight `w_J = Σ_{k ∈ J} x̂_k`, a polynomial
in `x̂_0, …, x̂_5`. -/
def classG : MvPolynomial (Fin 6) ℚ := mdeg plWt (Yideal 3)

/-- **`S_6`** (Prop. 14.2): permuting the six variables fixes the class of `Y_3`. -/
def S6Invariance : Prop :=
  ∀ σ : Equiv.Perm (Fin 6), rename σ classG = classG

/-- **The complement map** (Prop. 14.2): the substitution `x̂_k ↦ (1/3) Σ_l x̂_l - x̂_k`, which sends
`w_J` to `w_{J^c}`, fixes the class of `Y_3`. -/
def ComplementInvariance : Prop :=
  aeval (fun k : Fin 6 => C (1 / 3 : ℚ) * (∑ l : Fin 6, X l) - X k) classG = classG

/-- The vector of `Λ³ℂ⁶` of three vectors of `ℂ⁶`: its coordinate at the 3-subset `J` is the `3 × 3`
minor of the matrix `(v₀ v₁ v₂)` in the rows `J` (in increasing order). -/
def wedge3 (v : Fin 3 → Fin 6 → ℂ) (J : Finset (Fin 6)) : ℂ :=
  if h : J.card = 3 then
    Matrix.det (fun (a b : Fin 3) => v b (J.orderEmbOfFin h a))
  else 0

/-- **`Y_3` is the cone over `Gr(3,6)`** (§10.7): a point `z` of `V'_3 ⊕ ℂ` lies in the zero set of
`Yideal 3` exactly when, for a fixed choice of signs `ε_m ∈ {±1}` of the coordinates, the vector
`(ε_m z_m)` is decomposable, that is, of the form `wedge3 v` at the 3-subsets `plSet m`. -/
def YPlucker : Prop :=
  ∃ ε : YCoord 3 → ℂ, (∀ m, ε m = 1 ∨ ε m = -1) ∧
    ∀ z : YCoord 3 → ℂ,
      z ∈ zeroLocus ℂ (Yideal 3) ↔ ∃ v : Fin 3 → Fin 6 → ℂ, ∀ m, ε m * z m = wedge3 v (plSet m)

end

end S6

end UnionCorr
