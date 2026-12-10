import StanleyConj.GenTangentCone

/-!
# The geometric Weyl group and the geometric symmetry group of a cone: one definition

This file defines, for a cone with ideal `I` in the polynomial ring on the coordinates `σ`, the
group of coordinate permutations realized by substitutions `X m ↦ c m · X (e m)` that preserve
`I` (the geometric Weyl group) and the group of invertible linear substitutions that preserve `I`
(the geometric symmetry group). The lemmas are in `GenMonSymmLemmas.lean`.

**Sources.** Both are ours and unpublished.
* `positivity_notes.md` (`stanley/hidden_structure_2/`), §58 (8 December 2026, names corrected
  9 December 2026, refereed, repairs applied): Definition 58.1 and Lemma 58.2.
* `geometric_weyl_group_lean_brief.md` (9 December 2026). It is in `stanley/hidden_structure_2/`
  of the worktree `blissful-wu-bcf352` of the repository, not in the main checkout.

The definitions:

* `monHom e c`, `monPt e c`: the substitution `X m ↦ c m · X (e m)` and the matching map of points.
  `S6.sHom`, `S6.sT` are the case `σ = YCoord 3`.
* `monSymmSet I`: the coordinate permutations `e` for which some nonzero scalars `c` make
  `monHom e c` map `I` into itself. By Lemma 58.2 this is the geometric Weyl group of the cone,
  acting on the coordinate lines, when the coordinates are weight vectors of pairwise different
  weights of a maximal torus. `monSymm I`, the subgroup, needs the lemma that a surjective
  endomorphism of a Noetherian ring that maps `I` into `I` maps it onto `I`.
* `linSubst g`, `linSymmSet I`: the substitution `X m ↦ Σ_{m'} g m m' X m'` by an invertible
  matrix, and the matrices that map `I` into itself. This is the geometric symmetry group of the
  cone (the group `A_T` of Definition 58.1, for the cone `K_T` in coordinates).
-/

open MvPolynomial

namespace UnionCorr

namespace MonSymm

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The substitution of a signed permutation**: `X m ↦ c m · X (e m)`. -/
def monHom (e : Equiv.Perm σ) (c : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun m => C (c m) * X (e m)

/-- **The map of points of `monHom e c`**: `z ↦ (m ↦ c m · z (e m))`, so that
`eval z (monHom e c f) = eval (monPt e c z) f`. -/
def monPt (e : Equiv.Perm σ) (c : σ → ℂ) (z : σ → ℂ) : σ → ℂ := fun m => c m * z (e m)

/-- **The monomial symmetries of an ideal** (the form of Lemma 58.2 of `positivity_notes.md`): the
coordinate permutations `e` for which some nonzero scalars `c` make `monHom e c` map `I` into
itself. -/
def monSymmSet (I : Ideal (MvPolynomial σ ℂ)) : Set (Equiv.Perm σ) :=
  {e | ∃ c : σ → ℂ, (∀ m, c m ≠ 0) ∧ I.map (monHom e c) ≤ I}

/-- **The substitution of an invertible matrix**: `X m ↦ Σ_{m'} g m m' · X m'`. -/
def linSubst (g : GL σ ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun m => ∑ m', C ((g : Matrix σ σ ℂ) m m') * X m'

/-- **The linear symmetries of an ideal**: the invertible matrices whose substitution maps `I`
into itself. For the ideal of a cone this is its geometric symmetry group. -/
def linSymmSet (I : Ideal (MvPolynomial σ ℂ)) : Set (GL σ ℂ) :=
  {g | I.map (linSubst g) ≤ I}

end

end MonSymm

end UnionCorr
