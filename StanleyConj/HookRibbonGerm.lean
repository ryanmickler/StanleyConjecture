import StanleyConj.GeoMultidegree
import StanleyConj.GeoVarieties

/-!
# The varieties `Y_{a,b}` and `Z_{a,b}` of the hook germ

For `a, b ≥ 0` and `p := a + b + 1`, Codex, `bdd_hook_germ.md`, (1) and (3) (`52e4bc7`, 13
December 2026, unpublished and ours), defines two varieties in pairs of `p × p` matrices `A`, `B`.

* `Y_{a,b}`, with two further scalars `U`, `V`: the reduced closure of the points with `UV ≠ 0`,
  `AB = BA = UV · 1` and `det A = (-1)^p U (UV)^b`. The note states that it is irreducible of
  dimension `p² + 1`.
* `Z_{a,b}`: the reduced variety `AB = BA = 0`, `rank A ≤ a`, `rank B ≤ b`, of dimension
  `p² - 1` according to the note.

Codex's Theorem 1 there states that the union germ of a triple with a hook input is the germ of
`Y_{a,b}` at the origin times a smooth factor, and that `U`, `V` form a regular sequence on
`Y_{a,b}` cutting out `Z_{a,b}`. The Lean proof uses the stabilized graded
comparison for the tangent cone at multiplicity greater than one
(`Characters.hook_germ_grading` in `HookRibbonGermUnion`).
For all ranks, `Circular.pivotFibre_holds` in `HookRibbonPrefixSignatureTransfer`
proves equality of the scheme fibre with `Z_{a,b}` before taking radicals.
Together with `U_regular` and `vRegular_of_pivotFibre` this gives the regular
section used to compare the K-polynomials in `HookRibbonSection`.

This file defines the two varieties by their
vanishing ideals and their torus weights in `Geo.Wt p`, and states `𝒦(Y_{a,b}) = 𝒦(Z_{a,b})`
(`YZClassEq`) as a `Prop`. Later modules prove it.

The weights are those of the diagonal torus of `GL_p × GL_p × ℂ^×`: `A_ij ↦ t_ij`,
`B_ji ↦ β - t_ij` (as `Geo.wP`), `U ↦ ∑_i t_ii - b β` and `V ↦ (b+1) β - ∑_i t_ii`. They make the
equations of `Y_{a,b}` homogeneous: the diagonal entries of `AB` and `UV` have weight `β`, and
`det A` and `U (UV)^b` have weight `∑_i t_ii`.

At `a = 1`, `Y_{1,n-2}` is `UnionCorr.Yideal n` (`UnionGerm.lean`) with `U = ± a_p` and `V = b_p`,
and its weights are `UnionCorr.wY`; `Geo.Pideal n` is its section `U = 0`. That comparison is not
stated in Lean here, since `UnionGerm.lean` is a family file.
-/

open MvPolynomial Geo

namespace SymFun.HookRibbon

noncomputable section

/-- The coordinates `A_ij`, `B_ji`, `U`, `V` of the ambient space of `Y_{a,b}`. -/
inductive YCoord (p : ℕ) where
  | A (i j : Fin p)
  | B (j i : Fin p)
  | U
  | V
  deriving DecidableEq, Fintype

variable {p : ℕ}

/-- The matrix `A` at a point of the ambient space of `Y_{a,b}`. -/
def ymatA (z : YCoord p → ℂ) : Matrix (Fin p) (Fin p) ℂ := fun i j => z (.A i j)

/-- The matrix `B` at a point of the ambient space of `Y_{a,b}` (entry `B_ji` in row `j`,
column `i`). -/
def ymatB (z : YCoord p → ℂ) : Matrix (Fin p) (Fin p) ℂ := fun j i => z (.B j i)

/-- The open part of `Y_{a,b}`: `UV ≠ 0`, `AB = BA = UV · 1`, `det A = (-1)^p U (UV)^b` with
`p = a + b + 1` (Codex, `bdd_hook_germ.md`, (1)). -/
def Yopen (a b : ℕ) : Set (YCoord (a + b + 1) → ℂ) :=
  {z | z .U * z .V ≠ 0 ∧ ymatA z * ymatB z = (z .U * z .V) • (1 : Matrix _ _ ℂ) ∧
    ymatB z * ymatA z = (z .U * z .V) • (1 : Matrix _ _ ℂ) ∧
    (ymatA z).det = (-1) ^ (a + b + 1) * z .U * (z .U * z .V) ^ b}

/-- The ideal of `Y_{a,b}`: the vanishing ideal of its open part, which is the ideal of the
reduced closure. -/
def Yideal (a b : ℕ) : Ideal (MvPolynomial (YCoord (a + b + 1)) ℂ) :=
  vanishingIdeal ℂ (Yopen a b)

/-- The weights of the ambient space of `Y_{a,b}`: `A_ij ↦ t_ij`, `B_ji ↦ β - t_ij`,
`U ↦ ∑_i t_ii - b β`, `V ↦ (b+1) β - ∑_i t_ii`. -/
def wY (a b : ℕ) : YCoord (a + b + 1) → Wt (a + b + 1)
  | .A i j => tt i j
  | .B j i => bet - tt i j
  | .U => ∑ i, tt i i - (b : ℤ) • bet
  | .V => ((b : ℤ) + 1) • bet - ∑ i, tt i i

/-- `Z_{a,b}`: the pairs of `p × p` matrices with `AB = BA = 0`, `rank A ≤ a` and `rank B ≤ b`, in
the coordinates `A_ij`, `B_ji` of `𝕍` (Codex, `bdd_hook_germ.md`, (3), and
`bdd_hook_circular.md`, (3)). -/
def Zset (a b : ℕ) : Set (NCoord (a + b + 1) → ℂ) :=
  {x | matA x * matB x = 0 ∧ matB x * matA x = 0 ∧ (matA x).rank ≤ a ∧ (matB x).rank ≤ b}

/-- The ideal of `Z_{a,b}`, its vanishing ideal. -/
def Zideal (a b : ℕ) : Ideal (MvPolynomial (NCoord (a + b + 1)) ℂ) :=
  vanishingIdeal ℂ (Zset a b)

/-- **`𝒦(Y_{a,b}) = 𝒦(Z_{a,b})`.** The `K`-polynomials of `Y_{a,b}` in the space of `A`, `B`, `U`,
`V` and of `Z_{a,b}` in the space of `A`, `B` agree. The reason is that `U`, `V` form a regular
sequence on `Y_{a,b}` whose quotient is the reduced ring of `Z_{a,b}` (Codex, `bdd_hook_germ.md`,
§§3–4). Each regular element of weight `w` multiplies the Hilbert series by `1 - e^w`.

The equality holds in all ranks. `yzClassEq_of_pivots` (`HookRibbonSection`) deduces it from
`VRegular` and `PivotFibre`. `Circular.pivotFibre_holds` proves the second, and
`vRegular_of_pivotFibre` deduces the first from it. At `a = 1` the first section is
`UnionCorr.YnClassEq`. -/
def YZClassEq (a b : ℕ) : Prop :=
  kPoly (wY a b) (Yideal a b) = kPoly (wN (n := a + b + 1)) (Zideal a b)

end

end SymFun.HookRibbon
