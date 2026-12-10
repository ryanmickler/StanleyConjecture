import StanleyConj.GeoMultidegree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.DeriveFintype

/-!
# The varieties `𝒩` and `𝒫`

Defines the weight group `Γ`, the representations `𝕍` and `𝕍'` of the diagonal torus with their
weights and hooks, the conormal variety `𝒩` of the matrices of rank at most one, and the variety
`𝒫` of pairs of matrices with `A = adj(B)/B_p`, each by its vanishing ideal, and their
multidegrees `classN` and `classP`. These are the objects of the proof that the polynomial `P_C` is
a nonnegative combination of products of hooks (`Geo.PC_nonneg`).

**Sources.** The notation is that of `geo_section_draft.tex` (version of 5 December 2026, called
the draft below), the draft section "Stanley non-negativity via geometry" for
`wall_factorization_2.tex`. `window_nonnegativity.tex` (draft of 5 December 2026) calls `𝒩` and `𝒫`
there `Λ` and `D`. Both are ours and unpublished.

* `Wt n` is the group `Γ`, free on `row_i`, `col_j` (`i, j = 0, …, n-1`) and `β`, with
  `t_ij = row_i + col_j` (`tt`).
* The hooks (`geo:def:hooks` of the draft): for a lattice box `(i, j)`, `hookU i j` and
  `hookL i j`; for the pivot, `hookUp n` and `hookLp n`.
* `𝕍` has the coordinates `A_ij` (weight `t_ij`) and `B_ji` (weight `β - t_ij`), the entries of
  two `n × n` matrices `A` and `B` (`B_ji` in row `j`, column `i`). `𝕍' = 𝕍 ⊕ ℂ`, with one more
  coordinate `B_p` of weight `-hookLp n`. The coordinate types are `NCoord n` and `Coord n`.
* The weights come from a group. The group `𝒢_n = ((GL_n × GL_n × ℂ^×)/ℂ^×) ⋊ ℤ_2` of
  `positivity_notes.md` §54.1, item 1, acts linearly on `𝕍'` and preserves `𝒫`
  (`UnionCorr.Zeta.Group.Pideal_map_actHomP` and `UnionCorr.Zeta.Group.Pideal_map_trHomP`, in
  `ZetaGroup.lean`). The torus of the weights is the diagonal torus `(ℂ^×)ⁿ × (ℂ^×)ⁿ × ℂ^×` of
  `GL_n × GL_n × ℂ^×`, whose image in `𝒢_n` is a maximal torus of `𝒢_n`. Its element
  `(diag x, diag y, s)` multiplies the coordinate `m` of `𝕍'` by `torusChar x y s (wP m)`
  (`UnionCorr.Zeta.Group.actP_diagonal`), where `torusChar x y s` is the character of `Wt n` with
  `row_i ↦ s / y_i`, `col_j ↦ 1 / x_j` and `β ↦ s`. That `torusChar` identifies `Wt n` with the
  whole character group of the diagonal torus is not stated in Lean.
* `𝒩 = {(A, B) : rank A ≤ 1, AB = 0, BA = 0, det B = 0}`, with its vanishing ideal `Nideal n`.
* `𝒫` is the closure of `{(A, B, B_p) : rank B = n - 1, B_p ≠ 0, A = adj(B)/B_p}`. Its ideal
  `Pideal n` is the kernel of the ring map `ℂ[A, B, B_p] → (ℂ[B]/(det B))[B_p, B_p⁻¹]`,
  `A ↦ adj(B)/B_p`. This is the vanishing ideal of the closure, because `det B` is irreducible
  and the set is dense in `{det B = 0} × ℂ^×`.
* `classN n = 𝒞(𝒩)` and `classP n = 𝒞(𝒫)` are the multidegrees.

Each coordinate `m` of `𝕍'` has a hook `hookOf m`. A coordinate is *positive* (`isPlus m`) when
its weight is its hook, and *negative* when its weight is minus its hook. The hooks of the
positive coordinates form the set `ℋ⁺` of the draft and those of the negative coordinates the
set `ℋ⁻`.
-/

open MvPolynomial

namespace Geo

noncomputable section

/-- The basis of `Γ`: `row_i`, `col_j` and `β`. -/
inductive GBasis (n : ℕ) where
  | row (i : Fin n)
  | col (j : Fin n)
  | beta
  deriving DecidableEq, Fintype

/-- The group `Γ`, free on `row_i`, `col_j`, `β`. -/
abbrev Wt (n : ℕ) := GBasis n →₀ ℤ

variable {n : ℕ}

/-- `row_i`. -/
def row (i : Fin n) : Wt n := Finsupp.single (.row i) 1

/-- `col_j`. -/
def col (j : Fin n) : Wt n := Finsupp.single (.col j) 1

/-- `β`. -/
def bet : Wt n := Finsupp.single .beta 1

/-- `t_ij = row_i + col_j`. -/
def tt (i j : Fin n) : Wt n := row i + col j

/-- The upper hook of the lattice box `(i, j)`: `t_ij` if `i ≥ j`, `-t_ij` if `i < j`. -/
def hookU (i j : Fin n) : Wt n := if j ≤ i then tt i j else -tt i j

/-- The lower hook of the lattice box `(i, j)`: `t_ij - β` if `i ≥ j`, `β - t_ij` if `i < j`. -/
def hookL (i j : Fin n) : Wt n := if j ≤ i then tt i j - bet else bet - tt i j

/-- The upper hook of the pivot, `∑_i t_ii - (n - 2) β`. -/
def hookUp (n : ℕ) : Wt n := ∑ i, tt i i - ((n : ℤ) - 2) • bet

/-- The lower hook of the pivot, `∑_i t_ii - (n - 1) β`. -/
def hookLp (n : ℕ) : Wt n := ∑ i, tt i i - ((n : ℤ) - 1) • bet

/-- The coordinates `A_ij`, `B_ji` of `𝕍`. -/
inductive NCoord (n : ℕ) where
  | A (i j : Fin n)
  | B (j i : Fin n)
  deriving DecidableEq, Fintype

/-- The coordinates `A_ij`, `B_ji`, `B_p` of `𝕍'`. -/
inductive Coord (n : ℕ) where
  | A (i j : Fin n)
  | B (j i : Fin n)
  | Bp
  deriving DecidableEq, Fintype

/-- `𝕍` as the coordinate subspace `B_p = 0` of `𝕍'`. -/
def NCoord.toCoord : NCoord n → Coord n
  | .A i j => .A i j
  | .B j i => .B j i

/-- The weights of `𝕍'`: `A_ij ↦ t_ij`, `B_ji ↦ β - t_ij`, `B_p ↦ -hookLp`. They are the weights of
the diagonal torus of `GL_n × GL_n × ℂ^×`, whose image is a maximal torus of the group `𝒢_n` of
`positivity_notes.md` §54.1, item 1 (`UnionCorr.Zeta.Group.actP_diagonal`, in `ZetaGroup.lean`). -/
def wP : Coord n → Wt n
  | .A i j => tt i j
  | .B j i => bet - tt i j
  | .Bp => -hookLp n

/-- The weights of `𝕍`, the values of `wP` on the subspace `B_p = 0`. They are the weights of the
same diagonal torus on `𝕍`: the action `actP` of `ZetaGroup.lean` preserves the subspace `B_p = 0`,
and `UnionCorr.Zeta.Group.actP_diagonal` holds at its points. That the group `𝒢_n` preserves `𝒩` is
not stated in Lean. -/
def wN (m : NCoord n) : Wt n := wP m.toCoord

/-- The hook of a coordinate: `A_ij ↦ hookU i j`, `B_ji ↦ hookL i j`, `B_p ↦ hookLp`. -/
def hookOf : Coord n → Wt n
  | .A i j => hookU i j
  | .B j i => hookL i j
  | .Bp => hookLp n

/-- A coordinate is positive when its weight is its hook: `A_ij` with `i ≥ j` and `B_ji` with
`i < j`. These span the subspace `𝕍'⁺` of the draft (`geo_section_draft.tex`), and the other
coordinates, `B_p` among them, span `𝕍'⁻`. -/
def isPlus : Coord n → Bool
  | .A i j => decide (j ≤ i)
  | .B j i => decide (i < j)
  | .Bp => false

/-- The matrix `A` at a point of `𝕍`. -/
def matA (x : NCoord n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j => x (.A i j)

/-- The matrix `B` at a point of `𝕍` (entry `B_ji` in row `j`, column `i`). -/
def matB (x : NCoord n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun j i => x (.B j i)

/-- `𝒩`, the conormal variety of the matrices of rank at most one (`geo:def:N` of the draft). -/
def Nset (n : ℕ) : Set (NCoord n → ℂ) :=
  {x | (matA x).rank ≤ 1 ∧ matA x * matB x = 0 ∧ matB x * matA x = 0 ∧ (matB x).det = 0}

/-- The ideal of `𝒩`, its vanishing ideal. -/
def Nideal (n : ℕ) : Ideal (MvPolynomial (NCoord n) ℂ) :=
  vanishingIdeal ℂ (Nset n)

/-- The polynomial ring `ℂ[B]` in the entries of `B`, the variable `(j, i)` being `B_ji`. -/
abbrev BRing (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

/-- The generic matrix `B` over `ℂ[B]`. -/
def Bgen (n : ℕ) : Matrix (Fin n) (Fin n) (BRing n) := fun j i => X (j, i)

/-- `ℂ[B]/(det B)`. -/
abbrev BdetRing (n : ℕ) := BRing n ⧸ Ideal.span {(Bgen n).det}

/-- The ring map `ℂ[A, B, B_p] → (ℂ[B]/(det B))[B_p, B_p⁻¹]` with `A ↦ adj(B)/B_p`,
`B ↦ B`, `B_p ↦ B_p`. -/
def Pmap (n : ℕ) : MvPolynomial (Coord n) ℂ →ₐ[ℂ] LaurentPolynomial (BdetRing n) :=
  aeval fun m : Coord n => match m with
    | .A i j => LaurentPolynomial.C (Ideal.Quotient.mk _ ((Bgen n).adjugate i j)) *
        LaurentPolynomial.T (-1)
    | .B j i => LaurentPolynomial.C (Ideal.Quotient.mk _ (X (j, i)))
    | .Bp => LaurentPolynomial.T 1

/-- The ideal of `𝒫`, the kernel of `Pmap n`. -/
def Pideal (n : ℕ) : Ideal (MvPolynomial (Coord n) ℂ) :=
  RingHom.ker (Pmap n)

/-- `𝒞(𝒩)`, the multidegree of `𝒩` in `𝕍`. -/
def classN (n : ℕ) : MvPolynomial (GBasis n) ℚ := mdeg (wN (n := n)) (Nideal n)

/-- `𝒞(𝒫)`, the multidegree of `𝒫` in `𝕍'`. -/
def classP (n : ℕ) : MvPolynomial (GBasis n) ℚ := mdeg (wP (n := n)) (Pideal n)

end

end Geo
