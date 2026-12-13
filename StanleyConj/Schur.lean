import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import StanleyConj.SymFun
import EnumerativeCombinatorics.Definitions

/-!
# Schur functions and Schur Littlewood–Richardson coefficients

This file defines the complete homogeneous functions `h_n`, the Schur functions `s_λ`, the Hall
scalar product in the power-sum model of `SymFun.lean`. For the Littlewood–Richardson
coefficient we use the tableau Schur functions of `EnumerativeCombinatorics`.
These definitions are used by `Homogeneity.lean`, `Jack.lean` and `Macdonald.lean`, and the
facts about them are proved in `SchurFacts.lean` and `SchurPieri.lean`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995).

* `SymFun.hFun n` is the complete homogeneous symmetric function `h_n`, defined by Newton's
  identity `n h_n = Σ_{r=1}^n p_r h_{n-r}` (Macdonald I (2.11)) with `h_0 = 1`.
* `SymFun.schur λ` is `s_λ = det(h_{λ_i - i + j})_{1 ≤ i, j ≤ ℓ(λ)}`, the Jacobi–Trudi
  identity (Macdonald I (3.4)), with `h_k = 0` for `k < 0`.
* `SymFun.hallForm` is the scalar product `⟨p_ρ, p_σ⟩ = δ_{ρσ} z_ρ` (Macdonald I (4.7)),
  the case `α = 1` of the Jack scalar product.
* `lrCoeff μ ν λ` puts the inputs first in Stanley’s (7.64). The theorem
  `lrCoeff_eq_hallForm` in `SchurComparison.lean` gives the power-sum formula.
-/

open MvPolynomial

noncomputable section

namespace SymFun

variable {F : Type*} [Field F]

/-- The complete homogeneous symmetric function `h_n`, by Newton's identity
`n h_n = Σ_{r=1}^n p_r h_{n-r}` (Macdonald I (2.11)). -/
def hFun : ℕ → SymFun F
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : F)⁻¹ • ∑ r : Fin (n + 1), p (Nat.succPNat r) * hFun (n - r)
decreasing_by omega

/-- `h_k` for an integer `k`, with `h_k = 0` for `k < 0`. -/
def hInt (k : ℤ) : SymFun F := if k < 0 then 0 else hFun k.toNat

/-- The Schur function `s_λ = det(h_{λ_i - i + j})_{1 ≤ i, j ≤ ℓ(λ)}` (Macdonald I (3.4)).
Rows and columns of the matrix are numbered from `0`, so the entry `(i, j)` is
`h_{λ_{i+1} - i + j}`. -/
def schur (lam : YoungDiagram) : SymFun F :=
  (Matrix.of fun i j : Fin lam.length => hInt ((lam.rowLen i : ℤ) - i + j)).det

/-- The Hall scalar product, `⟨p_ρ, p_σ⟩ = δ_{ρσ} z_ρ` (Macdonald I (4.7)). -/
def hallForm (f g : SymFun F) : F := diagForm (fun ρ => (ρ.zee : F)) f g

end SymFun

/-- The coefficient of `s_λ` in `s_μ s_ν` from R. P. Stanley, *Enumerative Combinatorics*,
Vol. 2 (1999), (7.64), p. 338. We put the inputs first, so the output `lam` is the
first argument of `EnumerativeCombinatorics.lrCoeff`. -/
abbrev lrCoeff (μ ν lam : YoungDiagram) : ℚ :=
  EnumerativeCombinatorics.lrCoeff lam μ ν
