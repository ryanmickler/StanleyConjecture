import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import StanleyConj.Partition

/-!
# The ring of symmetric functions in the power-sum presentation

Over a field `F` of characteristic `0`, the ring of symmetric functions is the polynomial ring
`Λ_F = F[p_1, p_2, …]` in the power sums (Macdonald, Chapter I, (2.12)). Here
`SymFun F := MvPolynomial ℕ+ F`, and the variable `X k` is the power sum `p_k`. This file defines
the ring, the diagonal scalar products, the evaluation in `N` variables, the monomial coefficients
and the conditions of Macdonald VI (4.7). Every file on symmetric functions builds on it, starting
with `Schur.lean` and `Injectivity.lean`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995).

A monomial of `SymFun F` is a finitely supported function `ρ : ℕ+ →₀ ℕ`, the partition with
`ρ k` parts equal to `k`, and the monomial with coefficient `1` is the power sum `p_ρ`.

* `SymFun.diagForm w` is the bilinear form with `⟨p_ρ, p_σ⟩ = δ_{ρσ} w(ρ)`.
* `SymFun.toPoly N` is the evaluation `p_k ↦ x_1^k + ⋯ + x_N^k` into `N` variables.
* `SymFun.monCoeff N μ f` is the coefficient of `x_1^{μ_1} ⋯ x_N^{μ_N}` in `toPoly N f`,
  that is, the coefficient of the monomial symmetric function `m_μ` in `f` when
  `ℓ(μ) ≤ N` and `f` has degree at most `N`.
* `SymFun.IsOrthoTriangular form P` is conditions (a) and (b) of Macdonald VI (4.7) for the
  family `P` and the scalar product `form`.
-/

open MvPolynomial

noncomputable section

/-- A partition in multiplicity form: `ρ k` is the number of parts equal to `k`.
These index the power-sum monomials `p_ρ`. -/
abbrev PowType := ℕ+ →₀ ℕ

namespace PowType

/-- The size `|ρ| = Σ_k k · ρ(k)`. -/
def size (ρ : PowType) : ℕ := ρ.sum fun k m => (k : ℕ) * m

/-- The length `ℓ(ρ) = Σ_k ρ(k)`, the number of parts. -/
def length (ρ : PowType) : ℕ := ρ.sum fun _ m => m

/-- `z_ρ = Π_k k^{ρ(k)} ρ(k)!` (Macdonald I §2, the definition before (2.14)). -/
def zee (ρ : PowType) : ℕ := ρ.prod fun k m => (k : ℕ) ^ m * m.factorial

end PowType

/-- The ring of symmetric functions over `F`, as the polynomial ring in the power sums. -/
abbrev SymFun (F : Type*) [CommRing F] := MvPolynomial ℕ+ F

namespace SymFun

variable {F : Type*} [Field F]

/-- The power sum `p_k`. -/
def p (k : ℕ+) : SymFun F := X k

/-- The power-sum monomial `p_ρ = Π_k p_k^{ρ(k)}`. -/
def pMon (ρ : PowType) : SymFun F := monomial ρ 1

/-- `f` is homogeneous of degree `n`, where `p_k` has degree `k`. -/
def IsHomogeneous (f : SymFun F) (n : ℕ) : Prop :=
  IsWeightedHomogeneous (fun k : ℕ+ => (k : ℕ)) f n

/-- The bilinear form with `⟨p_ρ, p_σ⟩ = δ_{ρσ} w(ρ)`:
`⟨f, g⟩ = Σ_ρ [p_ρ]f · [p_ρ]g · w(ρ)`. -/
def diagForm (w : PowType → F) (f g : SymFun F) : F :=
  ∑ ρ ∈ f.support, coeff ρ f * coeff ρ g * w ρ

/-- The evaluation `p_k ↦ x_1^k + ⋯ + x_N^k` into polynomials in `N` variables. -/
def toPoly (N : ℕ) : SymFun F →ₐ[F] MvPolynomial (Fin N) F :=
  aeval fun k => psum (Fin N) F (k : ℕ)

/-- The exponent vector `(μ_1, …, μ_N)` of a partition `μ`, as a monomial in `N` variables. -/
def expVec (μ : YoungDiagram) (N : ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => μ.rowLen i

/-- The coefficient of `x_1^{μ_1} ⋯ x_N^{μ_N}` in `toPoly N f`. When `ℓ(μ) ≤ N` and `f` is
homogeneous of degree at most `N`, this is the coefficient of `m_μ` in `f`. -/
def monCoeff (N : ℕ) (μ : YoungDiagram) (f : SymFun F) : F :=
  coeff (expVec μ N) (toPoly N f)

/-- Conditions (a) and (b) of Macdonald VI (4.7) for a family `P` indexed by partitions and a
scalar product `form`:

* `P λ` is homogeneous of degree `|λ|`;
* (a) the coefficient of `m_λ` in `P λ` is `1`, and the coefficient of `m_μ` is `0` unless
  `μ ≤ λ` in dominance order;
* (b) `form (P λ) (P μ) = 0` for `λ ≠ μ`.

The monomial coefficients are read in `N = |λ|` variables. On homogeneous symmetric functions
of degree `n ≤ N` the map `toPoly N` is injective (`SymFun.toPoly_injective_of_homogeneous`),
so this is condition (a) of Macdonald VI (4.7). -/
structure IsOrthoTriangular (form : SymFun F → SymFun F → F)
    (P : YoungDiagram → SymFun F) : Prop where
  homogeneous : ∀ lam, IsHomogeneous (P lam) lam.size
  monic : ∀ lam, monCoeff lam.size lam (P lam) = 1
  triangular : ∀ lam μ : YoungDiagram,
    μ.length ≤ lam.size → monCoeff lam.size μ (P lam) ≠ 0 → μ.DomLE lam
  orthogonal : ∀ lam μ, lam ≠ μ → form (P lam) (P μ) = 0

end SymFun
