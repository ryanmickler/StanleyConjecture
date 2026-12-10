import StanleyConj.WindowDefs
import StanleyConj.UnionChartBasis

/-!
# Lemma 5.1 of the algebraic window germ note: definitions and statements

Defines the polynomials `a_v` and states Lemma 5.1 (`lem:open`) of `window_germ_algebraic.tex`
(`AOpen`, `AOpenComponents`, `AOpenAvoid`). The proofs are in `WGAOpenPoint.lean` (the linear
algebra at one point) and `WGAOpen.lean`.

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished, called
the note below), §5 "Density", Lemma 5.1 (`lem:open`, lines 683–708).

## Conventions

Those of `UnionChart.lean` and `WindowDefs.lean`: the cell `b = (r, c)` is row `r`, column `c`,
with the monomial `m_b = x^c y^r` (`cellMono`), and `m_b(A, B) = A^c B^r` (note line 80). The set
`𝒜°_T` of Definition 1.1 (ii) of the note (lines 112–115) is `Window.Aset μ ν lam`, in the
coordinates `ACoord μ ν lam`: the entries `(k, l)` of `X - X_T` and `Y - Y_T`, for `k, l` boxes of
`λ/μ` (`Window.Skew μ lam`, the basis of `ℂ^S`), and the chart coordinates `z_2` of `U_ν`. The
matrices at a point `z` are `Window.matAt z .x` and `Window.matAt z .y`. The ideal of `𝒜_T` is
`Window.Aideal μ ν lam`, the vanishing ideal of `Aset`, and `𝒜_T` is its zero set
`zeroLocus (Aideal μ ν lam)`.

## The polynomials `a_v`

For `v ∈ ℂ^S` the note's `M_v(X, Y)` has the columns `m_b(X, Y) v`, `b ∈ B_ν`, and
`a_v = det M_v` (lines 683–684). This matrix has rows indexed by `S` and columns indexed by `B_ν`;
its determinant needs a bijection `e : B_ν ≃ S` between the cells of `ν` and the boxes of `λ/μ`.
Here `mvMat e v` is the matrix with rows and columns indexed by the cells of `ν` whose entry
`(b, c)` is the component `e b` of `m_c(X, Y) v`, and `aPoly e v` is its determinant. A different
bijection changes `aPoly e v` by a sign, so the statements below hold for every `e`. Such an `e`
exists exactly when `|S| = |ν|`. When `|S| ≠ |ν|`, the set `Aset` is empty (a cyclic module with
annihilator `I(z_2)` has dimension `|ν|`), and there is nothing to state.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

open Window

open scoped Matrix

noncomputable section

/-! ## The matrices `M_v` -/

/-- `m_b(A, B) = A^c B^r` for the cell `b = (r, c)`, with `A = M .x` and `B = M .y` (note line 80). -/
def cellPow {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (M : Dir → Matrix n n R)
    (b : ℕ × ℕ) : Matrix n n R :=
  M .x ^ b.2 * M .y ^ b.1

/-- The matrix `M_v` of the note (line 683) for the pair `M .x`, `M .y` acting on `R^S`, with its
rows indexed by the cells of `ν` through the bijection `e`: the entry `(b, c)` is the component
`e b` of `m_c(M .x, M .y) v`. -/
def mvOf {ν : YoungDiagram} {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    (M : Dir → Matrix S S R) (e : Cell ν ≃ S) (v : S → R) : Matrix (Cell ν) (Cell ν) R :=
  fun b c => (cellPow M c.1 *ᵥ v) (e b)

/-- The matrices `X` (for `.x`) and `Y` (for `.y`) on `ℂ^S` with entries in the polynomial ring of
the coordinates `ACoord μ ν lam`: the entry `(k, l)` is the entry of `X_T` (or `Y_T`) plus the
coordinate `(d, k, l)`. Evaluated at a point `z`, it is `Window.matAt z d`. -/
def genXY (μ ν lam : YoungDiagram) (d : Dir) :
    Matrix (Skew μ lam) (Skew μ lam) (MvPolynomial (ACoord μ ν lam) ℂ) :=
  fun k l => C (skewMat μ lam d k l) + X (Sum.inl (d, k, l))

/-- The matrices `X_ν(z_2)` (for `.x`) and `Y_ν(z_2)` (for `.y`) of the chart `U_ν`, with entries in
the polynomial ring of the coordinates `ACoord μ ν lam`. -/
def genNu (μ ν lam : YoungDiagram) (d : Dir) :
    Matrix (Cell ν) (Cell ν) (MvPolynomial (ACoord μ ν lam) ℂ) :=
  mulMat ν (fun w => X (Sum.inr w)) d

/-- `M_v(X, Y)` as a matrix of polynomials on the coordinates of `Aset`, with rows indexed by the
cells of `ν` through `e` (see `mvOf`). -/
def mvMat {μ ν lam : YoungDiagram} (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) :
    Matrix (Cell ν) (Cell ν) (MvPolynomial (ACoord μ ν lam) ℂ) :=
  mvOf (genXY μ ν lam) e (fun k => C (v k))

/-- **The polynomial `a_v = det M_v`** (note line 684), on the coordinates of `Aset`. -/
def aPoly {μ ν lam : YoungDiagram} (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) :
    MvPolynomial (ACoord μ ν lam) ℂ :=
  (mvMat e v).det

/-- The matrices `a_v X_ν(z_2) - adj(M_v) X M_v` (for `.x`) and `a_v Y_ν(z_2) - adj(M_v) Y M_v`
(for `.y`) of the proof of Lemma 5.1 (note lines 698–701), with `X` and `Y` reindexed by `e`.
Their entries vanish on `Aset` (`WGAOpen.lean`). -/
def relMat {μ ν lam : YoungDiagram} (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) (d : Dir) :
    Matrix (Cell ν) (Cell ν) (MvPolynomial (ACoord μ ν lam) ℂ) :=
  aPoly e v • genNu μ ν lam d - (mvMat e v).adjugate * (genXY μ ν lam d).submatrix e e * mvMat e v

/-- The matrix `XY - YX` with entries in the polynomial ring of the coordinates of `Aset`. -/
def commMat (μ ν lam : YoungDiagram) :
    Matrix (Skew μ lam) (Skew μ lam) (MvPolynomial (ACoord μ ν lam) ℂ) :=
  genXY μ ν lam .x * genXY μ ν lam .y - genXY μ ν lam .y * genXY μ ν lam .x

/-! ## The statements -/

/-- **Lemma 5.1** (`lem:open`, note lines 686–690), first sentence: "`𝒜°_T` is the set of the
points of `𝒜_T` at which `a_v ≠ 0` for at least one `v`."

A point `z` of the zero set of `Aideal μ ν lam` lies in `Aset μ ν lam` exactly when
`a_v(z) ≠ 0` for some `v ∈ ℂ^S`. This holds for every bijection `e` between the cells of `ν` and
the boxes of `λ/μ`. Since the zero set of `Aideal` is `𝒜_T`, the statement says that `Aset` is the
intersection of `𝒜_T` with the union of the open sets `a_v ≠ 0`, which is the note's "so it is open
in `𝒜_T`". -/
def AOpen : Prop :=
  ∀ (μ ν lam : YoungDiagram) (e : Cell ν ≃ Skew μ lam) (z : ACoord μ ν lam → ℂ),
    z ∈ zeroLocus ℂ (Aideal μ ν lam) →
      (z ∈ Aset μ ν lam ↔ ∃ v : Skew μ lam → ℂ, eval z (aPoly e v) ≠ 0)

/-- **Lemma 5.1**, last sentence: every irreducible component of `𝒜_T` contains a point with
`a_v ≠ 0` for some `v`. The irreducible components of `𝒜_T` are the zero sets of the minimal
primes of `Aideal μ ν lam`, and the component of a minimal prime `𝔮` contains a point with
`a_v ≠ 0` exactly when `a_v ∉ 𝔮` (Nullstellensatz). The statement is therefore: for every minimal
prime `𝔮` of `Aideal` there is `v ∈ ℂ^S` with `a_v ∉ 𝔮`.
This is the form that Proposition 6.1 uses (note lines 777–779). There the prime ideals are those
of the local ring `A` of `𝒜_T` at `a_T`, the minimal primes of `A` are generated by the minimal
primes of `Aideal` inside the maximal ideal of the origin, and an element outside such a `𝔮` has
an image outside the prime of `A` generated by `𝔮`. -/
def AOpenComponents : Prop :=
  ∀ (μ ν lam : YoungDiagram) (e : Cell ν ≃ Skew μ lam),
    ∀ 𝔮 ∈ (Aideal μ ν lam).minimalPrimes, ∃ v : Skew μ lam → ℂ, aPoly e v ∉ 𝔮

/-- **The element `a` of the proof of Proposition 6.1** (note lines 779–784), from Lemma 5.1.

There is a polynomial `a` in the ideal generated by the `a_v`, `v ∈ ℂ^S`, such that
* `a` lies in no minimal prime of `Aideal μ ν lam`,
* `a` is a nonzerodivisor modulo `Aideal μ ν lam`: if `a f` vanishes on `Aset`, so does `f`,
* at every point `z` with `a(z) ≠ 0` there is `v` with `a_v(z) ≠ 0`.

The note chooses `a = Σ_j c_j a_{v_j}` with complex numbers `c_j` outside finitely many proper
subspaces of `ℂ^s`. Here `a` is a combination of the `a_v` with polynomial coefficients, obtained by
prime avoidance. The three properties are the ones the proof of Proposition 6.1 uses: "It is
a nonzerodivisor of the reduced ring `A`" (line 781), and a point `y` with `a(y) det G(y) ≠ 0` has
"`a_{v_j}(X, Y) ≠ 0` for some `j`" (lines 782–783). A nonzerodivisor modulo `Aideal` remains a
nonzerodivisor in the localization `A`; this standard fact about localizations is not proved
here. -/
def AOpenAvoid : Prop :=
  ∀ (μ ν lam : YoungDiagram) (e : Cell ν ≃ Skew μ lam),
    ∃ a ∈ Ideal.span (Set.range (aPoly e)),
      (∀ 𝔮 ∈ (Aideal μ ν lam).minimalPrimes, a ∉ 𝔮) ∧
      (∀ f : MvPolynomial (ACoord μ ν lam) ℂ, a * f ∈ Aideal μ ν lam → f ∈ Aideal μ ν lam) ∧
      (∀ z : ACoord μ ν lam → ℂ, eval z a ≠ 0 → ∃ v : Skew μ lam → ℂ, eval z (aPoly e v) ≠ 0)

end

end WGA

end UnionCorr
