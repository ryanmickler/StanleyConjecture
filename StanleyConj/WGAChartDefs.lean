import StanleyConj.WGAStage2
import StanleyConj.WGANested

/-!
# The algebraic window germ theorem: the explicit chart (definitions and statements)

This file states the explicit chart of §2 (`sec:model`, lines 156–334) of
`stanley/hidden_structure_2/window_germ_algebraic.tex` (version of 8 December 2026, numbering of
the build of 8 December 2026, ours and unpublished, called the note), in the coordinates of the
Lean library. The proofs are in the files `WGAChart*.lean`.

## Conventions

As in `UnionChart.lean`, `WindowDefs.lean` and `WGADefs.lean`: the cell `(r, c)` is the monomial
`x^c y^r`, `step .x (r, c) = (r, c + 1)`, `step .y (r, c) = (r + 1, c)`, and `m_b(A, B) = A^c B^r`
for `b = (r, c)` (`cellMat`). The note writes `B_μ` for `μ.cells`, `S` for the boxes of `λ/μ`
(`Window.Skew μ lam`), `X_ρ(z)`, `Y_ρ(z)` for `mulMat ρ z .x`, `mulMat ρ z .y`, `U_ρ` for the
points with `IsChartPoint ρ z`, and `I(z)` for `pointIdeal ρ z`. Vectors of `ℂ^S ⊕ ℂ^{B_μ}` are
functions on `BIdx μ lam = S ⊕ B_μ`, and the block of `S` comes first, as in the note.

## The coordinates of `𝔸`

The note's space is `𝔸 = 𝔸_μ × 𝔸_PQ × gl_S² × 𝔸_ν ∋ (z_1, P, Q, X, Y, z_2)` (line 179). Here its
coordinates are `AVar μ ν lam = ChartVar μ ⊕ PQVar μ lam ⊕ Window.ACoord μ ν lam`. The coordinates
`z_1`, `P`, `Q` and `z_2` are those of the note. The coordinates of `gl_S²` are those of
`Window.ACoord`, the entries of `X - X_T` and `Y - Y_T`, so that the ideal `𝔧` of `𝒜_T` is
`Window.Aideal` without a change of coordinates (`Window.Aset` is the set `𝒜°_T` of the note's
Definition 1.1 (ii) in these coordinates). In these coordinates the point
`p = (0, P_T, Q_T, X_T, Y_T, 0)` of Definition 2.2 is `aPt`: it is `0` except at the coordinates
of `P_T` and `Q_T`.

The domain of `Ψ` is `𝔸_μ × 𝔸_ν × 𝔸_λ × GL_S`. Its coordinates are
`LVar μ ν lam = TVar μ ν lam ⊕ (S × S)`, the coordinates of `WGA.WindowGermTCw`: the chart
coordinates of the triple and the entries of `g - 1` (`gOf`).

## Use in the proof of `WGA.WindowGermTCw`

Note §6, lines 792–797, for `μ ≠ ∅`. Compose three isomorphisms of quotients:
1. `ChartTC`: `ℂ[LVar]/TC_{(0,1)}(𝔏_T × GL_S) ≅ ℂ[AVar]/tcAt (piIdeal μ ν lam) (aPt μ ν lam)`;
2. Proposition 6.1 gives that `piIdeal` and `aIdeal` generate the same ideal of the local ring
   at `p`, and then `tcLocalIdeal` gives
   `tcAt (piIdeal μ ν lam) (aPt μ ν lam) = tcAt (aIdeal μ ν lam) (aPt μ ν lam)`, and when
   `a_T ∉ 𝒜_T` both are `⊤` (note lines 773–777);
3. Corollary 4.5 (from Lemma 4.4, with `derivativeOnto` for the linear parts and their
   degrees): `ℂ[AVar]/tcAt (aIdeal μ ν lam) (aPt μ ν lam)` is isomorphic to
   `ℂ[ACoord ⊕ Fin (2m + n)]/TC((Aideal μ ν lam).map (rename Sum.inl))`, linearly and
   equivariantly, with the degrees (1.1) on the free coordinates.

## Maps with denominators

`Ψ` and `Ψ'` are defined on points with `g⁻¹` and `Ω⁻¹` (Mathlib's inverse of a matrix, which is
the inverse where the determinant is not `0`). Their numerators `psiNum`, `psiInvNum`, polynomial
maps with the denominators `det g` and `det Ω = det G`, are defined in the proofs of `ChartTC`.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

open Window

noncomputable section

variable {R : Type*} [CommRing R]

/-! ## Index sets and vectors -/

/-- The index set of `ℂ^S ⊕ ℂ^{B_μ}`, `S` the boxes of `λ/μ`. -/
abbrev BIdx (μ lam : YoungDiagram) : Type := Skew μ lam ⊕ Cell μ

/-- The cell of an index of `ℂ^S ⊕ ℂ^{B_μ}`. -/
def bcell {μ lam : YoungDiagram} : BIdx μ lam → ℕ × ℕ
  | .inl k => k.1
  | .inr c => c.1

/-- The index in `S ⊕ B_μ` of a cell of `λ`: the note orders the basis of `ℂ^{B_λ}` as `S`, then
`B_μ` (line 238). -/
def toB (μ lam : YoungDiagram) (b : Cell lam) : BIdx μ lam :=
  if h : b.1 ∈ μ.cells then .inr ⟨b.1, h⟩ else .inl ⟨b.1, Finset.mem_sdiff.2 ⟨b.2, h⟩⟩

/-- `m_b(A, B) = A^c B^r` for the cell `b = (r, c)` (note line 80). -/
def cellMat {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n R) (b : ℕ × ℕ) :
    Matrix n n R :=
  A ^ b.2 * B ^ b.1

/-- The basis vector `e_0 = e_{(0,0)}` of `ℂ^{B_μ}` (`0` if `μ = ∅`). -/
def eZeroC (μ : YoungDiagram) : Cell μ → R := fun c => if c.1 = (0, 0) then 1 else 0

/-- The vector `e_0 = e_{(0,0)} ∈ ℂ^{B_μ}` as a vector of `ℂ^S ⊕ ℂ^{B_μ}` (note line 207). -/
def eZero (μ lam : YoungDiagram) : BIdx μ lam → R := Sum.elim 0 (eZeroC μ)

/-! ## The space `𝔸`, its weights and the point `p` -/

/-- The coordinates of `𝔸 = 𝔸_μ × 𝔸_PQ × gl_S² × 𝔸_ν` (note line 179): the chart coordinates
`z_1` of `𝔸_μ`, the coordinates of `𝔸_PQ` (`PQVar`: the component `k ∈ S` of `P_c`, `c ∈ E_x`, or
of `Q_c`, `c ∈ E_y`), the entries of `X - X_T` and `Y - Y_T`, and the chart coordinates `z_2` of
`𝔸_ν` (the last two together are `Window.ACoord`). -/
abbrev AVar (μ ν lam : YoungDiagram) : Type := ChartVar μ ⊕ PQVar μ lam ⊕ ACoord μ ν lam

/-- The degrees of the coordinates of `𝔸` for the torus `𝕋` (note lines 98–99 for `z_1`,
lines 192–194 for `P`, `Q`, lines 119–120 for `X`, `Y`, and lines 98–99 for `z_2`). -/
def aWt (μ ν lam : YoungDiagram) : AVar μ ν lam → TBasis →₀ ℤ :=
  Sum.elim (chartWt μ) (Sum.elim (pqWt μ lam) (wA μ ν lam))

/-- **The point `p = (0, P_T, Q_T, X_T, Y_T, 0)`** of Definition 2.2 (note lines 225–228), in the
coordinates `AVar`: the coordinates of `P` and `Q` are those of `P̃_T` and `Q̃_T` (`ptMat`), and
the others are `0`. -/
def aPt (μ ν lam : YoungDiagram) : AVar μ ν lam → ℂ :=
  Sum.elim 0 (Sum.elim (fun v => ptMat μ lam v.1.1 v.1.2.1 v.1.2.2) 0)

/-! ## The matrices of a point of `𝔸` -/

section Matrices

variable (μ ν lam : YoungDiagram)

/-- The component `z_1 ∈ 𝔸_μ` of a point of `𝔸`. -/
def zOne (y : AVar μ ν lam → R) : ChartVar μ → R := fun v => y (.inl v)

/-- The component `z_2 ∈ 𝔸_ν` of a point of `𝔸`. -/
def zTwo (y : AVar μ ν lam → R) : ChartVar ν → R := fun v => y (.inr (.inr (.inr v)))

/-- `P̃` (for `.x`) and `Q̃` (for `.y`), note lines 175–177: the matrices with rows indexed by `S`
and columns by `B_μ` whose column `c` is `P_c` for `c ∈ E_x` (`xc ∉ B_μ`), `Q_c` for `c ∈ E_y`,
and `0` for the other cells. -/
def pqM (y : AVar μ ν lam → R) (d : Dir) : Matrix (Skew μ lam) (Cell μ) R :=
  fun k c => if h : step d c.1 ∉ μ.cells then y (.inr (.inl ⟨(d, k, c), h⟩)) else 0

/-- `X` (for `.x`) and `Y` (for `.y`): `X_T` or `Y_T` plus the coordinates of `X - X_T` or
`Y - Y_T`. For `R = ℂ` this is `Window.matAt`. -/
def xyM (y : AVar μ ν lam → R) (d : Dir) : Matrix (Skew μ lam) (Skew μ lam) R :=
  fun k l => (if k.1 = step d l.1 then 1 else 0) + y (.inr (.inr (.inl (d, k, l))))

/-- **`𝐗` and `𝐘`** (note (2.2), lines 182–186): the block matrices
`[[X, P̃], [0, X_μ(z_1)]]` and `[[Y, Q̃], [0, Y_μ(z_1)]]` on `ℂ^S ⊕ ℂ^{B_μ}`. -/
def bigM (y : AVar μ ν lam → R) (d : Dir) : Matrix (BIdx μ lam) (BIdx μ lam) R :=
  Matrix.fromBlocks (xyM μ ν lam y d) (pqM μ ν lam y d) 0 (mulMat μ (zOne μ ν lam y) d)

/-- **`ℰ = X Q̃ + P̃ Y_μ(z_1) - Y P̃ - Q̃ X_μ(z_1)`** (note (2.2), line 185), a matrix from
`ℂ^{B_μ}` to `ℂ^S`. -/
def calE (y : AVar μ ν lam → R) : Matrix (Skew μ lam) (Cell μ) R :=
  xyM μ ν lam y .x * pqM μ ν lam y .y + pqM μ ν lam y .x * mulMat μ (zOne μ ν lam y) .y -
    xyM μ ν lam y .y * pqM μ ν lam y .x - pqM μ ν lam y .y * mulMat μ (zOne μ ν lam y) .x

/-- **`w_b = m_b(𝐗, 𝐘) e_0`** (note line 207), for a cell `b`. -/
def wVec (y : AVar μ ν lam → R) (b : ℕ × ℕ) : BIdx μ lam → R :=
  cellMat (bigM μ ν lam y .x) (bigM μ ν lam y .y) b *ᵥ eZero μ lam

/-- **`Ω`** (note (2.4), lines 213–216): the matrix whose columns are the `w_b`, `b ∈ S` and then
`b ∈ B_μ`. -/
def omegaM (y : AVar μ ν lam → R) : Matrix (BIdx μ lam) (BIdx μ lam) R :=
  Matrix.of fun i j => wVec μ ν lam y (bcell j) i

/-- **`G`** (note lines 209–211): the matrix whose column `k ∈ S` is the component `G_k ∈ ℂ^S` of
`w_k = (G_k, π_k)`. -/
def gM (y : AVar μ ν lam → R) : Matrix (Skew μ lam) (Skew μ lam) R :=
  Matrix.of fun k l => wVec μ ν lam y l.1 (.inl k)

end Matrices

/-! ## The matrices of a point of `𝔸_μ × 𝔸_ν × 𝔸_λ × GL_S` -/

section Domain

variable (μ ν lam : YoungDiagram)

/-- The coordinates of `𝔸_μ × 𝔸_ν × 𝔸_λ × GL_S`: the chart coordinates of the triple and the
entries of `g - 1`. These are the coordinates of the left side of `WGA.WindowGermTCw`. -/
abbrev LVar (μ ν lam : YoungDiagram) : Type := TVar μ ν lam ⊕ (Skew μ lam × Skew μ lam)

/-- The degrees of the coordinates of `𝔸_μ × 𝔸_ν × 𝔸_λ × GL_S` for `𝕋`: `wT` on the charts, and
`d(l) - d(k)` on the entry `(k, l)` of `g` (note, Theorem 1.2, lines 135–137), which is
`Window.glWt`. -/
def lWt : LVar μ ν lam → TBasis →₀ ℤ := Sum.elim (wT μ ν lam) (glWt μ lam)

/-- The component `z_1`. -/
def zOneL (x : LVar μ ν lam → R) : ChartVar μ → R := fun v => x (.inl (.inl v))

/-- The component `z_2`. -/
def zTwoL (x : LVar μ ν lam → R) : ChartVar ν → R := fun v => x (.inl (.inr (.inl v)))

/-- The component `z_3`. -/
def zThreeL (x : LVar μ ν lam → R) : ChartVar lam → R := fun v => x (.inl (.inr (.inr v)))

/-- The matrix `g = 1 + (g - 1)`. -/
def gOf (x : LVar μ ν lam → R) : Matrix (Skew μ lam) (Skew μ lam) R :=
  1 + Matrix.of fun k l => x (.inr (k, l))

/-- The entry of `X_λ(z)` (for `.x`) or `Y_λ(z)` (for `.y`) in the row of the cell `a` and the
column of the cell `b`, and `0` if `a` or `b` is not a cell of `λ`. -/
def lamEntry (z : ChartVar lam → R) (d : Dir) (a b : ℕ × ℕ) : R :=
  if ha : a ∈ lam.cells then if hb : b ∈ lam.cells then mulMat lam z d ⟨a, ha⟩ ⟨b, hb⟩ else 0
  else 0

/-- `X_λ(z)` (for `.x`) or `Y_λ(z)` (for `.y`) in the basis of `ℂ^{B_λ}` ordered as `S`, then `B_μ`
(note line 238). Its blocks are the note's `X^{SS}`, `X^{Sμ}`, `X^{μS}`, `X^{μμ}`. -/
def lamBlk (z : ChartVar lam → R) (d : Dir) : Matrix (BIdx μ lam) (BIdx μ lam) R :=
  Matrix.of fun i j => lamEntry lam z d (bcell i) (bcell j)

/-- The column `m_b(X_μ(z), Y_μ(z)) e_0` of `π(z)`, for a cell `b` (note lines 236–237). -/
def piCol (z : ChartVar μ → R) (b : ℕ × ℕ) : Cell μ → R :=
  cellMat (mulMat μ z .x) (mulMat μ z .y) b *ᵥ eZeroC μ

/-- **`π(z_1)`** (note lines 236–237): the matrix from `ℂ^{B_λ}` to `ℂ^{B_μ}` with the columns
`m_b(X_μ(z_1), Y_μ(z_1)) e_0`, `b ∈ B_λ`. -/
def piLam (z : ChartVar μ → R) : Matrix (Cell μ) (Cell lam) R :=
  Matrix.of fun b c => piCol μ z c.1 b

/-- **`π_S`** (note lines 210 and 237): the columns `k ∈ S` of `π(z_1)`. -/
def piS (z : ChartVar μ → R) : Matrix (Cell μ) (Skew μ lam) R :=
  Matrix.of fun b k => piCol μ z k.1 b

end Domain

/-! ## The maps `Ψ` and `Ψ'` -/

section Maps

variable (μ ν lam : YoungDiagram)

/-- **`Ψ`** (note lines 239–244):
`Ψ(z_1, z_2, z_3, g) = (z_1; P̃ = g X^{Sμ}, Q̃ = g Y^{Sμ}; X = g(X^{SS} - X^{Sμ} π_S) g⁻¹,
Y = g(Y^{SS} - Y^{Sμ} π_S) g⁻¹; z_2)`, with `X^{SS}`, `X^{Sμ}` the blocks of `X_λ(z_3)` and
`π_S = π_S(z_1)`. The coordinates of `X` and `Y` are those of `X - X_T` and `Y - Y_T`. The
coordinates of `P`, `Q` are the entries of the columns `c` with `step d c ∉ B_μ`. The other
columns of `g X^{Sμ}` are `0` when `μ ⊆ λ` (note line 248). -/
def psiMap (x : LVar μ ν lam → ℂ) : AVar μ ν lam → ℂ
  | .inl v => zOneL μ ν lam x v
  | .inr (.inl v) =>
      (gOf μ ν lam x * (lamBlk μ lam (zThreeL μ ν lam x) v.1.1).toBlocks₁₂) v.1.2.1 v.1.2.2
  | .inr (.inr (.inl v)) =>
      (gOf μ ν lam x * ((lamBlk μ lam (zThreeL μ ν lam x) v.1).toBlocks₁₁ -
          (lamBlk μ lam (zThreeL μ ν lam x) v.1).toBlocks₁₂ * piS μ lam (zOneL μ ν lam x)) *
        (gOf μ ν lam x)⁻¹) v.2.1 v.2.2 - (if v.2.1.1 = step v.1 v.2.2.1 then 1 else 0)
  | .inr (.inr (.inr v)) => zTwoL μ ν lam x v

/-- **`Ψ'`** (note lines 245–247): `Ψ'(y) = (z_1, z_2, z_3, G)`, where the coordinate `z^x_{b,c}`
of `z_3` is the entry `(b, c)` of `Ω⁻¹ 𝐗 Ω` and `z^y_{b,c}` that of `Ω⁻¹ 𝐘 Ω`. The last
coordinates are the entries of `G - 1`. -/
def psiInv (y : AVar μ ν lam → ℂ) : LVar μ ν lam → ℂ
  | .inl (.inl v) => zOne μ ν lam y v
  | .inl (.inr (.inl v)) => zTwo μ ν lam y v
  | .inl (.inr (.inr v)) =>
      ((omegaM μ ν lam y)⁻¹ * bigM μ ν lam y v.1.1 * omegaM μ ν lam y)
        (toB μ lam v.1.2.1) (toB μ lam v.1.2.2)
  | .inr p => gM μ ν lam y p.1 p.2 - (if p.1 = p.2 then 1 else 0)

end Maps

/-! ## The sets and ideals of Definition 2.2 and Proposition 2.3 -/

section Sets

variable (μ ν lam : YoungDiagram)

/-- **`𝒳^c`** (Proposition 2.3 (ii), note lines 257–258): the points `y ∈ D_G` (`det G ≠ 0`) with
`z_1 ∈ U_μ`, `ℰ(y) = 0` and `XY = YX`. -/
def xcSet : Set (AVar μ ν lam → ℂ) :=
  {y | (gM μ ν lam y).det ≠ 0 ∧ IsChartPoint μ (zOne μ ν lam y) ∧ calE μ ν lam y = 0 ∧
    xyM μ ν lam y .x * xyM μ ν lam y .y = xyM μ ν lam y .y * xyM μ ν lam y .x}

/-- **`Π°`** (Definition 2.2, note line 222): the points `y ∈ D_G` with `z_1 ∈ U_μ`, `ℰ(y) = 0` and
`(X, Y, z_2) ∈ 𝒜°_T`. -/
def piOSet : Set (AVar μ ν lam → ℂ) :=
  {y | (gM μ ν lam y).det ≠ 0 ∧ IsChartPoint μ (zOne μ ν lam y) ∧ calE μ ν lam y = 0 ∧
    (fun v => y (.inr (.inr v))) ∈ Aset μ ν lam}

/-- **`Π°_dis`** (Definition 2.2, note line 223): the points of `Π°` with `I(z_1) + I(z_2) = R`. -/
def piDisSet : Set (AVar μ ν lam → ℂ) :=
  {y | y ∈ piOSet μ ν lam ∧ pointIdeal μ (zOne μ ν lam y) ⊔ pointIdeal ν (zTwo μ ν lam y) = ⊤}

/-- **The ideal of `Π`** (Definition 2.2, note line 225: `Π` is the Zariski closure of `Π°_dis` in
`𝔸`): the polynomials on `𝔸` that vanish on `Π°_dis`. -/
def piIdeal : Ideal (MvPolynomial (AVar μ ν lam) ℂ) := vanishingIdeal ℂ (piDisSet μ ν lam)

/-- **`𝔞`** (Definition 2.2, note lines 219–220): the ideal generated by `𝔠_μ` (`chartIdeal μ`),
by the entries of `ℰ`, and by the ideal `𝔧` of the polynomials in `(X, Y, z_2)` that vanish on
`𝒜°_T` (`Window.Aideal`). -/
def aIdeal : Ideal (MvPolynomial (AVar μ ν lam) ℂ) :=
  (chartIdeal μ).map (rename Sum.inl) ⊔
    Ideal.span (Set.range fun p : Skew μ lam × Cell μ =>
      calE μ ν lam (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ) p.1 p.2) ⊔
    (Aideal μ ν lam).map (rename (Sum.inr ∘ Sum.inr))

/-- **The domain of Proposition 2.3 (ii)** (note line 257): the points `(z_1, z_2, z_3, g)` with
`(z_1, z_3) ∈ N` (`nestedSet`: `z_1 ∈ U_μ`, `z_3 ∈ U_λ`, `I(z_3) ⊆ I(z_1)`) and `g ∈ GL_S`. -/
def nestDom : Set (LVar μ ν lam → ℂ) :=
  {x | Sum.elim (zOneL μ ν lam x) (zThreeL μ ν lam x) ∈ nestedSet μ lam ∧ (gOf μ ν lam x).det ≠ 0}

/-- **`𝔏°_T × GL_S`** (note line 262): the points `(z_1, z_2, z_3, g)` with
`(z_1, z_2, z_3) ∈ 𝔏°_T` (`unionSet`) and `g ∈ GL_S`. -/
def unionGL : Set (LVar μ ν lam → ℂ) :=
  {x | (fun v => x (.inl v)) ∈ unionSet μ ν lam ∧ (gOf μ ν lam x).det ≠ 0}

/-- **`𝔏_T × GL_S`** (Proposition 2.4, note line 307): the points `(z, g)` with `z` in the zero set
of `unionIdeal`, the vanishing ideal of `𝔏°_T`, and `g ∈ GL_S`. The zero set of `unionIdeal` is
the Zariski closure `𝔏_T`. -/
def unionClosGL : Set (LVar μ ν lam → ℂ) :=
  {x | (∀ f ∈ unionIdeal μ ν lam, eval (fun v => x (.inl v)) f = 0) ∧ (gOf μ ν lam x).det ≠ 0}

/-- **`Π ∩ D_G`** (Proposition 2.4, note line 307): the points of the zero set of `piIdeal` (the
closure `Π`) with `det G ≠ 0`. -/
def piClosDG : Set (AVar μ ν lam → ℂ) :=
  {y | (∀ f ∈ piIdeal μ ν lam, eval y f = 0) ∧ (gM μ ν lam y).det ≠ 0}

end Sets

/-! ## The statements -/

/-- **Lemma 2.1** (`lem:trivial`, note lines 196–205): "The column `c` of `ℰ` is `0`, as a
polynomial, for every `c ∈ B°`. So `ℰ = 0` is a system of `n(ℓ + μ_0 - 1)` equations, one vector of
`ℂ^S` for each `c ∈ B^∂`."

Here `B°` is the set of the cells `c` with `xyc ∈ B_μ` (note lines 163–165), `ℰ` is `calE` at the
generic point of `𝔸` (the coordinate functions `X`), and the count is (2.1) (note lines 167–172):
for `μ ≠ ∅`, `|B^∂| = ℓ + μ_0 - 1`, with `ℓ = μ.colLen 0` the number of rows and
`μ_0 = μ.rowLen 0` the number of columns. -/
def TrivialColumns : Prop :=
  (∀ (μ ν lam : YoungDiagram) (k : Skew μ lam) (c : Cell μ), step .x (step .y c.1) ∈ μ.cells →
    calE μ ν lam (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ) k c = 0) ∧
  ∀ μ : YoungDiagram, (0, 0) ∈ μ.cells → (bdCells μ).card + 1 = μ.colLen 0 + μ.rowLen 0

/-- **Proposition 2.3** (`prop:nested`, note lines 251–263). For `μ ⊆ λ` and `μ ≠ ∅`:
(i) A point `(z_1, z_3)` of `U_μ × U_λ` lies in `N` (`I(z_3) ⊆ I(z_1)`) exactly when
`π(z_1) X_λ(z_3) = X_μ(z_1) π(z_1)` and `π(z_1) Y_λ(z_3) = Y_μ(z_1) π(z_1)`.

(ii) `Ψ` maps the set of the `(z_1, z_2, z_3, g)` with `(z_1, z_3) ∈ N` (`nestDom`) bijectively
onto the set `𝒳^c` (`xcSet`), with inverse `Ψ'`: `Ψ' ∘ Ψ` and `Ψ ∘ Ψ'` are the identity on
`nestDom` and `xcSet`. The identity `G ∘ Ψ = g` is the last component of `Ψ' ∘ Ψ = id`.
(iii) For `(z_1, z_3) ∈ N` and `g ∈ GL_S`, the matrices `X`, `Y` of `Ψ(z_1, z_2, z_3, g)` are the
matrices of `x` and `y` on `I(z_1)/I(z_3)` in a basis. With `ℂ[x, y]/I(z_3) = ℂ^{B_λ}` (note
lines 86–92, `chart_monomialBasis`), there is an injective linear map `β : ℂ^S → ℂ^{B_λ}` whose
image is the set of the vectors `f(X_λ, Y_λ) e_0` with `f ∈ I(z_1)`, with `X_λ β = β X` and
`Y_λ β = β Y`.
(iv) `Ψ(𝔏°_T × GL_S) = Π°_dis`. -/
def NestedChart : Prop :=
  ∀ μ ν lam : YoungDiagram, μ ≤ lam → (0, 0) ∈ μ.cells →
    (∀ (z1 : ChartVar μ → ℂ) (z3 : ChartVar lam → ℂ), IsChartPoint μ z1 → IsChartPoint lam z3 →
      (pointIdeal lam z3 ≤ pointIdeal μ z1 ↔
        ∀ d, piLam μ lam z1 * mulMat lam z3 d = mulMat μ z1 d * piLam μ lam z1)) ∧
    (∀ x ∈ nestDom μ ν lam,
      psiMap μ ν lam x ∈ xcSet μ ν lam ∧ psiInv μ ν lam (psiMap μ ν lam x) = x) ∧
    (∀ y ∈ xcSet μ ν lam,
      psiInv μ ν lam y ∈ nestDom μ ν lam ∧ psiMap μ ν lam (psiInv μ ν lam y) = y) ∧
    (∀ x ∈ nestDom μ ν lam, ∃ β : (Skew μ lam → ℂ) →ₗ[ℂ] (Cell lam → ℂ),
      Function.Injective β ∧
      Set.range β = {v | ∃ f ∈ pointIdeal μ (zOneL μ ν lam x),
        evalPair (mulMat lam (zThreeL μ ν lam x) .x) (mulMat lam (zThreeL μ ν lam x) .y) f *ᵥ
          eZeroC lam = v} ∧
      ∀ (d : Dir) (u : Skew μ lam → ℂ),
        β (xyM μ ν lam (psiMap μ ν lam x) d *ᵥ u) = mulMat lam (zThreeL μ ν lam x) d *ᵥ β u) ∧
    psiMap μ ν lam '' unionGL μ ν lam = piDisSet μ ν lam

/-- **Proposition 2.4** (`prop:chart`, note lines 306–311): "`Ψ` restricts to an isomorphism of
varieties `𝔏_T × GL_S → Π ∩ D_G`, with the inverse `Ψ'`. It is equivariant for `𝕋`, and
`Ψ(0, 1) = p`. So `0 ∈ 𝔏_T` exactly when `p ∈ Π`." The statement on the graded rings is
`ChartTC`. For `μ ⊆ λ` and `μ ≠ ∅`, the parts are:
* `Ψ(0, 1) = p` and `Ψ'(p) = (0, 1)` (the point `0` of `LVar` is `(0, 1)`);
* `Ψ` and `Ψ'` are regular on `D_g` and `D_G`: each coordinate is a polynomial divided by a power of
  `det g`, respectively `det G`;
* `Ψ` maps `𝔏_T × GL_S` into `Π ∩ D_G`, `Ψ'` maps `Π ∩ D_G` into `𝔏_T × GL_S`, and the two
  composites are the identity;
* `Ψ` is equivariant for `𝕋` (`Window.AidealAux.torusAct`, with the degrees `lWt` and `aWt`);
* `0 ∈ 𝔏_T` (`OnUnion`) exactly when `p ∈ Π`. -/
def ChartIso : Prop :=
  ∀ μ ν lam : YoungDiagram, μ ≤ lam → (0, 0) ∈ μ.cells →
    psiMap μ ν lam 0 = aPt μ ν lam ∧ psiInv μ ν lam (aPt μ ν lam) = 0 ∧
    (∀ w : AVar μ ν lam, ∃ (f : MvPolynomial (LVar μ ν lam) ℂ) (k : ℕ),
      ∀ x, (gOf μ ν lam x).det ≠ 0 → psiMap μ ν lam x w = eval x f / (gOf μ ν lam x).det ^ k) ∧
    (∀ v : LVar μ ν lam, ∃ (f : MvPolynomial (AVar μ ν lam) ℂ) (k : ℕ),
      ∀ y, (gM μ ν lam y).det ≠ 0 → psiInv μ ν lam y v = eval y f / (gM μ ν lam y).det ^ k) ∧
    (∀ x ∈ unionClosGL μ ν lam,
      psiMap μ ν lam x ∈ piClosDG μ ν lam ∧ psiInv μ ν lam (psiMap μ ν lam x) = x) ∧
    (∀ y ∈ piClosDG μ ν lam,
      psiInv μ ν lam y ∈ unionClosGL μ ν lam ∧ psiMap μ ν lam (psiInv μ ν lam y) = y) ∧
    (∀ (τ : TBasis → ℂˣ) (x : LVar μ ν lam → ℂ), (gOf μ ν lam x).det ≠ 0 →
      psiMap μ ν lam (AidealAux.torusAct (lWt μ ν lam) τ x) =
        AidealAux.torusAct (aWt μ ν lam) τ (psiMap μ ν lam x)) ∧
    (OnUnion μ ν lam ↔ ∀ f ∈ piIdeal μ ν lam, eval (aPt μ ν lam) f = 0)

/-- **The tangent cones of `𝔏_T × GL_S` at `(0, 1)` and of `Π` at `p`** (Proposition 2.4, last
sentence, note lines 309–310: "`gr_{(0,1)}(𝔏_T × GL_S) ≅ gr_p(Π)`, homogeneously for `𝕋`"), for
`μ ⊆ λ` and `μ ≠ ∅`.

The graded rings are replaced by the quotients by the tangent cone ideals (`WGADefs.lean`).
The left side is exactly the left side of `WGA.WindowGermTCw`: the ideal of `𝔏_T × GL_S` in the
coordinates `(z, g - 1)` is `(unionIdeal μ ν lam).map (rename Sum.inl)`, the vanishing ideal of
`𝔏°_T × gl_S` (`mem_map_rename_inl_vanishing`), and these coordinates are centred at `(0, 1)`.
The right side is `tcAt (piIdeal μ ν lam) (aPt μ ν lam)`, the tangent cone at `p` of `Π`. The
isomorphism sends each coordinate to the class of a linear form (`IsLinearIso`) of the same
degree for `𝕋` and the total degree (`IsEquivariant` for `refineW TBasis.deg`), with the degrees of
`WGA.WindowGermTCw` on the left. It is used in the proof of `WGA.WindowGermTCw` (module docstring,
"Use in the proof"). The case `μ = ∅` is note §7 and is not covered here. -/
def ChartTC : Prop :=
  ∀ μ ν lam : YoungDiagram, μ ≤ lam → (0, 0) ∈ μ.cells →
    ∃ e : (MvPolynomial (LVar μ ν lam) ℂ ⧸
          tangentConeIdeal ((unionIdeal μ ν lam).map (rename Sum.inl))) ≃ₐ[ℂ]
        (MvPolynomial (AVar μ ν lam) ℂ ⧸ tcAt (piIdeal μ ν lam) (aPt μ ν lam)),
      IsLinearIso e ∧
      IsEquivariant (refineW TBasis.deg (lWt μ ν lam))
        (refineW TBasis.deg (aWt μ ν lam)) e

end

end WGA

end UnionCorr
