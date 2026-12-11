import StanleyConj.GeoMoments
import StanleyConj.Partition
import StanleyConj.Jack
import StanleyConj.Macdonald
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic.DeriveFintype

/-!
# The union correspondence in Haiman's charts

This file defines the charts of the Hilbert schemes of points of the plane, the union
correspondence in the charts, its tangent cone and its classes, for the statements of the
conjectures of the two notes listed next. It has no `sorry`.

**Sources.**
* `union_correspondence_note.tex` (`stanley/hidden_structure_2/`, version of 7 December 2026),
  §§1–2, and `germ_theorem_note.tex` (same directory), ours and unpublished, called the notes.
* M. Haiman, *t,q-Catalan numbers and the Hilbert scheme*, Discrete Math. 193 (1998), 201–224,
  Propositions 2.1 and 2.4, for the charts `U_μ`.
* I. Grojnowski, *Instantons and affine algebras I: the Hilbert scheme and vertex operators*,
  Math. Res. Lett. 3 (1996), 275–291, for the union correspondence.

**Hilbert schemes through charts.** No Hilbert scheme is constructed. For a partition `μ` of `k`,
the ideals `I ⊂ ℂ[x, y]` for which the monomials of `μ` are a basis of `ℂ[x, y]/I` form an open
set `U_μ` of `H_k` (Haiman). Such an ideal is determined by the matrices `X`, `Y` of
multiplication by `x` and `y` on `ℂ[x, y]/I` in the monomial basis, and `I = {f : f(X, Y) = 0}`.
The cell `(i, j)` of `μ` (row `i`, column `j`, numbered from `0`) is the monomial `x^j y^i`.

* If `x · m_c` is a monomial of `μ`, the column `c` of `X` is the basis vector of that monomial,
  and similarly for `y`. The other entries are the coordinates of `U_μ` (`ChartVar μ`), and the
  equations of `U_μ` are the entries of `XY - YX` (`chartIdeal μ`). A pair of commuting matrices
  of this form has the cyclic vector `m_{(0,0)}`, so it defines an ideal with the monomial basis.
* The torus `𝕋 = (ℂ^×)²` scales `x` and `y`. The entry of `X` in row `b` and column `c` has the
  degree `(1, 0) + deg m_c - deg m_b`, the entry of `Y` the degree `(0, 1) + deg m_c - deg m_b`
  (`chartWt`). A coordinate of degree `(d, e)` has the weight `d ε₁ + e ε₂`. These are the
  conventions of the notes (`union_correspondence_note.tex` §1, `germ_theorem_note.tex` §1).
  Every coordinate has a nonzero weight, and the monomial ideal `I_μ` is the origin.

**The union correspondence.** For a triple `T = (μ, ν; λ)` the chart of `H_{|μ|} × H_{|ν|} × H_{|λ|}`
at `I_T = (I_μ, I_ν, I_λ)` has the coordinates `TVar μ ν lam`. The union correspondence `𝔏` is the
closure of the triples `(I_1, I_2, I_1 ∩ I_2)` with `I_1 + I_2 = ℂ[x, y]` (Grojnowski). Its
intersection with the open chart is the closure, in the chart, of the chart points of that set,
because closure commutes with restriction to an open set. So `unionIdeal μ ν lam`, the vanishing
ideal of `unionSet μ ν lam`, is the ideal of `𝔏` in the chart, and `I_T ∈ 𝔏` is `OnUnion`.

**Tangent cones, classes and `K`-polynomials.** The tangent cone of `𝔏` at `I_T` is given by the
ideal of the forms of lowest degree (`tangentConeIdeal`). It is homogeneous for the total degree,
so the grading by `ℤ² × ℤ` (weight, total degree), `TBasis`, is positive, and `Geo.kPoly`, `Geo.mdeg`
apply. Forgetting the last coordinate gives the `𝕋`-equivariant `K`-polynomial and class
(`kEval`, `evalJack`, `projT`). This avoids graded free resolutions for the grading by `𝕋`, which
is not positive.

The chart space `A_T` contains the tangent space `V_T = T_{I_T} U_T` of the chart, which is
given by `tangentConeIdeal (chartIdealT μ ν lam)` (the chart is smooth). The tangent cone of `𝔏`
lies in `V_T`, and its class in `A_T` is its class in `V_T` times the class of `V_T` in `A_T`; the
same holds for `K`-polynomials. The conjectures are therefore stated multiplied by the class or
the `K`-polynomial of `V_T` (`classTS`, `kTS`), with no choice of coordinates on `V_T`.
-/

open MvPolynomial

namespace UnionCorr

noncomputable section

/-! ## Charts of the Hilbert schemes of points of the plane -/

/-- The plane ring `ℂ[x, y]`, with `x = X 0` and `y = X 1`. -/
abbrev Plane := MvPolynomial (Fin 2) ℂ

/-- The cells of `μ`. The cell `(i, j)` (row `i`, column `j`) is the monomial `x^j y^i`. -/
abbrev Cell (μ : YoungDiagram) := {c : ℕ × ℕ // c ∈ μ.cells}

-- `deriving Fintype` for an enumeration type needs this option in Mathlib v4.33.1
-- (as in Mathlib's own test `MathlibTest/DeriveFintype.lean`).
set_option backward.isDefEq.respectTransparency false in
/-- The two coordinates `x`, `y` of the plane. -/
inductive Dir
  | x
  | y
  deriving DecidableEq, Fintype

/-- The cell of `x · m_c` (one column to the right) or of `y · m_c` (one row down). -/
def step : Dir → ℕ × ℕ → ℕ × ℕ
  | .x, c => (c.1, c.2 + 1)
  | .y, c => (c.1 + 1, c.2)

/-- The coordinates of the chart `U_μ`: the entry in row `b` and column `c` of the matrix of `x`
(or `y`) when `x · m_c` (or `y · m_c`) is not a monomial of `μ`. -/
def ChartVar (μ : YoungDiagram) : Type :=
  {v : Dir × Cell μ × Cell μ // step v.1 v.2.2.1 ∉ μ.cells}

instance (μ : YoungDiagram) : Fintype (ChartVar μ) := by
  unfold ChartVar; infer_instance

instance (μ : YoungDiagram) : DecidableEq (ChartVar μ) := by
  unfold ChartVar; infer_instance

/-- The matrix of multiplication by `x` or `y` in the monomial basis of `μ`, with the free
entries `z`. -/
def mulMat {S : Type*} [CommRing S] (μ : YoungDiagram) (z : ChartVar μ → S) (d : Dir) :
    Matrix (Cell μ) (Cell μ) S :=
  fun b c => if h : step d c.1 ∉ μ.cells then z ⟨(d, b, c), h⟩
    else if b.1 = step d c.1 then 1 else 0

/-- The generic matrices over the coordinate ring of the chart space. -/
def genMat (μ : YoungDiagram) (d : Dir) : Matrix (Cell μ) (Cell μ) (MvPolynomial (ChartVar μ) ℂ) :=
  mulMat μ X d

/-- The equations of `U_μ`: the entries of `XY - YX`. -/
def chartIdeal (μ : YoungDiagram) : Ideal (MvPolynomial (ChartVar μ) ℂ) :=
  Ideal.span (Set.range fun p : Cell μ × Cell μ =>
    (genMat μ .x * genMat μ .y - genMat μ .y * genMat μ .x) p.1 p.2)

/-- An `R`-point of the chart `U_μ` is an assignment for which the two matrices commute. -/
def IsChartPoint {R : Type*} [CommRing R] (μ : YoungDiagram) (z : ChartVar μ → R) : Prop :=
  mulMat μ z .x * mulMat μ z .y = mulMat μ z .y * mulMat μ z .x

/-- `f(A, B) = Σ_d f_d A^{d_x} B^{d_y}` for a polynomial `f ∈ R[x, y]` and matrices `A`, `B`. For
commuting matrices this is the evaluation homomorphism. -/
def evalPair {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) (f : MvPolynomial (Fin 2) R) : Matrix n n R :=
  (AddMonoidAlgebra.coeff f).sum fun d a => a • (A ^ d 0 * B ^ d 1)

/-- The ideal of a point of `U_μ`: the polynomials `f` with `f(X, Y) = 0`. For a point of `U_μ`
the set of these polynomials is already an ideal. -/
def pointIdeal {R : Type*} [CommRing R] (μ : YoungDiagram) (z : ChartVar μ → R) :
    Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {f | evalPair (mulMat μ z .x) (mulMat μ z .y) f = 0}

/-! ## Weights -/

set_option backward.isDefEq.respectTransparency false in
/-- The basis of `ℤ² × ℤ`: the weights `ε₁`, `ε₂` of `𝕋` and the total degree. -/
inductive TBasis
  | e1
  | e2
  | deg
  deriving DecidableEq, Fintype

/-- The degree `(j, i)` of the monomial `x^j y^i` of the cell `(i, j)`, as `j ε₁ + i ε₂`. -/
def cellWt (c : ℕ × ℕ) : TBasis →₀ ℤ :=
  Finsupp.single .e1 (c.2 : ℤ) + Finsupp.single .e2 (c.1 : ℤ)

/-- The weight of `x` or `y`. -/
def dirWt : Dir → TBasis →₀ ℤ
  | .x => Finsupp.single .e1 1
  | .y => Finsupp.single .e2 1

/-- The weight of a coordinate of `U_μ`: the entry in row `b` and column `c` of the matrix of
`x` (or `y`) has the weight `deg x + deg m_c - deg m_b` (or with `deg y`). -/
def chartWt (μ : YoungDiagram) (v : ChartVar μ) : TBasis →₀ ℤ :=
  dirWt v.1.1 + cellWt v.1.2.2.1 - cellWt v.1.2.1.1

/-! ## Triples -/

/-- The coordinates of the chart of `H_{|μ|} × H_{|ν|} × H_{|λ|}` at `(I_μ, I_ν, I_λ)`. -/
abbrev TVar (μ ν lam : YoungDiagram) : Type := ChartVar μ ⊕ ChartVar ν ⊕ ChartVar lam

/-- The weights of the coordinates of a triple, by `𝕋`. -/
def wT (μ ν lam : YoungDiagram) : TVar μ ν lam → TBasis →₀ ℤ :=
  Sum.elim (chartWt μ) (Sum.elim (chartWt ν) (chartWt lam))

/-- The weights by `𝕋` and the total degree: a positive grading. -/
def wT' (μ ν lam : YoungDiagram) (v : TVar μ ν lam) : TBasis →₀ ℤ :=
  wT μ ν lam v + Finsupp.single .deg 1

/-- The first of the three components of a point of the chart space of a triple: its point of the
chart space of `μ`. -/
def comp1 {μ ν lam : YoungDiagram} (z : TVar μ ν lam → ℂ) : ChartVar μ → ℂ := z ∘ Sum.inl

/-- The second component. -/
def comp2 {μ ν lam : YoungDiagram} (z : TVar μ ν lam → ℂ) : ChartVar ν → ℂ :=
  z ∘ Sum.inr ∘ Sum.inl

/-- The third component. -/
def comp3 {μ ν lam : YoungDiagram} (z : TVar μ ν lam → ℂ) : ChartVar lam → ℂ :=
  z ∘ Sum.inr ∘ Sum.inr

/-- The chart points of the triples `(I_1, I_2, I_1 ∩ I_2)` with `I_1 + I_2 = ℂ[x, y]`. -/
def unionSet (μ ν lam : YoungDiagram) : Set (TVar μ ν lam → ℂ) :=
  {z | IsChartPoint μ (comp1 z) ∧ IsChartPoint ν (comp2 z) ∧ IsChartPoint lam (comp3 z) ∧
    pointIdeal μ (comp1 z) ⊔ pointIdeal ν (comp2 z) = ⊤ ∧
    pointIdeal lam (comp3 z) = pointIdeal μ (comp1 z) ⊓ pointIdeal ν (comp2 z)}

/-- The ideal of the union correspondence `𝔏_{|μ|,|ν|}` in the chart at `I_T`: the vanishing
ideal of `unionSet`. -/
def unionIdeal (μ ν lam : YoungDiagram) : Ideal (MvPolynomial (TVar μ ν lam) ℂ) :=
  vanishingIdeal ℂ (unionSet μ ν lam)

/-- `I_T ∈ 𝔏`: the origin of the chart lies in the zero set of `unionIdeal`. -/
def OnUnion (μ ν lam : YoungDiagram) : Prop :=
  ∀ f ∈ unionIdeal μ ν lam, constantCoeff f = 0

/-- The equations of the chart `U_μ × U_ν × U_λ`. -/
def chartIdealT (μ ν lam : YoungDiagram) : Ideal (MvPolynomial (TVar μ ν lam) ℂ) :=
  Ideal.map (rename Sum.inl) (chartIdeal μ) ⊔
    Ideal.map (rename (Sum.inr ∘ Sum.inl)) (chartIdeal ν) ⊔
    Ideal.map (rename (Sum.inr ∘ Sum.inr)) (chartIdeal lam)

/-! ## Tangent cones -/

/-- The least total degree of a monomial of `f` (`0` for `f = 0`). -/
def lowDeg {σ : Type*} (f : MvPolynomial σ ℂ) : ℕ :=
  if h : f.support.Nonempty then (f.support.image Finsupp.degree).min' (h.image _) else 0

/-- The form of lowest degree of `f`. -/
def lowForm {σ : Type*} (f : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  homogeneousComponent (lowDeg f) f

/-- The ideal of the tangent cone at the origin of the subscheme with ideal `J`: the ideal
generated by the forms of lowest degree of the elements of `J`. -/
def tangentConeIdeal {σ : Type*} (J : Ideal (MvPolynomial σ ℂ)) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span (lowForm '' J)

/-- `𝒦(TC_T)` in the chart space, for the grading by `𝕋` and the total degree. -/
def kTC (μ ν lam : YoungDiagram) : (TBasis →₀ ℤ) → ℤ :=
  Geo.kPoly (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam))

/-- `[TC_T]` in the chart space, for the grading by `𝕋` and the total degree. -/
def classTC (μ ν lam : YoungDiagram) : MvPolynomial TBasis ℚ :=
  Geo.mdeg (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam))

/-- `𝒦(V_T)` of the tangent space `V_T` of the chart, in the chart space. -/
def kTS (μ ν lam : YoungDiagram) : (TBasis →₀ ℤ) → ℤ :=
  Geo.kPoly (wT' μ ν lam) (tangentConeIdeal (chartIdealT μ ν lam))

/-- `[V_T]` of the tangent space `V_T` of the chart, in the chart space. -/
def classTS (μ ν lam : YoungDiagram) : MvPolynomial TBasis ℚ :=
  Geo.mdeg (wT' μ ν lam) (tangentConeIdeal (chartIdealT μ ν lam))

/-! ## Specializations -/

/-- The restriction from `𝕋 × ℂ^×` to `𝕋`: `ε₁ ↦ ε₁`, `ε₂ ↦ ε₂`, total degree `↦ 0`, into
`ℚ[ε₁, ε₂]`. -/
def projT : MvPolynomial TBasis ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval fun b => match b with
    | .e1 => X 0
    | .e2 => X 1
    | .deg => 0

/-- The restriction to `𝕋` followed by `ε₁ = α`, `ε₂ = -1`, into `ℚ(α)`. -/
def evalJack : MvPolynomial TBasis ℚ →ₐ[ℚ] RatFunc ℚ :=
  aeval fun b => match b with
    | .e1 => jackAlpha
    | .e2 => -1
    | .deg => 0

/-- `Σ_γ K_γ u^{γ_1} v^{γ_2}`: a `K`-polynomial for the grading by `𝕋` and the total degree,
restricted to `𝕋` and evaluated at `e^{ε₁} = u`, `e^{ε₂} = v`. -/
def kEval {F : Type*} [Field F] (u v : F) (K : (TBasis →₀ ℤ) → ℤ) : F :=
  ∑ᶠ γ, (K γ : F) * u ^ γ .e1 * v ^ γ .e2

/-- The monomial of Claim K: `∏_{b∈μ} q^{arm b} ∏_{b∈ν} q^{arm b} ∏_{b∈λ} t^{leg b + 1}`. -/
def macMono {F : Type*} [Field F] (q t : F) (μ ν lam : YoungDiagram) : F :=
  (∏ c ∈ μ.cells, q ^ μ.arm c) * (∏ c ∈ ν.cells, q ^ ν.arm c) *
    ∏ c ∈ lam.cells, t ^ (lam.leg c + 1)

end

end UnionCorr
