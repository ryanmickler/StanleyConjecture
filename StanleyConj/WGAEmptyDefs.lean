import StanleyConj.WGAChartTC
import StanleyConj.WGAChartNested
import StanleyConj.GenWindowGerm

/-!
# The algebraic window germ theorem for `μ = ∅`: definitions

Defines the space `𝔸`, the maps `Ψ`, `Ψ'` and their numerators for the case `μ = ∅` of the
algebraic window germ theorem.

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished, called
the note below), §7 (`sec:empty`, lines 805–822).

For `μ = ∅`: `m = 0`, `S = B_λ`, `X_T = X_λ(0)`, `Y_T = Y_λ(0)`, and
`𝔏°_T` is the set of the `(z_2, z_3) ∈ U_ν × U_λ` with `I(z_2) = I(z_3)`. The note puts
`𝔸 := ℂ^S × gl_S² × 𝔸_ν ∋ (v, X, Y, z_2)`, lets `G` be the matrix with the columns
`m_b(X, Y) v`, `b ∈ B_λ`, and defines
`Ψ(z_2, z_3, g) := (g e_0, g X_λ(z_3) g⁻¹, g Y_λ(z_3) g⁻¹, z_2)` and
`Ψ'(v, X, Y, z_2) := (z_2, z_3, G)`, with `z_3` the coordinates of `G⁻¹ X G` and `G⁻¹ Y G`.
Here `𝒜°_T = Window.Aset ⊥ ν lam` (the note's Definition 1.1 (ii)) is the set of the points
`(X, Y, z_2)` with `XY = YX`, `(X, Y)` cyclic, `z_2 ∈ U_ν` and `I(z_2)` the annihilator of `ℂ^S`,
`𝒜_T` is its closure, and `a_T = (X_T, Y_T, 0)`.

## Conventions

As in `UnionChart.lean`, `WindowDefs.lean` and `WGAChartDefs.lean`: the cell `(r, c)` is the
monomial `x^c y^r`, `m_b(A, B) = A^c B^r` (`cellMat`), and `d(b) = cellWt b`. For `μ = ⊥` the boxes
of `λ/μ` (`Window.Skew ⊥ lam`) are the cells of `λ`, and `eS` identifies the two index types.

## The coordinates

* The domain of `Ψ` is `𝔸_∅ × 𝔸_ν × 𝔸_λ × GL_S`, with the coordinates `LVar ⊥ ν lam` of
  `WGAChartDefs.lean` (the chart coordinates of the triple, `ChartVar ⊥` being empty, and the
  entries of `g - 1`).
* The space `𝔸` has the coordinates `EVar ν lam F = Window.ACoord ⊥ ν lam ⊕ F`: the entries of
  `X - X_T` and `Y - Y_T`, the chart coordinates `z_2` of `𝔸_ν`, and the coordinates of `v - e_0`,
  indexed by a type `F` with a bijection `ι : F ≃ S`. These are the coordinates of the right side
  of `WGA.WindowGermTCw` for `F = Fin (2 * |∅| + |ν|)`, and the point `(e_0, a_T)` is `0`.
* The degree of the coordinate `j ∈ F` is `-d(ι j)` (`lE`), the degree of the entry `ι j` of `v`
  (the note: the coordinates of the free factor `ℂ^S` have the degrees `-d(k)`).

## Maps with denominators

`psiE` and `psiEInv` are `Ψ` and `Ψ'` in these coordinates, with Mathlib's inverse of a matrix.
Their numerators `psiENumR`, `psiEInvNumR` replace `g⁻¹` and `G⁻¹` by the adjugates; the
denominators are `det g` (`psiDen ⊥ ν lam` of `WGAChartNum.lean`) and `det G` (`psiEInvDen`).
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

namespace Empty

open Window

noncomputable section

variable {R : Type*} [CommRing R]

/-! ## The empty diagram -/

instance isEmpty_cell_bot : IsEmpty (Cell (⊥ : YoungDiagram)) :=
  ⟨fun c => by
    obtain ⟨b, hb⟩ := c
    rw [YoungDiagram.cells_bot] at hb
    exact Finset.notMem_empty _ hb⟩

instance isEmpty_chartVar_bot : IsEmpty (ChartVar (⊥ : YoungDiagram)) :=
  ⟨fun v => isEmptyElim v.1.2.1⟩

/-! ## The boxes of `λ/∅` -/

section Boxes

variable (lam : YoungDiagram)

/-- The cell of `λ` of a box of `S = λ/∅`. -/
def cellOf (k : Skew ⊥ lam) : Cell lam := ⟨k.1, (Finset.mem_sdiff.1 k.2).1⟩

/-- The box of `S = λ/∅` of a cell of `λ`. -/
def skewOf (b : Cell lam) : Skew ⊥ lam :=
  ⟨b.1, Finset.mem_sdiff.2 ⟨b.2, by simp [YoungDiagram.cells_bot]⟩⟩

/-- The identification `S = B_λ` for `μ = ∅`. -/
def eS : Skew ⊥ lam ≃ Cell lam where
  toFun := cellOf lam
  invFun := skewOf lam
  left_inv _ := rfl
  right_inv _ := rfl

/-- `X_λ(z)` (for `.x`) and `Y_λ(z)` (for `.y`) with rows and columns indexed by `S = B_λ`. -/
def lamS (z : ChartVar lam → R) (d : Dir) : Matrix (Skew ⊥ lam) (Skew ⊥ lam) R :=
  (mulMat lam z d).submatrix (eS lam) (eS lam)

/-- The basis vector `e_0 = e_{(0,0)}` of `ℂ^S` (`0` if `λ = ∅`). -/
def eZ : Skew ⊥ lam → R := fun k => if k.1 = (0, 0) then 1 else 0

end Boxes

/-! ## The space `𝔸 = ℂ^S × gl_S² × 𝔸_ν` -/

section Space

variable (ν lam : YoungDiagram) {F : Type} (ι : F ≃ Skew ⊥ lam)

/-- The coordinates of `𝔸 = ℂ^S × gl_S² × 𝔸_ν`, centred at `(e_0, X_T, Y_T, 0)`: the coordinates
`Window.ACoord ⊥ ν lam` (the entries of `X - X_T`, `Y - Y_T`, and `z_2`) and the coordinates of
`v - e_0`, indexed by `F`. -/
abbrev EVar (ν lam : YoungDiagram) (F : Type) : Type := ACoord ⊥ ν lam ⊕ F

variable {ν lam}

/-- `X` (for `.x`) and `Y` (for `.y`) at a point of `𝔸`: `X_T` or `Y_T` plus the coordinates of
`X - X_T` or `Y - Y_T`. For `R = ℂ` this is `Window.matAt` of the first component. -/
def xyE (y : EVar ν lam F → R) (d : Dir) : Matrix (Skew ⊥ lam) (Skew ⊥ lam) R :=
  fun k l => (if k.1 = step d l.1 then 1 else 0) + y (.inl (.inl (d, k, l)))

/-- The vector `v = e_0 + (v - e_0)` of a point of `𝔸`. -/
def vE (y : EVar ν lam F → R) : Skew ⊥ lam → R := fun k => eZ lam k + y (.inr (ι.symm k))

/-- **`G`** (note line 809): the matrix with the columns `m_b(X, Y) v`, `b ∈ B_λ = S`. -/
def gE (y : EVar ν lam F → R) : Matrix (Skew ⊥ lam) (Skew ⊥ lam) R :=
  Matrix.of fun k l => (cellMat (xyE y .x) (xyE y .y) l.1 *ᵥ vE ι y) k

/-- The degree `-d(ι j)` of the coordinate `j` of `v - e_0`. -/
def lE (j : F) : TBasis →₀ ℤ := -cellWt (ι j).1

/-- The degrees of the coordinates of `𝔸`: `Window.wA` on `gl_S² × 𝔸_ν` and `lE` on `ℂ^S`. -/
def wE : EVar ν lam F → TBasis →₀ ℤ := Sum.elim (wA ⊥ ν lam) (lE ι)

end Space

/-! ## The maps `Ψ` and `Ψ'` -/

section Maps

variable {ν lam : YoungDiagram} {F : Type} (ι : F ≃ Skew ⊥ lam)

/-- **`Ψ`** (note line 810): `Ψ(z_2, z_3, g) = (g e_0, g X_λ(z_3) g⁻¹, g Y_λ(z_3) g⁻¹, z_2)`, in the
coordinates `EVar` centred at `(e_0, X_T, Y_T, 0)`. -/
def psiE (x : LVar ⊥ ν lam → ℂ) : EVar ν lam F → ℂ
  | .inl (.inl v) =>
      (gOf ⊥ ν lam x * lamS lam (zThreeL ⊥ ν lam x) v.1 * (gOf ⊥ ν lam x)⁻¹) v.2.1 v.2.2 -
        (if v.2.1.1 = step v.1 v.2.2.1 then 1 else 0)
  | .inl (.inr v) => zTwoL ⊥ ν lam x v
  | .inr j => (gOf ⊥ ν lam x *ᵥ eZ lam) (ι j) - eZ lam (ι j)

/-- **`Ψ'`** (note lines 811–812): `Ψ'(v, X, Y, z_2) = (z_2, z_3, G)`, where the coordinate
`z^d_{b,c}` of `z_3` is the entry `(b, c)` of `G⁻¹ X G` (`d = x`) or `G⁻¹ Y G` (`d = y`). The last
coordinates are the entries of `G - 1`; `ChartVar ⊥` is empty. -/
def psiEInv (y : EVar ν lam F → ℂ) : LVar ⊥ ν lam → ℂ
  | .inl (.inl _) => 0
  | .inl (.inr (.inl v)) => y (.inl (.inr v))
  | .inl (.inr (.inr v)) =>
      ((gE ι y)⁻¹ * xyE y v.1.1 * gE ι y) (skewOf lam v.1.2.1) (skewOf lam v.1.2.2)
  | .inr p => gE ι y p.1 p.2 - if p.1 = p.2 then 1 else 0

/-- The numerator of `Ψ` with the denominator `det g`, over a commutative ring: `g⁻¹` is replaced
by `adj g`. -/
def psiENumR (x : LVar ⊥ ν lam → R) : EVar ν lam F → R
  | .inl (.inl v) =>
      (gOf ⊥ ν lam x * lamS lam (zThreeL ⊥ ν lam x) v.1 * (gOf ⊥ ν lam x).adjugate) v.2.1 v.2.2 -
        (gOf ⊥ ν lam x).det * (if v.2.1.1 = step v.1 v.2.2.1 then 1 else 0)
  | .inl (.inr v) => (gOf ⊥ ν lam x).det * zTwoL ⊥ ν lam x v
  | .inr j => (gOf ⊥ ν lam x).det * ((gOf ⊥ ν lam x *ᵥ eZ lam) (ι j) - eZ lam (ι j))

/-- The numerator of `Ψ'` with the denominator `det G`, over a commutative ring: `G⁻¹` is replaced
by `adj G`. -/
def psiEInvNumR (y : EVar ν lam F → R) : LVar ⊥ ν lam → R
  | .inl (.inl _) => 0
  | .inl (.inr (.inl v)) => (gE ι y).det * y (.inl (.inr v))
  | .inl (.inr (.inr v)) =>
      ((gE ι y).adjugate * xyE y v.1.1 * gE ι y) (skewOf lam v.1.2.1) (skewOf lam v.1.2.2)
  | .inr p => (gE ι y).det * (gE ι y p.1 p.2 - if p.1 = p.2 then 1 else 0)

/-- The numerators of `Ψ`, as polynomials in the coordinates `(z, g - 1)`. -/
def psiENum : EVar ν lam F → MvPolynomial (LVar ⊥ ν lam) ℂ :=
  psiENumR ι (X : LVar ⊥ ν lam → MvPolynomial (LVar ⊥ ν lam) ℂ)

/-- The numerators of `Ψ'`, as polynomials in the coordinates of `𝔸`. -/
def psiEInvNum : LVar ⊥ ν lam → MvPolynomial (EVar ν lam F) ℂ :=
  psiEInvNumR ι (X : EVar ν lam F → MvPolynomial (EVar ν lam F) ℂ)

/-- The denominator `det G` of `Ψ'`. -/
def psiEInvDen : MvPolynomial (EVar ν lam F) ℂ :=
  (gE ι (X : EVar ν lam F → MvPolynomial (EVar ν lam F) ℂ)).det

end Maps

end

end Empty

end WGA

end UnionCorr
