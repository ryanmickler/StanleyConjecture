import StanleyConj.GenKTT
import StanleyConj.UnionStaircaseTC

/-!
# Tangent cones at the triples with `ν = (2, 1^k)`: definitions and statements

States, as propositions (`Prop`), the results of `ktt_tangent_cones_note.tex` (called the note
below) on the tangent cones of the union correspondence at a triple with `ν = (2, 1^k)`, and
defines the objects they use: the vertical strip `λ/μ`, its characters, and the variety `Y_s`. The
list below says which statements are proved in the library, and in which file.

**Sources.** `ktt_tangent_cones_note.tex` (version of 8 December 2026): Lemma 2.1, Lemma 2.2,
Theorem 2.3, Corollary 2.4, Lemma 5.1 and equation (2.1). `window_germ_note.tex` (version of
8 December 2026): Lemma 4.1 (`lem:vertex`) and the paragraph on `Vert` in its §1.
`positivity_notes.md` §54.1, item 1. All are ours and unpublished.

The statements for general triples are in `GenKTT.lean` (`Triple`, `ConeProdIso`, `SmoothAtDim`,
`TwistedStableIso`, the splittings and Horn triples, `LrCoeffRectOne`, `EssentialHornSingleton`,
`SplittingOnUnion`, `KTTStatement`, `FirstRowLin`, `FirstRowTC`, `FirstRowClassId`, and the
published results `king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn`,
`macdonald1995_i_eq_5_17_schur_pieri_column_for_ktt`,
`macdonald1995_i_eq_4_8_schur_orthonormal_for_ktt`). The tangent-cone tools (`IsLinearIso`,
`prodIdeal`, `stab`, `tcAt`, `TCLocal`) are in `GenTangentCone.lean`.

Notation: `ε₁`, `ε₂` are the characters of the torus `𝕋 = (ℂ^×)²`, in the lattice `TBasis →₀ ℤ`,
which also has the total degree `deg`. `Wt n` is the
lattice of characters `row_i`, `col_j` (`i, j < n`) and `β` of the diagonal torus of
`GL_n × GL_n × ℂ^×` (see `gHom`). `V'_s ⊕ ℂ` has the coordinates `a_p`, the entries of two
`s × s` matrices `A`, `B`, and `b_p` (`YCoord s`), and `Y_s` is the closure of the set of points
with `b_p ≠ 0`, `A = adj(B) / b_p` and `a_p = -det B / b_p²` (`Yideal s`). `X_T`, `Y_T` are the
matrices of multiplication by `x` and `y` on the boxes of `λ/μ` (`Window.skewMat`).

* **Cones** (`VertexCone`). An isomorphism of the coordinate rings of two tangent cones that maps
  each coordinate to the class of a linear form is a linear isomorphism of the Zariski tangent
  spaces that maps cone onto cone. "Equivariant modulo `Vert`" (`Vert` the space of translations
  that preserve the cone) is stated stably, as an equivariant isomorphism
  `C × ℂ^a ≅ C' × ℂ^b`, the form of `WindowGermTC`.
* **Partitions** (`IsVerticalStrip`, `OneDoubleRow`, `stripCols`, `stripHom`, `chiHom`,
  `hookHom`, `yPtY`, `yPt`).
* **Results of our notes**: `HookModel` (note Lemma 2.1, proved as `KTT.hookModel`,
  `KTTHookModel.lean`), `SchurTC` (note Lemma 2.2 at `y_T`, not proved in the library and not
  used), `VertexCone` (from `window_germ_note.tex`, Lemma 4.1 and its §1, by an argument that is
  not in that note and not refereed, not proved in the library and not used).
* **Statements about strips and `Y_s`**: the strip facts (proved in `KTTStrip.lean`), `YMem21`
  (note (2.1)), `YMemA11` (Lemma 5.1 (i)),
  `SchurDet`, `SchurAdj` (Lemma 2.2), `YSymm`, `YPtZero`. `YMem21`, `YMemA11` and `YSymm`
  (`KTTYn.lean`), `YPtZero` (`KTTYPt.lean`), `SchurDet` and `SchurAdj` (`KTTMatrix.lean`) are
  proved.
* **Statements, not proved in the library**: `YSmoothA`, `Y2Smooth`.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace KTT

noncomputable section

/-! ## Cones -/

/-- **Cones modulo `Vert`** (not proved in the library and not used). (a) A linear isomorphism of the
coordinate rings of two cones preserves the dimension of `Vert`. (b) Free factors cancel:
`C × ℂ^a ≅ C' × ℂ^b` with `a ≤ b` gives `C ≅ C' × ℂ^{b-a}`, all by linear maps. Both follow from
`window_germ_note.tex`, Lemma 4.1 (`lem:vertex`) and the paragraph on `Vert` in its §1 ("`C` is
its preimage") by an argument that is not in that note and not refereed. Here `Vert` of a cone with
ideal `J` is the set of the vectors `v` such that `J` is invariant under the translation by `v`
(`Window.vertSet`). Part (b) with `𝕋`-equivariance is false: two lines of different weights become
isomorphic after the weight of each is added to the other. -/
def VertexCone : Prop :=
  (∀ (σ τ : Type) [Fintype σ] [Fintype τ] (J : Ideal (MvPolynomial σ ℂ))
      (J' : Ideal (MvPolynomial τ ℂ)), Window.IsConeIdeal J → Window.IsConeIdeal J' → J ≠ ⊤ →
      ∀ e : (MvPolynomial σ ℂ ⧸ J) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J'), IsLinearIso e →
        ∃ (V : Submodule ℂ (σ → ℂ)) (V' : Submodule ℂ (τ → ℂ)),
          (V : Set (σ → ℂ)) = Window.vertSet J ∧ (V' : Set (τ → ℂ)) = Window.vertSet J' ∧
          Module.finrank ℂ V = Module.finrank ℂ V') ∧
  (∀ (σ τ : Type) [Fintype σ] [Fintype τ] (J : Ideal (MvPolynomial σ ℂ))
      (J' : Ideal (MvPolynomial τ ℂ)) (a b : ℕ), Window.IsConeIdeal J → Window.IsConeIdeal J' →
      a ≤ b →
      ∀ e : (MvPolynomial (σ ⊕ Fin a) ℂ ⧸ stab J a) ≃ₐ[ℂ] (MvPolynomial (τ ⊕ Fin b) ℂ ⧸ stab J' b),
        IsLinearIso e →
        ∃ e' : (MvPolynomial σ ℂ ⧸ J) ≃ₐ[ℂ] (MvPolynomial (τ ⊕ Fin (b - a)) ℂ ⧸ stab J' (b - a)),
          IsLinearIso e')

/-! ## Strips (note §§2, 5) -/

/-- `λ/μ` is a vertical strip: `μ ⊆ λ`, at most one box in every row. -/
def IsVerticalStrip (μ lam : YoungDiagram) : Prop :=
  μ ≤ lam ∧ ∀ r, lam.rowLen r ≤ μ.rowLen r + 1

/-- One row of `λ/μ` has two boxes, every other row at most one. -/
def OneDoubleRow (μ lam : YoungDiagram) : Prop :=
  μ ≤ lam ∧ ∃ r, lam.rowLen r = μ.rowLen r + 2 ∧ ∀ r', r' ≠ r → lam.rowLen r' ≤ μ.rowLen r' + 1

/-- The columns that contain boxes of `λ/μ`. -/
def stripCols (μ lam : YoungDiagram) : Finset ℕ := (lam.cells \ μ.cells).image Prod.snd

/-- The `i`-th column of the strip, in decreasing order of the column number `c` (increasing
order of the first row `r`, the order of `GermCorner`; the note allows any fixed order). -/
def stripCol (μ lam : YoungDiagram) {n : ℕ} (hn : (stripCols μ lam).card = n) (i : Fin n) : ℕ :=
  (stripCols μ lam).orderEmbOfFin hn i.rev

/-- The homomorphism `Wt n → ℤ ε₁ ⊕ ℤ ε₂` with given values on `row_i`, `col_j` and `β`. Here
`Wt n` is the lattice of characters of the diagonal torus of `GL_n × GL_n × ℂ^×`, whose image is a
maximal torus of the group `𝒢_n` of `positivity_notes.md` §54.1, item 1. This torus acts on `Y_n`
with the weights `wY` (`UnionCorr.Zeta.Group.actY_diagonal`, in `ZetaGroup.lean`), and a `gHom`
sends its characters to characters of `𝕋`. -/
def gHom {n : ℕ} (rw cw : Fin n → TBasis →₀ ℤ) (bw : TBasis →₀ ℤ) : Wt n →+ (TBasis →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun b : GBasis n => match b with
    | .row i => rw i
    | .col j => cw j
    | .beta => bw).toAddMonoidHom

/-- **The characters (2.2)** of a strip, `t_ij(T) = (1 + c_j - c_i) ε₁ + (r_j - r_i - k_i + 1) ε₂`,
`β ↦ ε₁ + ε₂`: `row_i ↦ -(c_i ε₁ + (r_i + k_i - 1) ε₂)`, `col_j ↦ (c_j + 1) ε₁ + r_j ε₂`, where
`c_i` is the `i`-th column of the strip (`stripCol`), `r_i = μ.colLen c_i` the row of its first box
and `k_i` its number of boxes, so that `r_i + k_i = λ.colLen c_i`, computed in `ℤ`. These are
the images under `stripHom` of the characters `t_ij` and `β` of the maximal torus of `𝒢_n` (see
`gHom`). -/
def stripHom (μ lam : YoungDiagram) {n : ℕ} (hn : (stripCols μ lam).card = n) :
    Wt n →+ (TBasis →₀ ℤ) :=
  gHom (fun i => -wt2 (stripCol μ lam hn i) ((lam.colLen (stripCol μ lam hn i) : ℤ) - 1))
    (fun j => wt2 ((stripCol μ lam hn j : ℤ) + 1) (μ.colLen (stripCol μ lam hn j)))
    (wt2 1 1)

/-- **The twist of Cor. 2.4 (ii)** at the column `i`: `row_j ↦ -θ^r_j ε₂`, `col_l ↦ θ^c_l ε₂`,
`β ↦ 0`, with `θ^c_l = 1 ↔ i < l` (`r_l > r_i`) and `θ^r_j = 1 ↔ i ≤ j` (`r_j ≥ r_i`) in the order
of `stripCol`. -/
def chiHom {n : ℕ} (i : Fin n) : Wt n →+ (TBasis →₀ ℤ) :=
  gHom (fun j => -(if i ≤ j then wt2 0 1 else 0)) (fun l => if i < l then wt2 0 1 else 0) 0

/-- The weights of `Y_s` at `y_T` (note Lemma 2.1), through a bijection `ι` of the boxes of
`λ/μ` with `Fin s`: `row_k ↦ -d_k`, `col_l ↦ ε₁ + d_l`, `β ↦ ε₁ + ε₂`, with `d_k = c ε₁ + r ε₂`
the degree of the box `ι⁻¹ k = (r, c)`. -/
def hookHom (μ lam : YoungDiagram) {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s) :
    Wt s →+ (TBasis →₀ ℤ) :=
  gHom (fun k => -cellWt (ι.symm k).1) (fun l => wt2 1 0 + cellWt (ι.symm l).1) (wt2 1 1)

/-- The point `y_T = (a_p, A, B, b_p) = (0, X_T, Y_T, 0)` of `V'_s ⊕ ℂ`, through `ι`. The entry
`(k, l)` of `X_T` is the coordinate `A k l`, and that of `Y_T` is `B k l` (row first). -/
def yPtY (μ lam : YoungDiagram) {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s) : YCoord s → ℂ
  | .ap => 0
  | .c (.A i j) => Window.skewMat μ lam .x (ι.symm i) (ι.symm j)
  | .c (.B j i) => Window.skewMat μ lam .y (ι.symm j) (ι.symm i)
  | .c .Bp => 0

/-- The point `y_T` of `Y_s × ℂ^{s-1}`: also `e = 0`, `p = 0`. -/
def yPt (μ lam : YoungDiagram) {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s) :
    YCoord s ⊕ Fin (s - 1) → ℂ :=
  Sum.elim (yPtY μ lam ι) 0

/-! ## Results of our notes -/

/-- **Note Lemma 2.1, for tangent cones at `y_T`** (proved as `KTT.hookModel`,
`KTTHookModel.lean`). For `μ ≤ λ` with `|λ| = |μ| + k + 2`, `ν = (2, 1^k)` and a bijection `ι` of
the boxes of `λ/μ` with `Fin (k + 2)`, the tangent cone of `𝒜_{k+2}` at `a_T` (the origin of
`ACoord`) and the tangent cone of `Y_{k+2} × ℂ^{k+1}` at `y_T` have coordinate rings isomorphic by
a linear map, equivariant
for `𝕋` acting on `Y_{k+2}` through `hookHom` and on `ℂ^{k+1}` with the weights `ε₂` (for `e`) and
`ε₁ - j ε₂`, `j < k` (for the coefficients of `p`), which are `stairL (k + 2)`. The point `y_T` is
fixed by `𝕋`. The note's proof uses `union_correspondence_note.tex`, Lemma 6.2, and Steps 1–3
of its §6.2 (`ChartNuIdentities`), the irreducibility of the variety of commuting pairs
(Motzkin–Taussky, published), the irreducibility of `Y_s` and Cayley–Hamilton. -/
def HookModel : Prop :=
  ∀ (μ lam : YoungDiagram) (k : ℕ), μ ≤ lam → lam.size = μ.size + (k + 2) →
    ∀ ι : Window.Skew μ lam ≃ Fin (k + 2),
      ∃ e : (MvPolynomial (Window.ACoord μ (hook21 k) lam) ℂ ⧸
          tangentConeIdeal (Window.Aideal μ (hook21 k) lam)) ≃ₐ[ℂ]
        (MvPolynomial (YCoord (k + 2) ⊕ Fin (k + 2 - 1)) ℂ ⧸
          tcAt (YLideal (k + 2) (k + 2 - 1)) (yPt μ lam ι)),
        IsLinearIso e ∧
          IsEquivariant (Window.wA μ (hook21 k) lam) (wYL (hookHom μ lam ι) (stairL (k + 2))) e

/-- **Note Lemma 2.2 at `y_T`, for tangent cones** (not proved in the library, and used by no
theorem: the weighted form `UnionCorr.Zeta.SchurTCw` is proved as `schurTCw`, `KTTSchurTC.lean`).
For a vertical strip of `s = k + 2` boxes in `n ≥ 2` columns and `ϱ = s - n`,
`TC(Y_s, y_T) ≅ TC(Y_n, 0) × ℂ^{ϱ² + 2ϱn}` by a linear map, equivariant for `𝕋` acting on `Y_s`
through `hookHom`, on `Y_n` through `stripHom` and on `ℂ^{ϱ² + 2ϱn}` with some weights. -/
def SchurTC : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (stripCols μ lam).card = n), 2 ≤ n →
    IsVerticalStrip μ lam → lam.size = μ.size + (k + 2) →
    ∀ ι : Window.Skew μ lam ≃ Fin (k + 2),
      ∃ (L : Fin ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n) → TBasis →₀ ℤ)
        (e : (MvPolynomial (YCoord (k + 2)) ℂ ⧸ tcAt (Yideal (k + 2)) (yPtY μ lam ι)) ≃ₐ[ℂ]
          (MvPolynomial (YCoord n ⊕ Fin ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n)) ℂ ⧸
            tangentConeIdeal (YLideal n ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n)))),
        IsLinearIso e ∧
          IsEquivariant (fun m => hookHom μ lam ι (wY m)) (wYL (stripHom μ lam hn) L) e

/-! ## Statements about strips and `Y_s` -/

/-- `Σ_i t_ii(T) - (n - 1)(ε₁ + ε₂) = ε₁ - (s - 1) ε₂` for a vertical strip of `s` boxes (proof
of Theorem 2.3). -/
def StripHookLp : Prop :=
  ∀ (μ lam : YoungDiagram) (n : ℕ) (hn : (stripCols μ lam).card = n), IsVerticalStrip μ lam →
    stripHom μ lam hn (hookLp n) = wt2 1 (1 - ((lam.size - μ.size : ℕ) : ℤ))

/-- When every column of the strip has one box, `stripHom` is `cornerHom` (`GermCorner`). -/
def StripHomCorner : Prop :=
  ∀ (μ lam : YoungDiagram) (n : ℕ) (hn : (stripCols μ lam).card = n), IsVerticalStrip μ lam →
    (∀ c ∈ stripCols μ lam, lam.colLen c = μ.colLen c + 1) →
    stripHom μ lam hn = cornerHom (fun i => (stripCol μ lam hn i : ℤ))
      (fun i => (μ.colLen (stripCol μ lam hn i) : ℤ))

/-- In a vertical strip the columns are ordered: for strip columns `c' < c`,
`λ.colLen c ≤ μ.colLen c'`, that is, the last box of column `c` lies in a row above the first box of
column `c'`. -/
def StripOrder : Prop :=
  ∀ μ lam : YoungDiagram, IsVerticalStrip μ lam → ∀ c ∈ stripCols μ lam, ∀ c' ∈ stripCols μ lam,
    c' < c → lam.colLen c ≤ μ.colLen c'

/-- `X_T = 0` for a vertical strip. -/
def SkewXZero : Prop :=
  ∀ μ lam : YoungDiagram, IsVerticalStrip μ lam → Window.skewMat μ lam .x = 0

/-- The rank of `Y_T` is `s - n` for a vertical strip. -/
def SkewYRank : Prop :=
  ∀ μ lam : YoungDiagram, IsVerticalStrip μ lam →
    (Window.skewMat μ lam .y).rank = Fintype.card (Window.Skew μ lam) - (stripCols μ lam).card

/-- `y_T` is a zero of `Yideal s` exactly when the strip has at least two columns. -/
def YPtZero : Prop :=
  ∀ (μ lam : YoungDiagram) {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s), IsVerticalStrip μ lam →
    (yPtY μ lam ι ∈ zeroLocus ℂ (Yideal s) ↔ 2 ≤ (stripCols μ lam).card)

/-- The matrix `A` of variables of `V'_s ⊕ ℂ` (entry `A i j` in row `i`, column `j`). -/
def Ab (s : ℕ) : Matrix (Fin s) (Fin s) (MvPolynomial (YCoord s) ℂ) := fun i j => X (.c (.A i j))

/-- The matrix `B` of variables (entry `B j i` in row `j`, column `i`). -/
def Bb (s : ℕ) : Matrix (Fin s) (Fin s) (MvPolynomial (YCoord s) ℂ) := fun j i => X (.c (.B j i))

/-- The variable `a_p`. -/
def apV (s : ℕ) : MvPolynomial (YCoord s) ℂ := X YCoord.ap

/-- The variable `b_p`. -/
def bpV (s : ℕ) : MvPolynomial (YCoord s) ℂ := X (YCoord.c Coord.Bp)

/-- **(2.1)** on `Y_s`: `b_p A = adj(B)`, `AB = BA = -a_p b_p · 1`, `det B = -a_p b_p²`. -/
def YMem21 : Prop :=
  ∀ s : ℕ,
    (∀ i j, bpV s * Ab s i j - (Bb s).adjugate i j ∈ Yideal s) ∧
    (∀ i j, (Ab s * Bb s + (apV s * bpV s) • (1 : Matrix (Fin s) (Fin s) (MvPolynomial (YCoord s) ℂ)) :
      Matrix (Fin s) (Fin s) (MvPolynomial (YCoord s) ℂ)) i j ∈ Yideal s) ∧
    (∀ i j, (Bb s * Ab s + (apV s * bpV s) • (1 : Matrix (Fin s) (Fin s) (MvPolynomial (YCoord s) ℂ)) :
      Matrix (Fin s) (Fin s) (MvPolynomial (YCoord s) ℂ)) i j ∈ Yideal s) ∧
    (Bb s).det + apV s * bpV s ^ 2 ∈ Yideal s

/-- **Lemma 5.1 (i)**, multiplied by powers of `A_11`, with the blocks at the index `0`, for
`s = t + 1 ≥ 2`: `A_11 b_p = det B_22`, `A_11 A_22 = A_21 A_12 - a_p adj(B_22)`,
`A_11 B_12 = -A_12 B_22`, `A_11 B_21 = -B_22 A_21`, `A_11² B_11 = A_12 B_22 A_21 - a_p det B_22`. -/
def YMemA11 : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    let A := Ab (t + 1)
    let B := Bb (t + 1)
    let B₂₂ := B.submatrix Fin.succ Fin.succ
    let A₁₂ : Fin t → MvPolynomial (YCoord (t + 1)) ℂ := fun j => A 0 j.succ
    let A₂₁ : Fin t → MvPolynomial (YCoord (t + 1)) ℂ := fun i => A i.succ 0
    A 0 0 * bpV (t + 1) - B₂₂.det ∈ Yideal (t + 1) ∧
    (∀ i j, A 0 0 * A i.succ j.succ - (A₂₁ i * A₁₂ j - apV (t + 1) * B₂₂.adjugate i j) ∈
      Yideal (t + 1)) ∧
    (∀ j, A 0 0 * B 0 j.succ + Matrix.vecMul A₁₂ B₂₂ j ∈ Yideal (t + 1)) ∧
    (∀ i, A 0 0 * B i.succ 0 + B₂₂.mulVec A₂₁ i ∈ Yideal (t + 1)) ∧
    A 0 0 ^ 2 * B 0 0 - (A₁₂ ⬝ᵥ B₂₂.mulVec A₂₁ - apV (t + 1) * B₂₂.det) ∈ Yideal (t + 1)

/-- **Lemma 2.2, the determinant.** `eR`, `eC` put the rows `R` and the columns `C` first;
`ε = sign (eR.trans eC.symm)` is the product of the signs of the two permutations, and
`S = B₂₂ - B₂₁ B₁₁⁻¹ B₁₂`: `ε det B = det B₁₁ det S`. -/
def SchurDet : Prop :=
  ∀ (s ϱ t : ℕ) (R : Type) [CommRing R] (B : Matrix (Fin s) (Fin s) R)
    (eR eC : Fin s ≃ Fin ϱ ⊕ Fin t) [Invertible (B.submatrix eR.symm eC.symm).toBlocks₁₁],
    ((Equiv.Perm.sign (eR.trans eC.symm) : ℤ) : R) * B.det =
      (B.submatrix eR.symm eC.symm).toBlocks₁₁.det *
        ((B.submatrix eR.symm eC.symm).toBlocks₂₂ - (B.submatrix eR.symm eC.symm).toBlocks₂₁ *
          ⅟(B.submatrix eR.symm eC.symm).toBlocks₁₁ * (B.submatrix eR.symm eC.symm).toBlocks₁₂).det

/-- **Lemma 2.2, the adjugate.** The block of `adj(B)` in the rows `C̄` and the columns `R̄` is
`ε det(B₁₁) adj(S)`. -/
def SchurAdj : Prop :=
  ∀ (s ϱ t : ℕ) (R : Type) [CommRing R] (B : Matrix (Fin s) (Fin s) R)
    (eR eC : Fin s ≃ Fin ϱ ⊕ Fin t) [Invertible (B.submatrix eR.symm eC.symm).toBlocks₁₁],
    B.adjugate.submatrix (eC.symm ∘ Sum.inr) (eR.symm ∘ Sum.inr) =
      (((Equiv.Perm.sign (eR.trans eC.symm) : ℤ) : R) *
          (B.submatrix eR.symm eC.symm).toBlocks₁₁.det) •
        ((B.submatrix eR.symm eC.symm).toBlocks₂₂ - (B.submatrix eR.symm eC.symm).toBlocks₂₁ *
          ⅟(B.submatrix eR.symm eC.symm).toBlocks₁₁ *
            (B.submatrix eR.symm eC.symm).toBlocks₁₂).adjugate

/-- The substitution of the symmetry of `Y_s` (stated after note Lemma 2.2): for permutations
`π`, `ρ` and `ε = sign π · sign ρ`, `B' = B.submatrix π ρ`, `A' = A.submatrix ρ π`,
`a_p' = ε a_p`, `b_p' = ε b_p`. -/
def ySymmHom (s : ℕ) (π ρ : Equiv.Perm (Fin s)) :
    MvPolynomial (YCoord s) ℂ →ₐ[ℂ] MvPolynomial (YCoord s) ℂ :=
  aeval fun m => match m with
    | .ap => C (((Equiv.Perm.sign π * Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) * X .ap
    | .c (.A i j) => X (.c (.A (ρ i) (π j)))
    | .c (.B j i) => X (.c (.B (π j) (ρ i)))
    | .c .Bp => C (((Equiv.Perm.sign π * Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) * X (.c .Bp)

/-- **The symmetry of `Y_s`**: the substitution maps `Yideal s` into itself. -/
def YSymm : Prop :=
  ∀ (s : ℕ) (π ρ : Equiv.Perm (Fin s)), (Yideal s).map (ySymmHom s π ρ) ≤ Yideal s

/-! ## Further statements about `Y_s`, not proved in the library -/

/-- **`Y_s` is smooth where `A ≠ 0`** (after note Lemma 5.1): the tangent cone at such a point of
`Y_s` is linearly a vector space of dimension `s² + 1`. -/
def YSmoothA : Prop :=
  ∀ (s : ℕ) (p : YCoord s → ℂ), p ∈ zeroLocus ℂ (Yideal s) → (∃ i j, p (.c (.A i j)) ≠ 0) →
    ∃ e : (MvPolynomial (YCoord s) ℂ ⧸ tcAt (Yideal s) p) ≃ₐ[ℂ]
        (MvPolynomial (Fin (s ^ 2 + 1)) ℂ ⧸ (⊥ : Ideal (MvPolynomial (Fin (s ^ 2 + 1)) ℂ))),
      IsLinearIso e

/-- **`Y_2` is smooth at `0`**, of dimension `5`. -/
def Y2Smooth : Prop :=
  ∃ e : (MvPolynomial (YCoord 2) ℂ ⧸ tangentConeIdeal (Yideal 2)) ≃ₐ[ℂ]
      (MvPolynomial (Fin 5) ℂ ⧸ (⊥ : Ideal (MvPolynomial (Fin 5) ℂ))),
    IsLinearIso e

end

end KTT

end UnionCorr
