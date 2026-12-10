import StanleyConj.GenTanChar
import StanleyConj.GenWindowGerm
import StanleyConj.GenTangentConeClass
import StanleyConj.GenKTT

/-!
# The algebraic window germ theorem: the tangent cone and the linear algebra at the point

`stanley/hidden_structure_2/window_germ_algebraic.tex` (note of 8 December 2026, 11 pages) proves
the hypothesis `WGA.WindowGermTCw` (`GenWindowGerm.lean`). This file has the statement that the
ideal of lowest forms at a point depends only on the ideal of the local ring (`TCLocalIdeal`), and
the statements of the linear algebra of §3 of the note: Lemma 3.1 (`TangentChart`) and
Proposition 3.2 (`DerivativeOnto`). The proofs are in `WGAStage0.lean`, `WGAGraded.lean`,
`WGATangent.lean`, `WGAOnto.lean` and `WGAStage2.lean`.

**Sources.**
* `stanley/hidden_structure_2/window_germ_algebraic.tex` (version of 8 December 2026), called
  "the note" in this file. Its results are ours and unpublished.

## Tangent cones as ideals of lowest forms

Theorem 1.2 of the note is an isomorphism of the graded rings `gr_p(V) = ⊕ 𝔪^k/𝔪^{k+1}` of local
rings, and `WindowGermTCw` is a statement on the ideals of lowest forms (`tangentConeIdeal`,
`tcAt`). The note itself says (lines 126–129) that `gr_p(V)` "is the polynomial ring of the affine
space modulo the ideal of the lowest forms, in coordinates centred at `p`, of the polynomials that
vanish on `V`", and its second proof of the graded statement (the subsection "The graded statement
by lowest forms", with Lemma 4.4 and Corollary 4.5 in the numbering of the build of 8 December 2026,
lines 589–680) uses lowest forms of polynomial ideals only. No associated graded ring is defined
here. The chain
`gr_{(0,1)}(𝔏_T × GL_S) ≅ gr_p(Π) = gr(B) ≅ gr(A)[T_1, …, T_{2m+n}]` of the proof of Theorem 1.2
(lines 792–797) is formalized with tangent cone ideals, and its three links use the following.

* `gr_p(Π) = gr(B)`, from Proposition 6.1 (the vanishing ideal of `Π°_dis` and `𝔞` generate the
  same ideal of the local ring `ℂ[𝔸]_p`): **`TCLocalIdeal`** below, which says that `tcAt J p`
  depends only on the ideal that `J` generates in the local ring at `p`. `tcLocal` is the special
  case of one denominator `h` and `J ≤ J'`.
* `gr(B) ≅ gr(A)[T]`: Lemma 4.4 and Corollary 4.5 of the note (`WGALowDefs.lean`,
  `WGACor44Defs.lean`). These are already statements on lowest forms.
* `gr_{(0,1)}(𝔏_T × GL_S) ≅ gr_p(Π)`, from Proposition 2.4 (`Ψ`, `Ψ'` are mutually inverse
  isomorphisms of varieties, defined by polynomials and by `g⁻¹`, `det G⁻¹`): this needs that a
  pair of mutually inverse regular maps near the two points induces an isomorphism of the
  quotients by the tangent cone ideals, linear on the coordinates. It is not stated in this file.
  For `μ ≠ ∅` it is `ChartTC` (`WGAChartDefs.lean`), proved as `chartTC` (`WGAChartStage1.lean`)
  by `chartTC_of_nested` (`WGAChartTC.lean`) from `tcEquiv_of_fracMaps` (`WGAChartGen.lean`), with
  the maps `Ψ`, `Ψ'` written with numerators and denominators (`WGAChartNum.lean`). For `μ = ∅`
  the maps are those of `WGAEmptyDefs.lean` (`tcEquiv_empty`, `WGAEmpty.lean`).

## Conventions of §3

The conventions are those of `UnionChart.lean` and `WindowDefs.lean`: the cell `(r, c)` is the
monomial `x^c y^r`, `step .x (r, c) = (r, c + 1)`, `step .y (r, c) = (r + 1, c)`,
`cellWt (r, c) = c ε₁ + r ε₂`. The note writes `d(b)` for `cellWt b`, `xc`, `yc` for `step .x c`,
`step .y c`, `B_μ` for `μ.cells`, `S` for the boxes of `λ/μ` (`Window.Skew μ lam`), `m = |μ|`,
`n = |S|`. For a set `A` of cells, `Q_A = qChar A = Σ_{b ∈ A} e^{d(b)}`, and `Q_μ = Q_{B_μ}`. The
map `conj` is the involution `e^w ↦ e^{-w}` of characters, and `u = e^{ε₁}`, `v = e^{ε₂}`.

* **Weighted coordinate spaces.** A finite-dimensional space with coordinates `ι` of degrees
  `wt : ι → TBasis →₀ ℤ` is `ι → ℂ`. `wtPiece wt w` is the subspace spanned by the basis vectors
  whose coordinate has the degree `w`, `wtProj wt w` the projection onto it, `IsWtHom wt V` says
  that the subspace `V` is the sum of its intersections with the `wtPiece wt w`, and
  `coordChar wt V = Σ_w dim(V ∩ wtPiece wt w) e^w` is "the character of the coordinates on `V`" of
  the note: the restrictions to `V ∩ wtPiece wt w` of the coordinates of degree `w` span its dual.
* **`Nm` and `T`** (note lines 339–347). `Nm`, the tangent space of `𝔸_μ` at `0`, is
  `ChartVar μ → ℂ`: the pair `(a, b)` of a tangent vector `z` is
  `(tanMat μ .x z, tanMat μ .y z)`, the derivatives of `X_μ` and `Y_μ`. `mat0 μ d` is
  `X_1 = X_μ(0)` or `Y_1 = Y_μ(0)`, `delta μ z = [a, Y_1] + [X_1, b]`, and `tanSpace μ = T` is its
  kernel. `symp μ` is the form `ω`.
* **`Nm_PQ`, `𝔈` and `Λ`** (note lines 407–414). `PQVar μ lam` are the coordinates of `𝔸_PQ`: the
  component `k ∈ S` of `P_c` for `c ∈ E_x` (direction `.x`) and of `Q_c` for `c ∈ E_y` (direction
  `.y`). `pqMat μ lam d` is the matrix `p` or `q` of a tangent vector, `ptMat μ lam d` is
  `P̃_T` or `Q̃_T`, `Lam μ lam` is `Λ` on `Nm ⊕ Nm_PQ`, with values in all matrices from
  `ℂ^{B_μ}` to `ℂ^S`, and `eSpace μ lam = 𝔈`.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

open Window

noncomputable section

/-! ## The tangent cone and the local ring -/

/-- **The tangent cone at `p` depends only on the ideal of the local ring at `p`** (the form that
the proof of Theorem 1.2 uses, note lines 792–797 with Proposition 6.1, lines 758–762: "In
`ℂ[𝔸]_p` the ideal of the polynomials that vanish on `Π°_dis` generates the same ideal as `𝔞`").

The ideals `J` and `J'` generate the same ideal of the local ring of the affine space at `p`
exactly when every `f ∈ J'` has a multiple `h f ∈ J` with `h(p) ≠ 0`, and every `f ∈ J` has a
multiple `h f ∈ J'` with `h(p) ≠ 0`. Then the ideals of the lowest forms at `p` are equal. -/
def TCLocalIdeal : Prop :=
  ∀ (σ : Type) (J J' : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ),
    (∀ f ∈ J', ∃ h : MvPolynomial σ ℂ, eval p h ≠ 0 ∧ h * f ∈ J) →
    (∀ f ∈ J, ∃ h : MvPolynomial σ ℂ, eval p h ≠ 0 ∧ h * f ∈ J') →
    tcAt J p = tcAt J' p

/-! ## Weighted coordinate spaces -/

section Weighted

variable {ι : Type*}

/-- The vectors of `ι → ℂ` whose coordinates of degree `≠ w` are `0`: the span of the basis
vectors `e_i` with `wt i = w`. -/
def wtPiece (wt : ι → TBasis →₀ ℤ) (w : TBasis →₀ ℤ) : Submodule ℂ (ι → ℂ) where
  carrier := {x | ∀ i, wt i ≠ w → x i = 0}
  add_mem' := fun {x y} hx hy i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a x hx i hi => by rw [Pi.smul_apply, hx i hi, smul_zero]

/-- The projection onto `wtPiece wt w`: the coordinates of degree `≠ w` are replaced by `0`. -/
def wtProj (wt : ι → TBasis →₀ ℤ) (w : TBasis →₀ ℤ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun x := fun i => if wt i = w then x i else 0
  map_add' := fun x y => by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' := fun a x => by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The subspace `V` is homogeneous for the degrees `wt`: it contains the components of each of
its vectors. -/
def IsWtHom (wt : ι → TBasis →₀ ℤ) (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ w, ∀ x ∈ V, wtProj wt w x ∈ V

/-- **The character of the coordinates on `V`**: `Σ_w dim(V ∩ wtPiece wt w) e^w`, the sum over the
degrees `w` of the coordinates. For a homogeneous `V` (`IsWtHom`), the coordinates of degree `w`
restricted to `V` span a space of dimension `dim(V ∩ wtPiece wt w)`. -/
def coordChar [Fintype ι] (wt : ι → TBasis →₀ ℤ) (V : Submodule ℂ (ι → ℂ)) : Char :=
  ∑ w ∈ Finset.univ.image wt, (Module.finrank ℂ ↥(V ⊓ wtPiece wt w) : ℤ) • ex w

end Weighted

/-! ## `Nm`, `T` and the form `ω` (note lines 339–350) -/

/-- `X_1 = X_μ(0)` (for `.x`) and `Y_1 = Y_μ(0)` (for `.y`): the column `c` is `e_{xc}` (or
`e_{yc}`) if that cell lies in `μ`, and `0` otherwise. -/
def mat0 (μ : YoungDiagram) (d : Dir) : Matrix (Cell μ) (Cell μ) ℂ := mulMat μ (fun _ => 0) d

/-- The matrix `a` (for `.x`) or `b` (for `.y`) of a tangent vector `z` of `𝔸_μ` at `0`: the
derivative of `X_μ` or `Y_μ`. Its column `c` is `(z^x_{b,c})_b` if `xc ∉ B_μ`, and `0` otherwise
(`a e_c = 0` for `c ∉ E_x`). So `mulMat μ z d = mat0 μ d + tanMat μ d z`. -/
def tanMat (μ : YoungDiagram) (d : Dir) : (ChartVar μ → ℂ) →ₗ[ℂ] Matrix (Cell μ) (Cell μ) ℂ where
  toFun z := fun b c => if h : step d c.1 ∉ μ.cells then z ⟨(d, b, c), h⟩ else 0
  map_add' := fun z z' => by
    ext b c
    show (if h : step d c.1 ∉ μ.cells then (z + z') ⟨(d, b, c), h⟩ else 0) =
      (if h : step d c.1 ∉ μ.cells then z ⟨(d, b, c), h⟩ else 0) +
        (if h : step d c.1 ∉ μ.cells then z' ⟨(d, b, c), h⟩ else 0)
    split_ifs <;> first | rfl | simp
  map_smul' := fun a z => by
    ext b c
    show (if h : step d c.1 ∉ μ.cells then (a • z) ⟨(d, b, c), h⟩ else 0) =
      a • (if h : step d c.1 ∉ μ.cells then z ⟨(d, b, c), h⟩ else 0)
    split_ifs <;> first | rfl | simp

/-- `δ(a, b) = [a, Y_1] + [X_1, b]` on `Nm` (note line 343, and line 359 for all pairs). -/
def delta (μ : YoungDiagram) : (ChartVar μ → ℂ) →ₗ[ℂ] Matrix (Cell μ) (Cell μ) ℂ where
  toFun z := (tanMat μ .x z * mat0 μ .y - mat0 μ .y * tanMat μ .x z) +
    (mat0 μ .x * tanMat μ .y z - tanMat μ .y z * mat0 μ .x)
  map_add' := fun z z' => by
    simp only [map_add, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' := fun a z => by
    simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply, smul_sub, smul_add]

/-- **`T`** (note line 343): `T = {(a, b) ∈ Nm : [a, Y_1] + [X_1, b] = 0}`, a subspace of the
tangent space `Nm = (ChartVar μ → ℂ)` of `𝔸_μ` at `0`. -/
def tanSpace (μ : YoungDiagram) : Submodule ℂ (ChartVar μ → ℂ) := LinearMap.ker (delta μ)

/-- **`ω`** (note line 350): `ω((a, b), (a', b')) = tr(a b' - b a')`. -/
def symp (μ : YoungDiagram) (z z' : ChartVar μ → ℂ) : ℂ :=
  Matrix.trace (tanMat μ .x z * tanMat μ .y z' - tanMat μ .y z * tanMat μ .x z')

/-- **`T` is the space of the tangent vectors on which the linear parts of the elements of `𝔠_μ`
vanish** (note lines 345–347: "`Nm` is the tangent space of `𝔸_μ` at `0`, with `a` and `b` the
derivatives of `X_μ` and `Y_μ`, and `T` is the space of the tangent vectors on which the linear
parts of the elements of `𝔠_μ` vanish"). The linear part of `f` is its homogeneous component of
degree `1`, and `𝔠_μ` is `chartIdeal μ`. -/
def TangentLinearParts : Prop :=
  ∀ (μ : YoungDiagram) (z : ChartVar μ → ℂ),
    z ∈ tanSpace μ ↔ ∀ f ∈ chartIdeal μ, eval z (homogeneousComponent 1 f) = 0

/-- **Lemma 3.1** (`lem:T`, note lines 349–355): "`dim T = 2m`, the form
`ω((a, b), (a', b')) := tr(a b' - b a')` is nondegenerate on `T`, and the character of the
coordinates on `T` is `conj(Q_μ) + uv Q_μ - (1-u)(1-v) Q_μ conj(Q_μ)`" (3.1).

Here `m = |μ|`, `u = e^{ε₁} = ex (wt2 1 0)`, `v = e^{ε₂} = ex (wt2 0 1)`, `Q_μ = qChar μ.cells`,
and the coordinate `z^x_{b,c}` (or `z^y_{b,c}`) has the degree `ε₁ + d(c) - d(b)` (or with `ε₂`),
which is `chartWt μ`. The four parts are: the dimension; the nondegeneracy (a vector of `T`
orthogonal to `T` is `0`); `T` is homogeneous, which the note uses when it speaks of the character;
the character. The empty partition is allowed (`T = 0`). -/
def TangentChart : Prop :=
  ∀ μ : YoungDiagram,
    Module.finrank ℂ (tanSpace μ) = 2 * μ.size ∧
    (∀ z ∈ tanSpace μ, (∀ z' ∈ tanSpace μ, symp μ z z' = 0) → z = 0) ∧
    IsWtHom (chartWt μ) (tanSpace μ) ∧
    coordChar (chartWt μ) (tanSpace μ) =
      conj (qChar μ.cells) + ex (wt2 1 0) * ex (wt2 0 1) * qChar μ.cells -
        (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar μ.cells * conj (qChar μ.cells)

/-! ## `Nm_PQ`, `𝔈` and `Λ` (note lines 407–414) -/

/-- The coordinates of `𝔸_PQ` (note lines 176–179): the component `k ∈ S` of the vector `P_c`,
`c ∈ E_x` (direction `.x`, `xc ∉ B_μ`), or of `Q_c`, `c ∈ E_y` (direction `.y`, `yc ∉ B_μ`). The
tangent space `Nm_PQ` of `𝔸_PQ` is `PQVar μ lam → ℂ`. -/
def PQVar (μ lam : YoungDiagram) : Type :=
  {v : Dir × Skew μ lam × Cell μ // step v.1 v.2.2.1 ∉ μ.cells}

instance (μ lam : YoungDiagram) : Fintype (PQVar μ lam) := by
  unfold PQVar; infer_instance

instance (μ lam : YoungDiagram) : DecidableEq (PQVar μ lam) := by
  unfold PQVar; infer_instance

/-- The degrees of the coordinates of `𝔸_PQ` (note lines 192–194): "the component `k ∈ S` of
`P_c` has the degree `ε₁ + d(c) - d(k)`, that of `Q_c` the degree `ε₂ + d(c) - d(k)`". -/
def pqWt (μ lam : YoungDiagram) (v : PQVar μ lam) : TBasis →₀ ℤ :=
  dirWt v.1.1 + cellWt v.1.2.2.1 - cellWt v.1.2.1.1

/-- The matrix `p` (for `.x`) or `q` (for `.y`) from `ℂ^{B_μ}` to `ℂ^S` of a tangent vector of
`𝔸_PQ`: `p e_c = 0` for `c ∉ E_x`, `q e_c = 0` for `c ∉ E_y` (note lines 407–409). -/
def pqMat (μ lam : YoungDiagram) (d : Dir) :
    (PQVar μ lam → ℂ) →ₗ[ℂ] Matrix (Skew μ lam) (Cell μ) ℂ where
  toFun z := fun k c => if h : step d c.1 ∉ μ.cells then z ⟨(d, k, c), h⟩ else 0
  map_add' := fun z z' => by
    ext k c
    show (if h : step d c.1 ∉ μ.cells then (z + z') ⟨(d, k, c), h⟩ else 0) =
      (if h : step d c.1 ∉ μ.cells then z ⟨(d, k, c), h⟩ else 0) +
        (if h : step d c.1 ∉ μ.cells then z' ⟨(d, k, c), h⟩ else 0)
    split_ifs <;> first | rfl | simp
  map_smul' := fun a z => by
    ext k c
    show (if h : step d c.1 ∉ μ.cells then (a • z) ⟨(d, k, c), h⟩ else 0) =
      a • (if h : step d c.1 ∉ μ.cells then z ⟨(d, k, c), h⟩ else 0)
    split_ifs <;> first | rfl | simp

/-- `P̃_T` (for `.x`) and `Q̃_T` (for `.y`), note Definition 2.2 (lines 227–228):
"`P̃_T e_c = e_{xc}` if `xc ∈ S` and `0` otherwise, and `Q̃_T e_c = e_{yc}` if `yc ∈ S` and `0`
otherwise". -/
def ptMat (μ lam : YoungDiagram) (d : Dir) : Matrix (Skew μ lam) (Cell μ) ℂ :=
  fun k c => if k.1 = step d c.1 then 1 else 0

/-- The coordinates of the tangent space `Nm ⊕ Nm_PQ` of `𝔸_μ × 𝔸_PQ` at `(0, P_T, Q_T)`. -/
abbrev TPQVar (μ lam : YoungDiagram) : Type := ChartVar μ ⊕ PQVar μ lam

/-- The degrees of the coordinates of `Nm ⊕ Nm_PQ`. -/
def tpqWt (μ lam : YoungDiagram) : TPQVar μ lam → TBasis →₀ ℤ :=
  Sum.elim (chartWt μ) (pqWt μ lam)

/-- The degree of the entry `(k, c)` of the target of `Λ` (note lines 451–452): "the entry
`(k, c)` of the target having the degree `ε₁ + ε₂ + d(c) - d(k)`". -/
def eWt (μ lam : YoungDiagram) (v : Skew μ lam × Cell μ) : TBasis →₀ ℤ :=
  wt2 1 1 + cellWt v.2.1 - cellWt v.1.1

/-- The projection `Nm ⊕ Nm_PQ → Nm` onto the first component. -/
def tpqFst (μ lam : YoungDiagram) : (TPQVar μ lam → ℂ) →ₗ[ℂ] (ChartVar μ → ℂ) :=
  LinearMap.funLeft ℂ ℂ Sum.inl

/-- The projection `Nm ⊕ Nm_PQ → Nm_PQ` onto the second component. -/
def tpqSnd (μ lam : YoungDiagram) : (TPQVar μ lam → ℂ) →ₗ[ℂ] (PQVar μ lam → ℂ) :=
  LinearMap.funLeft ℂ ℂ Sum.inr

/-- **`Λ`** (note (3.2), lines 411–413): "The derivative of `ℰ` at `p` in the directions in which
`X` and `Y` do not change is `Λ(a, b, p, q) := X_T q + p Y_1 - Y_T p - q X_1 + P̃_T b - Q̃_T a`."
It is defined on `Nm ⊕ Nm_PQ`, and its value is a matrix from `ℂ^{B_μ}` to `ℂ^S`, written as a
function of the pairs `(k, c)`. -/
def Lam (μ lam : YoungDiagram) : (TPQVar μ lam → ℂ) →ₗ[ℂ] (Skew μ lam × Cell μ → ℂ) where
  toFun y := fun v =>
    (skewMat μ lam .x * pqMat μ lam .y (tpqSnd μ lam y) +
      pqMat μ lam .x (tpqSnd μ lam y) * mat0 μ .y -
      skewMat μ lam .y * pqMat μ lam .x (tpqSnd μ lam y) -
      pqMat μ lam .y (tpqSnd μ lam y) * mat0 μ .x +
      ptMat μ lam .x * tanMat μ .y (tpqFst μ lam y) -
      ptMat μ lam .y * tanMat μ .x (tpqFst μ lam y)) v.1 v.2
  map_add' := fun y y' => by
    funext v
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.sub_apply,
      Pi.add_apply]
    ring
  map_smul' := fun a y => by
    funext v
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

/-- **`𝔈`** (note lines 409–410): "the space of the matrices `ρ` from `ℂ^{B_μ}` to `ℂ^S` with
`ρ e_c = 0` for `c ∈ B°`", where `B°` is the set of the cells `c` with `xc`, `yc` and `xyc` in
`B_μ` (line 165); `xyc ∈ B_μ` implies the other two. -/
def eSpace (μ lam : YoungDiagram) : Submodule ℂ (Skew μ lam × Cell μ → ℂ) where
  carrier := {ρ | ∀ (k : Skew μ lam) (c : Cell μ), step .x (step .y c.1) ∈ μ.cells → ρ (k, c) = 0}
  add_mem' := fun {x y} hx hy k c hc => by rw [Pi.add_apply, hx k c hc, hy k c hc, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun a x hx k c hc => by rw [Pi.smul_apply, hx k c hc, smul_zero]

/-- `T ⊕ Nm_PQ`, a subspace of `Nm ⊕ Nm_PQ`. -/
def tanPQ (μ lam : YoungDiagram) : Submodule ℂ (TPQVar μ lam → ℂ) :=
  (tanSpace μ).comap (tpqFst μ lam)

/-- **`K`**, the kernel of `Λ` on `T ⊕ Nm_PQ` (note line 417). -/
def kerLam (μ lam : YoungDiagram) : Submodule ℂ (TPQVar μ lam → ℂ) :=
  tanPQ μ lam ⊓ LinearMap.ker (Lam μ lam)

/-- **Proposition 3.2** (`prop:onto`, note lines 416–419): "`Λ` maps `T ⊕ Nm_PQ` onto `𝔈`. Its
kernel `K` has dimension `2m + n`, and the degrees of the coordinates on `K` are the exponents of
(1.1)", where (1.1) is `Σ_{b ∈ B_μ} (e^{U_b} + e^{-L_b}) + (1 - (1-u)(1-v) Q_μ) conj(Q_S)`
(lines 140–145).

The hypotheses are those of §3 of the note: `μ ⊂ λ` (line 109), and `μ ≠ ∅` (line 158: "In
Sections 2 to 6, `μ ≠ ∅`"), written `(0, 0) ∈ μ`. For `μ = ∅` and `λ ≠ ∅` the statement is false
(`T ⊕ Nm_PQ = 0` and `2m + n = n > 0`). Here `n = |S|` is `(lam.cells \ μ.cells).card`,
`Σ_b (e^{U_b} + e^{-L_b})` is `tanChar μ`, with `U_b = uW μ b = (a(b) + 1) ε₁ - l(b) ε₂` and
`-L_b = lW μ b = -a(b) ε₁ + (l(b) + 1) ε₂` for the arm `a(b)` and the leg `l(b)` of `b` in `μ`, and
`Q_S = qChar (lam.cells \ μ.cells)`. The four
parts are: `Λ(T ⊕ Nm_PQ) = 𝔈`; the dimension of `K`; `K` is homogeneous for the degrees `tpqWt`
of the coordinates of `Nm ⊕ Nm_PQ`; the character of the coordinates on `K`. The right side of the
character is the one of `WGA.WindowGermTCw`. -/
def DerivativeOnto : Prop :=
  ∀ μ lam : YoungDiagram, μ ≤ lam → (0, 0) ∈ μ →
    (tanPQ μ lam).map (Lam μ lam) = eSpace μ lam ∧
    Module.finrank ℂ (kerLam μ lam) = 2 * μ.size + (lam.cells \ μ.cells).card ∧
    IsWtHom (tpqWt μ lam) (kerLam μ lam) ∧
    coordChar (tpqWt μ lam) (kerLam μ lam) =
      tanChar μ + (1 - (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar μ.cells) *
        conj (qChar (lam.cells \ μ.cells))

/-! ## Two steps of the proofs, stated separately -/

/-- `E_x` (for `.x`) and `E_y` (for `.y`), note lines 161–162: "the set of the cells `c` with
`xc ∉ B_μ` (the last cell of each row)", and the same with `y` (the last cell of each column). -/
def exCells (μ : YoungDiagram) (d : Dir) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun c => step d c ∉ μ.cells

/-- `B^∂ = B_μ \ B°` (note lines 163–165): "A cell `c` of `μ` lies in `B^∂` exactly when
`xyc ∉ B_μ`." -/
def bdCells (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun c => step .x (step .y c) ∉ μ.cells

/-- **The identity of characters in the proof of Proposition 3.2** (note lines 455–460): "The two
together give `u Q_{E_x} + v Q_{E_y} - uv Q_{B^∂} = 1 - (1-u)(1-v) Q_μ`", for `μ ≠ ∅`. For
`μ = ∅` the left side is `0` and the right side is `1`. -/
def BorderCharIdentity : Prop :=
  ∀ μ : YoungDiagram, (0, 0) ∈ μ →
    ex (wt2 1 0) * qChar (exCells μ .x) + ex (wt2 0 1) * qChar (exCells μ .y) -
        ex (wt2 1 0) * ex (wt2 0 1) * qChar (bdCells μ) =
      1 - (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar μ.cells

/-- **The construction of `s` in Step 2 of the proof of Proposition 3.2** (note lines 441–447),
which is also the construction of `ζ` in the proof of Lemma 3.1 (lines 372–378, with `N = B_μ`,
`X_N = X_1`, `Y_N = Y_1`, `(p, q) = (a, b)`, `s = -ζ`).

Let `X_N`, `Y_N` be commuting matrices on `ℂ^N`, and `p`, `q` matrices from `ℂ^{B_μ}` to `ℂ^N`
with `d(p, q) e_c = 0` for every `c ∈ B°` (`xyc ∈ B_μ`), where
`d(p, q) := X_N q - q X_1 - Y_N p + p Y_1`. Then there is a matrix `s` from `ℂ^{B_μ}` to `ℂ^N`
such that `p' := p - (X_N s - s X_1)` has `p' e_c = 0` for `c ∉ E_x` (`xc ∈ B_μ`) and
`q' := q - (Y_N s - s Y_1)` has `q' e_c = 0` for `c ∉ E_y` (`yc ∈ B_μ`). In the note: "Define `s`
from `ℂ^{B_μ}` to `ℂ^S` by `s e_0 := 0`, `s e_{xc} := X_T s e_c - p e_c` for `xc ∈ B_μ`,
`s e_{yc} := Y_T s e_c - q e_c` for `yc ∈ B_μ`. It is consistent, because for `c ∈ B°` the two
values of `s e_{xyc}` differ by `d(p, q) e_c`." -/
def PathLift : Prop :=
  ∀ (μ : YoungDiagram) (N : Type) [Fintype N] [DecidableEq N] (XN YN : Matrix N N ℂ)
    (p q : Matrix N (Cell μ) ℂ),
    XN * YN = YN * XN →
    (∀ (k : N) (c : Cell μ), step .x (step .y c.1) ∈ μ.cells →
      (XN * q - q * mat0 μ .x - YN * p + p * mat0 μ .y) k c = 0) →
    ∃ s : Matrix N (Cell μ) ℂ,
      (∀ (k : N) (c : Cell μ), step .x c.1 ∈ μ.cells →
        (p - (XN * s - s * mat0 μ .x)) k c = 0) ∧
      (∀ (k : N) (c : Cell μ), step .y c.1 ∈ μ.cells →
        (q - (YN * s - s * mat0 μ .y)) k c = 0)

end

end WGA

end UnionCorr
