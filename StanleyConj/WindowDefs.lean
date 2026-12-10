import StanleyConj.GenTangentConeDefs
import StanleyConj.UnionTCFiltration
import StanleyConj.UnionTCEquiv
import StanleyConj.UnionKPolyAlg
import StanleyConj.UnionKPolyRegrade
import StanleyConj.UnionKPolyFree

/-!
# Removing an empty row: definitions and statements

Definitions and statements for removing an empty row of a triple `T = (μ, ν; λ)`: the partitions
with rows deleted, the module `W_T = I_μ/I_λ` with the matrices `X_T`, `Y_T`, the variety `𝒜_n`
of commuting matrices near the point `a_T`, and its `K`-polynomials. The statements are proved in
`WindowRows.lean`, `WindowVertex.lean`, `WindowDerivative.lean` and `WindowAideal.lean`, and
`WindowCor.lean` derives from them the tangent cone and the class of `TC_T` after an empty row is
removed.

**Sources.** `stanley/hidden_structure_2/window_germ_note.tex` (ours, note of 8 December 2026).
Numbers without a file name refer to it. Its referee found one false step in the proof of
Prop. 2.1, repaired there and not re-refereed. Theorem 1.3, which rests on Prop. 2.1, is a
hypothesis here (`WindowGermTC`).

Conventions of `UnionChart.lean`: the cell `(r, c)` is row `r`, column `c`, monomial `x^c y^r`,
`step .x (r, c) = (r, c + 1)`, `step .y (r, c) = (r + 1, c)`, `cellWt (r, c) = c ε₁ + r ε₂`.
`window_germ_note.tex` writes boxes as `(c, r)`.

* **Partitions.** `removeRow λ i` deletes row `i`; `removeRows λ i k` deletes the rows
  `i, …, i + k - 1`. `EmptyRows μ λ i k`: these rows have the same length in `μ` and `λ`.
  `rowShift i k` moves the boxes in the rows `≥ i` up by `k`. `lowerI i b` is `1` for a box in a
  row `≥ i` and `0` otherwise.
* **The module `W_T = I_μ/I_λ`.** `Skew μ λ` is the set of boxes of `λ/μ`, the basis of `W_T`, and
  `skewMat μ λ d` the matrix of `x` or `y` in it (`X_T`, `Y_T`).
* **`𝒜_n` near `a_T`** (Def. 1.1). `ACoord` are the coordinates `X - X_T`, `Y - Y_T` and the
  chart of `H_n` at `I_ν`; `Aset` is the graph of `Ann` over the cyclic commuting pairs; `Aideal`
  is its vanishing ideal. `wA` are the weights through `φ_T` ((1.1)); `wAg g` adds the
  weights `(g l - g k) θ` of a one-parameter group `ρ` of diagonal matrices given by `g`.
* **Theorem 1.3** (`WindowGermTC`), for tangent cones: a statement, used as a hypothesis.
* **Statements proved in the other `Window*` files**: `RowsMatchStatement` (Cor. 1.5 (i)),
  `VertexLemma` (Lemma 4.1, for subschemes), `DerivativeOnto` (the surjectivity in the proof of
  Prop. 2.1), `AidealReindex` and `AidealHomogeneous` (`𝒜_n` depends on `T` only through
  `(X_T, Y_T)` and `ν`, and is stable under `𝕋` and the diagonal one-parameter groups commuting
  with `X_T`, `Y_T`).
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace Window

/-! ## Partitions -/

/-- Delete row `i` of a Young diagram. The rows with index greater than `i` move up by one. -/
def removeRow (lam : YoungDiagram) (i : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (lam.rowLens.eraseIdx i)
    (lam.rowLens_sorted.pairwise.sublist (List.eraseIdx_sublist _ _)).sortedGE

/-- Delete the rows `i, …, i + k - 1`. -/
def removeRows (lam : YoungDiagram) (i k : ℕ) : YoungDiagram :=
  (fun ρ => removeRow ρ i)^[k] lam

/-- Move a box in a row `≥ i` up by `k` rows. -/
def rowShift (i k : ℕ) (b : ℕ × ℕ) : ℕ × ℕ := if b.1 < i then b else (b.1 - k, b.2)

/-- `1` for a box in a row `≥ i`, `0` otherwise. -/
def lowerI (i : ℕ) (b : ℕ × ℕ) : ℤ := if i ≤ b.1 then 1 else 0

/-- The rows `i, …, i + k - 1` of `μ ⊆ λ` have the same length in `μ` and in `λ`. -/
structure EmptyRows (μ lam : YoungDiagram) (i k : ℕ) : Prop where
  le : μ ≤ lam
  rows : ∀ r, i ≤ r → r < i + k → μ.rowLen r = lam.rowLen r

/-! ## The module `W_T` -/

/-- The boxes of `λ/μ`. -/
abbrev Skew (μ lam : YoungDiagram) := {b : ℕ × ℕ // b ∈ lam.cells \ μ.cells}

instance (μ lam : YoungDiagram) : Fintype (Skew μ lam) := by unfold Skew; infer_instance

instance (μ lam : YoungDiagram) : DecidableEq (Skew μ lam) := by unfold Skew; infer_instance

/-- `X_T`, `Y_T`: the matrix of `x` or `y` on `I_μ/I_λ` in the basis of the boxes of `λ/μ`; the
entry `(k, l)` is `1` when `b_k = step d b_l`. -/
def skewMat (μ lam : YoungDiagram) (d : Dir) : Matrix (Skew μ lam) (Skew μ lam) ℂ :=
  fun k l => if k.1 = step d l.1 then 1 else 0

/-- **Cor. 1.5 (i)**, for `k` rows. Let `T'` be `T` with the empty rows `i, …, i + k - 1`
removed. The matching `rowShift i k` is a bijection from the boxes of `T` to those of `T'` that
preserves the matrices of `x` and `y` and the value of `lowerI i`. The degree of a box decreases
by `k ε₂` exactly when the box lies in a row `≥ i`. When at least one row is removed, a
nonzero entry of `X_{T'}` or `Y_{T'}` joins two boxes on the same side of row `i`. -/
def RowsMatchStatement : Prop :=
  ∀ (μ lam : YoungDiagram) (i k : ℕ), EmptyRows μ lam i k →
    ∃ e : Skew μ lam ≃ Skew (removeRows μ i k) (removeRows lam i k),
      (∀ b, (e b : ℕ × ℕ) = rowShift i k b) ∧
      (∀ d, (skewMat (removeRows μ i k) (removeRows lam i k) d).submatrix e e = skewMat μ lam d) ∧
      (∀ b, cellWt b.1 = cellWt (e b).1 + lowerI i b.1 • wt2 0 k) ∧
      (∀ b, lowerI i b.1 = lowerI i (e b).1) ∧
      (1 ≤ k → ∀ d (p q : Skew (removeRows μ i k) (removeRows lam i k)),
        skewMat (removeRows μ i k) (removeRows lam i k) d p q ≠ 0 → lowerI i p.1 = lowerI i q.1)

/-! ## Lemma 4.1: the vertex space of a cone, for subschemes -/

section Vertex

variable {σ : Type*}

/-- Translation by `v`: `f ↦ f(· + v)`. -/
def transl (v : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun m => X m + C (v m)

/-- `Vert(C)` for the cone with ideal `J`: the `v` such that `J` is invariant under the
translation by `v`. -/
def vertSet (J : Ideal (MvPolynomial σ ℂ)) : Set (σ → ℂ) := {v | ∀ f ∈ J, transl v f ∈ J}

/-- A cone: an ideal homogeneous for the total degree. -/
def IsConeIdeal (J : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∀ f ∈ J, ∀ k : ℕ, homogeneousComponent k f ∈ J

/-- The pull-back `f ↦ f ∘ Θ` along a linear map `Θ`. -/
def pullLin {τ τ' : Type*} [Fintype τ] [DecidableEq τ] (Θ : (τ → ℂ) →ₗ[ℂ] (τ' → ℂ)) :
    MvPolynomial τ' ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
  aeval fun j => ∑ i, C (Θ (Pi.single i 1) j) * X i

end Vertex

/-- **Lemma 4.1** of `window_germ_note.tex`, for subschemes.
(i) `Vert(C)` is a linear subspace for a cone `C`.
(ii) `Vert(C × B) = Vert(C) × B`.
(iii) A linear isomorphism `Θ` that maps the subscheme with ideal `K` onto the one with ideal `K'`
(`K = Θ^* K'`) maps `Vert` onto `Vert`.
(iv) Hence, for `Θ : A ⊕ B → A' ⊕ B'` mapping `C × B` onto `C' × B'`, `A/Vert(C) ≅ A'/Vert(C')`.
That the induced isomorphism maps the cone `C/Vert(C)` onto `C'/Vert(C')` is not stated. -/
def VertexLemma : Prop :=
  (∀ (σ : Type) [Fintype σ] [DecidableEq σ] (J : Ideal (MvPolynomial σ ℂ)), IsConeIdeal J →
      ∃ V : Submodule ℂ (σ → ℂ), (V : Set (σ → ℂ)) = vertSet J) ∧
  (∀ (σ β : Type) [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β]
      (J : Ideal (MvPolynomial σ ℂ)),
      vertSet (J.map (rename (Sum.inl : σ → σ ⊕ β))) = {v | v ∘ Sum.inl ∈ vertSet J}) ∧
  (∀ (τ τ' : Type) [Fintype τ] [DecidableEq τ] [Fintype τ'] [DecidableEq τ']
      (K : Ideal (MvPolynomial τ ℂ)) (K' : Ideal (MvPolynomial τ' ℂ))
      (Θ : (τ → ℂ) ≃ₗ[ℂ] (τ' → ℂ)),
      K'.map (pullLin Θ.toLinearMap) = K → Θ '' vertSet K = vertSet K') ∧
  (∀ (σ β σ' β' : Type) [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] [Fintype σ']
      [DecidableEq σ'] [Fintype β'] [DecidableEq β'] (J : Ideal (MvPolynomial σ ℂ))
      (J' : Ideal (MvPolynomial σ' ℂ)) (Θ : (σ ⊕ β → ℂ) ≃ₗ[ℂ] (σ' ⊕ β' → ℂ)),
      IsConeIdeal J → IsConeIdeal J' →
      (J'.map (rename (Sum.inl : σ' → σ' ⊕ β'))).map (pullLin Θ.toLinearMap) =
        J.map (rename (Sum.inl : σ → σ ⊕ β)) →
      ∃ (V : Submodule ℂ (σ → ℂ)) (V' : Submodule ℂ (σ' → ℂ)),
        (V : Set (σ → ℂ)) = vertSet J ∧ (V' : Set (σ' → ℂ)) = vertSet J' ∧
        Nonempty (((σ → ℂ) ⧸ V) ≃ₗ[ℂ] ((σ' → ℂ) ⧸ V')))

/-! ## The surjectivity in the proof of Prop. 2.1 -/

/-- The presentation `F₁ → F₀ → I` (`M₀`, `π₀`) of `I = I_1⁰`, the quotient map `q : I → W` with
`Φ₀ = q ∘ π₀` onto, `F₁` free, and `S` a set of matrices (the `A_ξ` of the directions `ξ` of `H_m`)
such that every `A` satisfies `π₀ ∘ (A - s) = h ∘ M₀` for some `s ∈ S` and `h : F₀ → I`
(the Kodaira–Spencer step of the proof of Prop. 2.1 of `window_germ_note.tex`). Then
`(s, δ) ↦ Φ₀ ∘ s + δ ∘ M₀` maps `S × Hom(F₀, W)` onto `Hom(F₁, W)`. -/
def DerivativeOnto : Prop :=
  ∀ (R F₀ F₁ I W : Type) [CommRing R] [AddCommGroup F₀] [Module R F₀] [AddCommGroup F₁]
    [Module R F₁] [Module.Free R F₁] [AddCommGroup I] [Module R I] [AddCommGroup W] [Module R W]
    (π₀ : F₀ →ₗ[R] I) (q : I →ₗ[R] W) (M₀ : F₁ →ₗ[R] F₀) (S : Set (F₁ →ₗ[R] F₀)),
    Function.Surjective (q ∘ₗ π₀) →
    (∀ A : F₁ →ₗ[R] F₀, ∃ s ∈ S, ∃ h : F₀ →ₗ[R] I, π₀ ∘ₗ (A - s) = h ∘ₗ M₀) →
    ∀ t : F₁ →ₗ[R] W, ∃ s ∈ S, ∃ δ : F₀ →ₗ[R] W, t = (q ∘ₗ π₀) ∘ₗ s + δ ∘ₗ M₀

/-! ## `𝒜_n` near `a_T` -/

/-- Coordinates near `a_T`: the entries `(k, l)` of `X - X_T` and `Y - Y_T`, and the chart of
`H_n` at `I_ν`. -/
abbrev ACoord (μ ν lam : YoungDiagram) := (Dir × Skew μ lam × Skew μ lam) ⊕ ChartVar ν

/-- The weights through `φ_T`: `X_kl ↦ ε₁ + d_l - d_k`, `Y_kl ↦ ε₂ + d_l - d_k`
(`window_germ_note.tex`, (1.1)), where `d_k = cellWt b_k` is the weight of the box `b_k`. The
chart of `H_n` at `I_ν` has the weights `chartWt ν`. -/
def wA (μ ν lam : YoungDiagram) : ACoord μ ν lam → TBasis →₀ ℤ :=
  Sum.elim (fun v => dirWt v.1 + cellWt v.2.2.1 - cellWt v.2.1.1) (chartWt ν)

/-- The pair `(X, Y)` at a point of the coordinates. -/
def matAt {μ ν lam : YoungDiagram} (z : ACoord μ ν lam → ℂ) (d : Dir) :
    Matrix (Skew μ lam) (Skew μ lam) ℂ :=
  fun k l => skewMat μ lam d k l + z (.inl (d, k, l))

/-- `ℂ^n_{X,Y}` is a cyclic module. -/
def IsCyclicPair {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) : Prop :=
  ∃ v : ι → ℂ, Submodule.span ℂ (Set.range fun p : ℕ × ℕ => (X ^ p.1 * Y ^ p.2).mulVec v) = ⊤

/-- The graph of `Ann` over the cyclic commuting pairs, in the coordinates near `a_T`. -/
def Aset (μ ν lam : YoungDiagram) : Set (ACoord μ ν lam → ℂ) :=
  {z | matAt z .x * matAt z .y = matAt z .y * matAt z .x ∧
    IsCyclicPair (matAt z .x) (matAt z .y) ∧ IsChartPoint ν (z ∘ Sum.inr) ∧
    pointIdeal ν (z ∘ Sum.inr) = Ideal.span {f | evalPair (matAt z .x) (matAt z .y) f = 0}}

/-- The ideal of `𝒜_n` near `a_T`. -/
def Aideal (μ ν lam : YoungDiagram) : Ideal (MvPolynomial (ACoord μ ν lam) ℂ) :=
  vanishingIdeal ℂ (Aset μ ν lam)

/-- The coordinates `g - 1` of `GL_n` near `1`, with the weights of the conjugation through
`φ_T`: `(k, l) ↦ d_l - d_k`, where `d_k = cellWt b_k` is the weight of the box `b_k`. -/
def glWt (μ lam : YoungDiagram) (p : Skew μ lam × Skew μ lam) : TBasis →₀ ℤ :=
  cellWt p.2.1 - cellWt p.1.1

/-- **Theorem 1.3, for tangent cones** (a statement, used as a hypothesis). The tangent cones of
`𝔏 × GL_n` at `(I_T, 1)` and of `𝒜_n × ℂ^{2m+n}` at `(a_T, 0)` have coordinate rings isomorphic by
a map that sends each coordinate to a polynomial of the same weight for `𝕋` and the total degree.
This is what the germ isomorphism of `window_germ_note.tex`, Theorem 1.3, gives on the associated
graded rings. -/
def WindowGermTC : Prop :=
  ∀ μ ν lam : YoungDiagram, μ ≤ lam → lam.size = μ.size + ν.size →
    ∃ (L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ)
      (e : (MvPolynomial (TVar μ ν lam ⊕ (Skew μ lam × Skew μ lam)) ℂ ⧸
          tangentConeIdeal ((unionIdeal μ ν lam).map (rename Sum.inl))) ≃ₐ[ℂ]
        (MvPolynomial (ACoord μ ν lam ⊕ Fin (2 * μ.size + ν.size)) ℂ ⧸
          tangentConeIdeal ((Aideal μ ν lam).map (rename Sum.inl)))),
      (∀ j, L j TBasis.deg = 0) ∧
      IsEquivariant (refineW TBasis.deg (Sum.elim (wT μ ν lam) (glWt μ lam)))
        (refineW TBasis.deg (Sum.elim (wA μ ν lam) L)) e

/-! ## A one-parameter group of diagonal matrices -/

/-- The lattice of `𝕋 × ℂ^×` with the total degree: `some b` for `b : TBasis`, `none` for the
character `θ` of `ℂ^×`. -/
abbrev WtTh := Option TBasis →₀ ℤ

/-- `𝕋` with the total degree inside `WtTh`. -/
def embT : (TBasis →₀ ℤ) →+ WtTh := Finsupp.mapDomain.addMonoidHom some

/-- The character `θ`. -/
def thetaVec : WtTh := Finsupp.single none 1

/-- The restriction to `𝕋` through `τ ↦ (τ, a(τ))` for the character `a` of `𝕋`: `θ ↦ a`. -/
def specTh (a : TBasis →₀ ℤ) : WtTh →+ (TBasis →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun o : Option TBasis =>
    o.elim a (fun b => Finsupp.single b 1)).toAddMonoidHom

/-- `g` defines a one-parameter group of diagonal matrices that commutes with `X_T` and `Y_T`:
a nonzero entry `(k, l)` has `g k = g l`. -/
def IsZChar (μ lam : YoungDiagram) (g : Skew μ lam → ℤ) : Prop :=
  ∀ d k l, skewMat μ lam d k l ≠ 0 → g k = g l

/-- The weights of the coordinates near `a_T` for `𝕋 × ℂ^×`, with `ℂ^×` acting through the
diagonal matrices `diag(s^{g k})`: `X_kl ↦ ε₁ + d_l - d_k + (g l - g k) θ`, and likewise for
`Y_kl` with `ε₂`, where `d_k = cellWt b_k`. The chart of `H_n` at `I_ν` has the weights
`chartWt ν`. -/
def wAg (μ ν lam : YoungDiagram) (g : Skew μ lam → ℤ) : ACoord μ ν lam → WtTh
  | .inl v => embT (dirWt v.1 + cellWt v.2.2.1 - cellWt v.2.1.1) + (g v.2.2 - g v.2.1) • thetaVec
  | .inr v => embT (chartWt ν v)

/-- The reindexing of the coordinates by a bijection of the boxes. -/
def acoordEquiv {μ ν lam μ' lam' : YoungDiagram} (e : Skew μ lam ≃ Skew μ' lam') :
    ACoord μ ν lam ≃ ACoord μ' ν lam' :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl Dir) (Equiv.prodCongr e e)) (Equiv.refl _)

/-- **`𝒜_n` depends only on `(X_T, Y_T)` and `ν`** (Remark 1.7): a bijection of the boxes
that preserves the matrices of `x` and `y` identifies the ideals. -/
def AidealReindex : Prop :=
  ∀ (μ ν lam μ' lam' : YoungDiagram) (e : Skew μ lam ≃ Skew μ' lam'),
    (∀ d, (skewMat μ' lam' d).submatrix e e = skewMat μ lam d) →
    Aideal μ ν lam = (Aideal μ' ν lam').comap (rename (acoordEquiv (ν := ν) e))

/-- **`𝒜_n` is stable under `𝕋` and `ρ`** (§1 and Cor. 1.5 (iv)): for every `g` with
`IsZChar`, the ideal of `𝒜_n` near `a_T` is homogeneous for `wAg g`. -/
def AidealHomogeneous : Prop :=
  ∀ (μ ν lam : YoungDiagram) (g : Skew μ lam → ℤ), IsZChar μ lam g →
    IsHomogeneousIdeal (wAg μ ν lam g) (Aideal μ ν lam)

/-! ## The `K`-polynomials of the cones -/

/-- `𝒦(TC_{a_T} 𝒜_n)` for `𝕋` acting through `φ_T`, with the total degree. -/
def kA (μ ν lam : YoungDiagram) : (TBasis →₀ ℤ) → ℤ :=
  kPoly (refineW TBasis.deg (wA μ ν lam)) (tangentConeIdeal (Aideal μ ν lam))

/-- `𝒦(TC_{a_T} 𝒜_n)` for `𝕋 × ℂ^×` acting through `φ_T` and `ρ_g`, with the total degree. -/
def kAg (μ ν lam : YoungDiagram) (g : Skew μ lam → ℤ) : WtTh → ℤ :=
  kPoly (refineW (some TBasis.deg) (wAg μ ν lam g)) (tangentConeIdeal (Aideal μ ν lam))

end Window

end

end UnionCorr
