import StanleyConj.WindowDefs
import StanleyConj.GenCharacters

/-!
# The window germ statement with the weights of the free factor

This file states the window germ theorem with the weights of the free factor: the tangent cone of
the union correspondence at a triple is isomorphic, equivariantly, to the tangent cone of the
window germ times an affine space. The statement is for every triple `(μ, ν; λ)` with `μ ⊆ λ`.

**Sources.** Both are ours and unpublished, in `stanley/hidden_structure_2/`:
`window_germ_note.tex` (version of 8 December 2026), Theorem 1.3 with the weights of the free
factor from the proof of its Proposition 2.1, and `window_germ_algebraic.tex` (version of
8 December 2026), which proves it for general triples (the files `WGA*.lean`).

* `WindowGermTCw`: the statement for all triples with `μ ⊆ λ` and `|λ| = |μ| + |ν|`.
* `WindowGermTCwAt`: the statement for one triple, and `windowGermTCw_iff`, the equivalence of the
  two forms.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

noncomputable section

open Classical

/-- **Window germ note Theorem 1.3 with the weights of the free factor** (proved as
`WGA.windowGermTCw`, `WGAAssembly.lean`). For every triple `(μ, ν; λ)` with `μ ⊆ λ` and
`|λ| = |μ| + |ν|` there are weights `L j : TBasis →₀ ℤ`, `j < 2|μ| + |ν|`, of degree `0` along
`TBasis.deg`, and a `ℂ`-algebra isomorphism `e` from the tangent-cone ring of `unionIdeal μ ν lam`
(in the variables `TVar μ ν lam` and `Window.Skew μ lam × Window.Skew μ lam`) to the tangent-cone
ring of `Window.Aideal μ ν lam` (in the variables `Window.ACoord μ ν lam` and `2|μ| + |ν|` free
variables). The weights satisfy `Σ_j e^{L j} = ch(T_μ) + (1 - (1-u)(1-v) Q_μ) · conj(Q_{λ/μ})`, with
`ch(T_μ) = tanChar μ`, `u = ex (wt2 1 0)`, `v = ex (wt2 0 1)`, `Q_μ = qChar μ.cells` and
`Q_{λ/μ} = qChar (λ.cells \ μ.cells)`. The map `e` is equivariant for the weights `wT μ ν lam` and
`Window.glWt μ lam` on the source and `Window.wA μ ν lam` and `L` on the target, refined by
`TBasis.deg`. -/
def WindowGermTCw : Prop :=
  ∀ μ ν lam : YoungDiagram, μ ≤ lam → lam.size = μ.size + ν.size →
    ∃ (L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ)
      (e : (MvPolynomial (TVar μ ν lam ⊕ (Window.Skew μ lam × Window.Skew μ lam)) ℂ ⧸
          tangentConeIdeal ((unionIdeal μ ν lam).map (rename Sum.inl))) ≃ₐ[ℂ]
        (MvPolynomial (Window.ACoord μ ν lam ⊕ Fin (2 * μ.size + ν.size)) ℂ ⧸
          tangentConeIdeal ((Window.Aideal μ ν lam).map (rename Sum.inl)))),
      (∀ j, L j TBasis.deg = 0) ∧
      ∑ j, ex (L j) = tanChar μ + (1 - (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar μ.cells) *
        conj (qChar (lam.cells \ μ.cells)) ∧
      IsEquivariant (refineW TBasis.deg (Sum.elim (wT μ ν lam) (Window.glWt μ lam)))
        (refineW TBasis.deg (Sum.elim (Window.wA μ ν lam) L)) e

end

/-- **`WindowGermTCw` for one triple** `T = (μ, ν; λ)`: there are weights `L` of degree `0` and an
equivariant `ℂ`-algebra isomorphism `e` between the tangent-cone rings of `unionIdeal μ ν lam` and
of `Window.Aideal μ ν lam` with `2|μ| + |ν|` free variables, with the character identity for `L`,
exactly as stated in `WindowGermTCw`, but without its hypotheses `μ ⊆ λ` and
`|λ| = |μ| + |ν|`. `WindowGermTCw` is `WindowGermTCwAt μ ν lam` for every triple satisfying them
(`windowGermTCw_iff`). -/
def WindowGermTCwAt (μ ν lam : YoungDiagram) : Prop :=
  ∃ (L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ)
    (e : (MvPolynomial (TVar μ ν lam ⊕ (Window.Skew μ lam × Window.Skew μ lam)) ℂ ⧸
        tangentConeIdeal ((unionIdeal μ ν lam).map (rename Sum.inl))) ≃ₐ[ℂ]
      (MvPolynomial (Window.ACoord μ ν lam ⊕ Fin (2 * μ.size + ν.size)) ℂ ⧸
        tangentConeIdeal ((Window.Aideal μ ν lam).map (rename Sum.inl)))),
    (∀ j, L j TBasis.deg = 0) ∧
    ∑ j, ex (L j) = tanChar μ + (1 - (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar μ.cells) *
      conj (qChar (lam.cells \ μ.cells)) ∧
    IsEquivariant (refineW TBasis.deg (Sum.elim (wT μ ν lam) (Window.glWt μ lam)))
      (refineW TBasis.deg (Sum.elim (Window.wA μ ν lam) L)) e

/-- `WindowGermTCw` is `WindowGermTCwAt` for every triple with `μ ⊆ λ` and `|λ| = |μ| + |ν|`. -/
theorem windowGermTCw_iff : WindowGermTCw ↔
    ∀ μ ν lam : YoungDiagram, μ ≤ lam → lam.size = μ.size + ν.size → WindowGermTCwAt μ ν lam :=
  Iff.rfl

end WGA

end UnionCorr
