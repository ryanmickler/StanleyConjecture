import StanleyConj.GenLinearCone
import StanleyConj.WGAStage2
import StanleyConj.StanleySmoothDefs

/-!
# The tangent cone of the union correspondence is Lagrangian

Here `𝔏` is the union correspondence, `I_T` its torus-fixed point at the triple
`T = (μ, ν; λ)`, and `U_b`, `-L_b` are the weights of the coordinates `u_b`, `l_b` of a box `b`
(`boxU`, `boxL`). The proof that statement (S) (`StatementS`: `𝔏` is smooth at `I_T` whenever
`c^λ_{μν} = 1`) implies Stanley's Conjecture 8.5 needs that, at a smooth point of `𝔏`, the normal
weights of the tangent space are one weight `U_b` or `-L_b` for each box `b` of `μ`, `ν`, `λ`.
This follows from the tangent space being a `𝕋`-stable Lagrangian subspace of the tangent space
`V_T` of the chart, for the form `sympT = ω_μ + ω_ν - ω_λ`. The statement `StanleyDegeneration`
(Theorem 1.2 of `stanley_sums_note.tex`) gives the same weights by another route. It is proved in
`StanleySumDegeneration.lean`.

**Sources.** The weights are those found in Section 2 of `stanley85_from_smoothness_note.tex`
(note of 9 December 2026). That note uses that `𝔏` is Lagrangian, which is Lemma 2.2 (ii) of
`union_correspondence_note.tex` (note of 6 and 7 December 2026, Appendix F of 9 December 2026). The
statement `StanleyDegeneration` is Theorem 1.2 of `stanley_sums_note.tex` (note of 8 December
2026). The proof of `tangentCone_lagrangian` in the Lean files is ours and unpublished.

* `sympT μ ν lam`: the form `ω_μ + ω_ν - ω_λ` on the tangent vectors of the chart space of the
  triple, with `ω_ρ = WGA.symp ρ`, `ω((a, b), (a', b')) = tr(a b' - b a')`. Its nondegeneracy on
  `tanSpace ρ` is proved (`WGA.tangentChart`).
* `tcZero μ ν lam`: the points of the chart space on which the tangent cone ideal of `𝔏` vanishes.

The theorem `tangentCone_lagrangian` (at a triple with `I_T ∈ 𝔏` whose tangent cone is linearly
an affine space of dimension `d`, `d = 2|λ|` and `sympT` vanishes on `tcZero`) is proved in
`SmoothOneHook.lean`, section
`Lagrangian`, from `SmoothLagLocal.lean`, `SmoothLagUnion.lean` and `unionDimLowerBound`
(`SmoothUnionDimLowerBound.lean`, proved in `UnionDimLowerBound.lean`), with no `sorry`.
-/

open MvPolynomial

namespace UnionCorr

namespace StanleySmooth

open KTT

noncomputable section

/-- **The form `ω_μ + ω_ν - ω_λ`** on the tangent vectors of the chart space of the triple
`(μ, ν; λ)`, with `ω_ρ((a, b), (a', b')) = tr(a b' - b a')` (`WGA.symp`). -/
def sympT (μ ν lam : YoungDiagram) (z z' : TVar μ ν lam → ℂ) : ℂ :=
  WGA.symp μ (comp1 z) (comp1 z') + WGA.symp ν (comp2 z) (comp2 z') -
    WGA.symp lam (comp3 z) (comp3 z')

/-- **The tangent cone of `𝔏` at `I_T` as a set**: the points of the chart space at which every
element of the tangent cone ideal (`tangentConeIdeal (unionIdeal μ ν lam)`) vanishes. -/
def tcZero (μ ν lam : YoungDiagram) : Set (TVar μ ν lam → ℂ) :=
  {z | ∀ f ∈ tangentConeIdeal (unionIdeal μ ν lam), eval z f = 0}

end

end StanleySmooth

end UnionCorr
