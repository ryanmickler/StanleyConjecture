import StanleyConj.WGAStage0
import StanleyConj.WGAAux
import StanleyConj.WGATangent
import StanleyConj.WGAOnto

/-!
# The algebraic window germ theorem: the linear algebra at the point `p`

Proves the linear algebra at the point `p` of §3 of `window_germ_algebraic.tex` (version of
8 December 2026, ours, unpublished, called the note below). The statements are in `WGADefs.lean`.
The proofs are in
`WGAAux.lean` (`pathLift`, `borderCharIdentity`, `tangentLinearParts`), `WGATangent.lean`
(`Tangent.tangentChart_of`, Lemma 3.1) and `WGAOnto.lean` (`Onto.derivativeOnto_of`,
Proposition 3.2), with the tools of `WGAGraded.lean`. This file puts them together. The notation
(`T`, `Nm`, `Nm_PQ`, `Λ`, `𝔈`, `X_1`, `Y_1`, `Q_A`, `conj`, `u`, `v`, `U_b`, `L_b`) is that of the
module docstring of `WGADefs.lean`.
-/

namespace UnionCorr

namespace WGA

/-- **Lemma 3.1** of the note (`TangentChart`): for every `μ`, the space `T` of the tangent vectors
`(a, b)` of `𝔸_μ` at `0` with `[a, Y_1] + [X_1, b] = 0` has dimension `2|μ|`, the form
`ω((a, b), (a', b')) = tr(a b' - b a')` is nondegenerate on `T`, `T` is homogeneous for the degrees
of the coordinates, and its character is `conj(Q_μ) + uv Q_μ - (1-u)(1-v) Q_μ conj(Q_μ)`. The
proof is `tangentChart_of` (`WGATangent.lean`), where the departures from the note's proof are
listed. -/
theorem tangentChart : TangentChart := Tangent.tangentChart_of pathLift borderCharIdentity

/-- The character (3.1) of the coordinates on `T` is `Σ_{b ∈ B_μ} (e^{U_b} + e^{-L_b})` (note
lines 402–404, by (E5), which is `TanChar.tanChar_eq`). -/
theorem coordChar_tanSpace (μ : YoungDiagram) :
    coordChar (chartWt μ) (tanSpace μ) = tanChar μ := by
  rw [(tangentChart μ).2.2.2, TanChar.tanChar_eq]

/-- **Proposition 3.2** of the note (`DerivativeOnto`): for `μ ⊆ λ` with `(0, 0) ∈ μ`, the map
`Λ` sends `T ⊕ Nm_PQ` onto `𝔈`, its kernel `K` on `T ⊕ Nm_PQ` has dimension `2|μ| + |S|`, `K` is
homogeneous, and the character of the coordinates on `K` is
`Σ_{b ∈ B_μ} (e^{U_b} + e^{-L_b}) + (1 - (1-u)(1-v) Q_μ) conj(Q_S)`. The proof is
`derivativeOnto_of` (`WGAOnto.lean`), where the departures from the note's proof are listed. -/
theorem derivativeOnto : DerivativeOnto :=
  Onto.derivativeOnto_of tangentChart pathLift borderCharIdentity

end WGA

end UnionCorr
