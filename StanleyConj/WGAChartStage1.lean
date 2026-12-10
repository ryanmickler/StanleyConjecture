import StanleyConj.WGAChartNested
import StanleyConj.WGAChartTC
import StanleyConj.WGAChartIso

/-!
# The algebraic window germ theorem: the explicit chart (the four statements)

`window_germ_algebraic.tex` (`stanley/hidden_structure_2/`, version of 8 December 2026, ours and
unpublished), §2. The statements are in `WGAChartDefs.lean`. The files:
* `WGAChartBasic.lean`, `WGAChartCount.lean`: Lemma 2.1 (`trivialColumns`) and the structure of
  `𝐗`, `𝐘`, `w_b`, `Ω`;
* `WGAChartNested.lean`: Proposition 2.3 (`nestedChart`);
* `WGAChartNum.lean`: the numerators of `Ψ`, `Ψ'`, their values and their degrees for `𝕋`;
* `WGAChartGen.lean`, `WGAChartGraded.lean`: tangent cones under maps with a denominator, and
  graded matrices of polynomials;
* `WGAChartTC.lean`, `WGAChartIso.lean`: `ChartTC` and `ChartIso` from Proposition 2.3.

These files use no outside input: every step is a polynomial identity, linear algebra, or the
description of Haiman's charts already proved in `UnionChartBasis.lean`.
-/

namespace UnionCorr

namespace WGA

/- Proof (source). Note, Proposition 2.4 (lines 306–334), last sentence: from Proposition 2.3
(`nestedChart`) by `chartTC_of_nested`, whose Proof (source) block gives the argument and its
departure from the note (maps with denominators and tangent cone ideals instead of an isomorphism
of varieties and the induced isomorphism of graded rings). -/
/-- **`gr_{(0,1)}(𝔏_T × GL_S) ≅ gr_p(Π)`, homogeneously for `𝕋`** (Proposition 2.4, last
sentence), for tangent cone ideals. -/
theorem chartTC : ChartTC := chartTC_of_nested nestedChart

/- Proof (source). Note, Proposition 2.4 (lines 306–334): from Proposition 2.3 (`nestedChart`) by
`chartIso_of_nested`, whose Proof (source) block gives the argument. -/
/-- **Proposition 2.4**: `Ψ` is an isomorphism `𝔏_T × GL_S → Π ∩ D_G` with the inverse `Ψ'`,
equivariant for `𝕋`, with `Ψ(0, 1) = p`; so `0 ∈ 𝔏_T` exactly when `p ∈ Π`. -/
theorem chartIso : ChartIso := chartIso_of_nested nestedChart

end WGA

end UnionCorr
