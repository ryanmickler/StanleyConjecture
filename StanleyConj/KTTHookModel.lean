import StanleyConj.KTTHookModelYFamily
import StanleyConj.KTTHookModelWeights

/-!
# `KTT.HookModel`: Lemma 2.1 of `ktt_tangent_cones_note.tex`, for tangent cones

Proves `hookModel : UnionCorr.KTT.HookModel` (the statement is in `KTTDefs.lean`): for a vertical
strip `λ/μ` of `k + 2` boxes and `ν = (2, 1^k)`, the tangent cone of the model `𝒜_{k+2}` at `a_T`
and the tangent cone of `Y_{k+2} × ℂ^{k+1}` at `y_T` have isomorphic coordinate rings, by a linear
map that is equivariant for the torus `𝕋`.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, ours, unpublished and not
refereed), Theorem 1.1 and Proposition 1.2, which proves `hookModel`. The statement is Lemma 2.1
(label `lem:model`) of `ktt_tangent_cones_note.tex` (version of 8 December 2026).

The files, in the order of `hook_model_algebraic.tex` (called the note below):
* `KTTHookModelDefs`, `KTTHookModelAlg`, `KTTHookModelDet`: the model matrices `𝖸`, `𝖰`, `𝖴` of
  the chart of `ν = (2, 1^k)` and Lemma 2.1 of the note (`eq:char`, `eq:trace`, `eq:adj`);
* `KTTHookModelChart`, `KTTHookModelCells`: the map `κ`, `κ ∘ ζ = id` (Lemma 2.3) and Lemma 2.4;
* `KTTHookModelCH`: Lemma 3.1 (Jacobi's formula at `0`, `eq:CH1`, `eq:CH2`);
* `KTTHookModelConj`: Lemma 4.1 (the set `𝒜°_T` by conjugation);
* `KTTHookModelPoints`, `KTTHookModelSteps`, `KTTHookModelBase`: the maps `Θ`, `Ξ`, Steps 15–17
  and 20;
* `KTTHookModelStep18`, `KTTHookModelStep19`, `KTTHookModelYFamily`: Steps 18 and 19 (with
  Lemmas 4.2 and 4.4);
* `KTTHookModelWt`, `KTTHookModelWeights`: Step 21 for `Ξ`;
* `KTTHookModelTC`: Lemma 6.1 (`lem:low`, Step 23);
* this file: Step 24.
-/

open MvPolynomial

namespace UnionCorr

namespace KTT

open Hook

/- Proof (source). `hook_model_algebraic.tex`, Step 24: "Apply Lemma~\ref{lem:low} to
$V:=\AAA_A$ with the coordinates centred at $a_T$, $V':=\AAA_Y$ with the coordinates centred at
$y_T$, $F:=\Theta(a_T+\cdot)-y_T$, $F':=\Xi(y_T+\cdot)-a_T$, $I:=\fj$ and
$I':=\{f(y_T+\cdot):\ f\in\fy\}$. $F(0)=0$ and $F'(0)=0$ by \eqref{eq:base}; (a) and (c) are
Proposition~\ref{prop:rings}(a), (b); (b) is \eqref{eq:TX}. By definition
$\init_0(I)=\init_{a_T}(\fj)$ and $\init_0(I')=\init_{y_T}(\fy)$. The isomorphism $\eta$ of the lemma
maps the class of a coordinate of $\AAA_A$ to the class of the part of degree $1$ of the
corresponding coordinate of $F'$. By Step~21 that coordinate of $F'$ is homogeneous of the weight
\eqref{eq:wA}, so its part of degree $1$ is."

In the Lean proof Lemma 6.1 is `tcIso_of_maps`, applied to `Θ^* = ThS ι`, `Ξ^* = XiS ι` (the
pull-backs, with the coordinates of `𝔸_A` already centred at `a_T` and those of `𝔸_Y` not
centred; the translation by `y_T` is done inside `tcIso_of_maps`). Its hypotheses are Step 18
(`ThS_mem_Aideal`), Step 19 (`XiS_mem_YLideal`), Step 16 (`XiS_ThS`), Step 17 (`xiAt_thetaAt`),
Step 20 (`thetaAt_zero`, `xiAt_yPt`) and Step 21 (`XiS_isWeightedHomogeneous`,
`wYL_eq_zero_of_yPt_ne_zero`). The hypotheses `μ ≤ λ` and `|λ| = |μ| + s` of the statement are not
used beyond the bijection `ι`, which gives the number of boxes. -/
/-- **Lemma 2.1 of `ktt_tangent_cones_note.tex`, for tangent cones** (`KTT.HookModel`): for
`μ ⊆ λ` with `|λ| = |μ| + k + 2` and a numbering `ι` of the boxes of `λ/μ`, the tangent cones of
`𝒜_{k+2}` at `a_T` and of `Y_{k+2} × ℂ^{k+1}` at `y_T` have coordinate rings isomorphic by a
linear isomorphism, equivariant for the weights `hookHom` on `Y_{k+2}` and `stairL (k + 2)` on
`ℂ^{k+1}`. -/
theorem hookModel : HookModel := by
  intro μ lam k _ _ ι
  have hcard : Fintype.card (Window.Skew μ lam) = k + 2 := by
    rw [Fintype.card_congr ι, Fintype.card_fin]
  have hΘΞ : ∀ v, X v - ThS ι (XiS ι (X v)) ∈ Window.Aideal μ (hook21 k) lam := by
    intro v
    rw [Window.Aideal, mem_vanishingIdeal_iff]
    intro z hz
    rw [map_sub, aeval_eq_eval, eval_X, eval_ThS, eval_XiS, eval_X, xiAt_thetaAt ι hcard hz,
      sub_self]
  have hΘ0 : ∀ v, constantCoeff (ThS ι (X v)) = yPt μ lam ι v := by
    intro v
    rw [← eval_zero, eval_ThS, eval_X, thetaAt_zero]
  have hΞ0 : ∀ v, eval (yPt μ lam ι) (XiS ι (X v)) = 0 := by
    intro v
    rw [eval_XiS, eval_X, xiAt_yPt ι hcard]
    rfl
  exact tcIso_of_maps (Window.Aideal μ (hook21 k) lam) (YLideal (k + 2) (k + 2 - 1)) (yPt μ lam ι)
    (ThS ι) (XiS ι) (ThS_mem_Aideal ι hcard) (XiS_mem_YLideal ι) (XiS_ThS ι) hΘΞ hΘ0 hΞ0
    (Window.wA μ (hook21 k) lam) (wYL (hookHom μ lam ι) (stairL (k + 2)))
    (wYL_eq_zero_of_yPt_ne_zero ι) (XiS_isWeightedHomogeneous ι)

end KTT

end UnionCorr
