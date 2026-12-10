import StanleyConj.WGAChartDefs
import StanleyConj.WGAFlatDefs

/-!
# Proposition 6.1 of the algebraic window germ note: the statement

States Proposition 6.1 (`prop:ideal`) of `window_germ_algebraic.tex`: the ideal `𝔞` and the ideal
of the Zariski closure of `Π°_dis` have the same tangent cone at `p` (`IdealLocal`). The proofs
are in `WGAIdealMatch.lean` and `WGAIdeal.lean`, and the main theorem is `idealLocal`.

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished, called
the note below), §6 "Proof of Theorem 1.2" (`sec:proof`): the paragraph before Proposition 6.1
(the case `a_T ∉ 𝒜_T`), Proposition 6.1 and its proof.

## Conventions

Those of `WGAChartDefs.lean`: `AVar μ ν lam` are the coordinates of the note's space `𝔸`, with the
entries of `X - X_T` and `Y - Y_T` in place of those of `X` and `Y`; `aPt μ ν lam` is the point
`p = (0, P_T, Q_T, X_T, Y_T, 0)`; `aIdeal μ ν lam` is the ideal `𝔞 = 𝔠_μ + (entries of ℰ) + 𝔧`
of Definition 2.2; `piIdeal μ ν lam` is the ideal of the polynomials that vanish on `Π°_dis`, the
ideal of its Zariski closure `Π`.

A polynomial `g` lies in the ideal that `J` generates in the local ring `ℂ[𝔸]_p` exactly when
`h g ∈ J` for a polynomial `h` with `h(p) ≠ 0`: this is `LocMem J p g` (`WGAFlatDefs.lean`).

## The case `a_T ∉ 𝒜_T`

The note treats it before Proposition 6.1: then `𝔧`, and so `𝔞`, contains a polynomial that does
not vanish at `p`, and both ideals generate the whole local ring. The statement below has no
hypothesis `a_T ∈ 𝒜_T` and covers this case: part (i) holds for every polynomial `f` when `𝔞`
contains a polynomial that does not vanish at `p`, and part (ii) does not depend on the case.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

/-- **Proposition 6.1** (`prop:ideal`, note §6). In `ℂ[𝔸]_p` the ideal of the polynomials that
vanish on `Π°_dis` generates the same ideal as `𝔞`. The hypotheses are those of the note's setting
for `μ ≠ ∅`: `μ ⊆ λ`, the cell `(0, 0)` lies in `μ`, and `|λ| = |μ| + |ν|`. The equality is written
as two inclusions:
* (i) every polynomial `f` that vanishes on `Π°_dis` lies in `𝔞 ℂ[𝔸]_p`;
* (ii) every element of `𝔞` vanishes on `Π°_dis`.
Differences from the note: the hypothesis `a_T ∈ 𝒜_T` is not assumed (when it fails, (i) holds
because `𝔞 ℂ[𝔸]_p` is the whole local ring), and the consequences "`p ∈ Π`" and "the local ring of
`Π` at `p` is `ℂ[𝔸]_p/𝔞`" are not part of the statement. The link `gr_p(Π) = gr(B)` of the proof
of Theorem 1.2 is `tcLocalIdeal` (`WGAStage0.lean`), whose hypotheses are (i) and (ii). -/
def IdealLocal : Prop :=
  ∀ μ ν lam : YoungDiagram, μ ≤ lam → (0, 0) ∈ μ.cells → lam.size = μ.size + ν.size →
    (∀ f ∈ piIdeal μ ν lam, LocMem (aIdeal μ ν lam) (aPt μ ν lam) f) ∧
    aIdeal μ ν lam ≤ piIdeal μ ν lam

end WGA

end UnionCorr
