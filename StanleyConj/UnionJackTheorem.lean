import StanleyConj.UnionJackFromFK

/-!
# The Jack equality `g_T = (-1)^N [TC_T]` for every triple

This file gives the library names of three results for the triples `T = (μ, ν; λ)` with
`N = |λ| = |μ| + |ν|` (`union_correspondence_note.tex`, version of 7 December 2026, Corollary 2.3
and equation (2.1)).

* `unionJack`: Conjecture 1 of `UnionConjectures.lean`. The Jack pairing `g_T` is
  `(-1)^N [TC_T]` at `ε₁ = α`, `ε₂ = -1`, stated in the chart space.
* `unionJack_of`: the same result with the hypothesis `TangentSpaceNonzero`, which is not needed.
* `statementF`: Statement F in the localized form of `UnionGrojnowski.lean`.

The proofs are in `UnionJackFromFK.lean`. They take the limit of Claim K (`unionMacAll`,
`UnionFKTheorem.lean`) at `q = 1 + α ε`, `t = 1 + ε` as `ε → 0`. By `#sorry_deps` (28 December
2026) the three theorems use two admitted results, Theorems 1 and 2 of Haiman
(`Isospectral.haiman2001_theorem_1_orderedChart_flat`, `haiman2001_theorem_2_monomial_fibre`).

**The proof in the note.** Appendix A of the note proves Statement F in another way, from the
product of the classes of stratum closures (Theorem A.2) and Nakajima's fixed-point formula for Jack
polynomials (Theorem A.6). `UnionPsiProofs.lean` proves this deduction with the two inputs as
hypotheses (`statementFPsi_of_GrojnowskiProduct`, `statementF_of_GrojnowskiProduct`,
`unionJack_of_GrojnowskiProduct`). The docstrings of the inputs in `UnionPsi.lean` compare them with
the published results.

Everything is in the localized model: the restriction of a class to a fixed point is the class of
its tangent cone (union note (C4); D. Anderson and W. Fulton, *Equivariant Cohomology in Algebraic
Geometry*, Cambridge Stud. Adv. Math. 210, 2024, §17.4, Proposition 4.1, with the check recorded
in `UnionGrojnowski.lean`), and `⋆` is given by the localization formula.
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

/-- **The Jack equality** (`union_correspondence_note.tex`, Corollary 2.3 and equation (2.1)): for
every triple `T = (μ, ν; λ)`, `g_T = (-1)^N [TC_T]` at `ε₁ = α`, `ε₂ = -1`.

It is the limit of Claim K (`unionMacAll`) at `q = 1 + α ε`, `t = 1 + ε` as `ε → 0`. The proof is in
`UnionJackFromFK.lean`. It uses Theorems 1 and 2 of Haiman, through `unionMacAll`. -/
theorem unionJack : UnionJack :=
  JackFromFK.unionJack_from_fk

/-- **Statement F** in the localized form of `UnionGrojnowski.lean`: for every Jack family and all
finitely supported `ϑ₁`, `ϑ₂`, `toSym (ϑ₁ ⋆ ϑ₂) = toSym ϑ₁ · toSym ϑ₂`.

It follows from `unionJack` and `[V_T] ≠ 0` (`tangentSpaceNonzero`) by `unionJackImpliesF`
(`UnionGrojnowskiProofs.lean`). -/
theorem statementF : StatementF :=
  unionJackImpliesF tangentSpaceNonzero unionJack

/-- **The Jack equality** `unionJack` with the hypothesis `[V_T] ≠ 0`, which the proof does not
use. -/
theorem unionJack_of (_hT : TangentSpaceNonzero) : UnionJack :=
  unionJack

end

end UnionCorr
