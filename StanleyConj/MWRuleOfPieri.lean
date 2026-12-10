import StanleyConj.MWRuleFinal
import StanleyConj.MacOneRow
import StanleyConj.MacEigen

/-!
# The Matveev–Wei rule from the two Pieri formulas

This file states the rule of `MWRule.lean` (a Stanley diagram of weight `0` with value
`⟨J_μ J_ν, J_λ⟩_{q,t}`) under the two Pieri formulas of Macdonald only (`mw_rule_of_pieri`).
`mw_rule_of_macdonald_results` (`MWRuleFinal.lean`) assumes four results of Macdonald's book:
the vertical Pieri formula VI (6.24)(iv) (`macdonald1995_vi_eq_6_24_iv_vertical_pieri`), the
horizontal Pieri formula VI (6.24)(i) (`macdonald1995_vi_eq_6_24_i_horizontal_pieri`), VI (4.9)
(`macdonald1995_vi_eq_4_9_one_row`) and VI (4.15) for `r = 1`
(`macdonald1995_vi_eq_4_15_d1_eigenvalue`). The last two are proved in `MacOneRow.lean`
(`macdonald1995_vi_eq_4_9_one_row_holds`) and `MacEigen.lean`
(`macdonald1995_vi_eq_4_15_d1_eigenvalue_holds`), so `mw_rule_of_pieri` assumes the two Pieri
formulas only.

**Sources.**
* `mw_rule.tex` (version of 5 December 2026), Theorem 2.11. Ours.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (6.24)(iv),
  (6.24)(i), (4.9) and (4.15).
-/

open YoungDiagram SymFun StanleyDiagram

noncomputable section

/-- **The Matveev–Wei rule from Macdonald's Pieri formulas.** The conclusion of
`mw_rule_of_macdonald_results`, assuming only Macdonald's vertical Pieri formula VI (6.24)(iv)
with (6.13) and the horizontal Pieri formula VI (6.24)(i). VI (4.9) and VI (4.15) for `r = 1`
are `macdonald1995_vi_eq_4_9_one_row_holds` and `macdonald1995_vi_eq_4_15_d1_eigenvalue_holds`. -/
theorem mw_rule_of_pieri (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri)
    (P : YoungDiagram → SymFun QQt) (hP : IsMacdonaldP macQ macT P) (Y : MWTab)
    (hss : Y.Semistandard) (hC : Y.ColCond) (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    weight (Y.ruleDiagram μ ν lam) = 0 ∧
    macPair macQ macT P μ ν lam = value (macHook macQ macT) (Y.ruleDiagram μ ν lam) :=
  mw_rule_of_macdonald_results hV hH macdonald1995_vi_eq_4_9_one_row_holds macdonald1995_vi_eq_4_15_d1_eigenvalue_holds P hP Y hss hC μ ν lam
    hlam hnu hgap
