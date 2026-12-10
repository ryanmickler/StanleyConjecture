import StanleyConj.MacPieriHolds
import StanleyConj.MWRuleOfPieri
import StanleyConj.MWPsiMain

/-!
# The Matveev–Wei rule and Matveev–Wei's Theorem 1.4, unconditionally

This file states the rule of `MWRule.lean` (`mw_rule_holds`) and Theorem 1.4 of Matveev–Wei as
printed (`matveev_wei_2301_06500v1_thm_1_4_as_printed`) with no hypothesis beyond the existence of
a Macdonald family `P` (`IsMacdonaldP`). The four results of Macdonald's book that
`mw_rule_of_macdonald_results` and
`matveev_wei_2301_06500v1_thm_1_4_as_printed_of_macdonald_pieri_rules` assume are proved in the
library: the vertical Pieri formula VI (6.24)(iv)
(`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`), the horizontal Pieri formula VI (6.24)(i)
(`macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds`), VI (4.9)
(`macdonald1995_vi_eq_4_9_one_row_holds`) and VI (4.15) for `r = 1`
(`macdonald1995_vi_eq_4_15_d1_eigenvalue_holds`). A Macdonald family exists by
`macdonald1995_vi_eq_4_7_exists_unique`.

**Sources.**
* K. Matveev, Y. Wei, arXiv:2301.06500v1, Theorem 1.4.
* `mw_rule.tex` (version of 5 December 2026), Theorem 2.11. Ours.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (4.7), (4.9),
  (4.15), (6.24).
-/

open YoungDiagram SymFun StanleyDiagram

noncomputable section

/-- **The Matveev–Wei rule** (`mw_rule.tex`, Theorem 2.11), with no hypothesis. For the columns
of a semistandard tableau of shape `ν` and content `λ - μ` with the column condition and the row
gaps `μ_j - μ_{j+1} ≥ N j (j+1)`, where `N j (j+1)` is the number of columns that contain
`j + 1` and not `j`, the diagram `D` of the rule has weight `0` and its value `[D]` with
Macdonald hooks is `⟨J_μ J_ν, J_λ⟩_{q,t}` (`macPair`). Proof: `mw_rule_of_pieri` with the two
Pieri formulas `macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds` and
`macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds`. -/
theorem mw_rule_holds (P : YoungDiagram → SymFun QQt) (hP : IsMacdonaldP macQ macT P) (Y : MWTab)
    (hss : Y.Semistandard) (hC : Y.ColCond) (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    weight (Y.ruleDiagram μ ν lam) = 0 ∧
    macPair macQ macT P μ ν lam = value (macHook macQ macT) (Y.ruleDiagram μ ν lam) :=
  mw_rule_of_pieri macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds P hP Y hss hC μ ν lam hlam hnu
    hgap

/-- **Matveev–Wei, arXiv:2301.06500v1, Theorem 1.4, as printed.** For a semistandard tableau `Y`
of shape `ν` and content `λ - μ` whose columns satisfy the column condition, the coefficient of
`P_λ` in `P_μ P_ν` is `psiTab macB · mwProd Y μ`, the ψ-weight of `Y` times the product of their
formula (1.4). The printed hypothesis `K_{ν,λ-μ} = 1` is replaced by the column condition of their
Proposition 1.3. Proof: `matveev_wei_2301_06500v1_thm_1_4_as_printed_of_macdonald_pieri_rules`
with the four results of Macdonald named in the module docstring, all proved. -/
theorem matveev_wei_2301_06500v1_thm_1_4_as_printed (P : YoungDiagram → SymFun QQt) (hP : IsMacdonaldP macQ macT P)
    (Y : MWTab) (hss : Y.Semistandard) (hC : Y.ColCond) (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) :
    macPCoeff macQ macT P (P μ * P ν) lam = Y.psiTab macB * Y.mwProd μ :=
  matveev_wei_2301_06500v1_thm_1_4_as_printed_of_macdonald_pieri_rules macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds macdonald1995_vi_eq_4_9_one_row_holds macdonald1995_vi_eq_4_15_d1_eigenvalue_holds
    P hP Y hss hC μ ν lam hlam hnu
