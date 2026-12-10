import StanleyConj.MacNormFormula

/-!
# The Matveev–Wei rule with the norm formula discharged

This file gives the two forms of the rule of `MWRule.lean` (a Stanley diagram of weight `0` whose
value is `⟨J_μ J_ν, J_λ⟩_{q,t}`) in which Macdonald's norm formula is no longer a hypothesis.
The rule theorems `mw_rule_of_mwFormula` (`MWFormula.lean`) and `mw_rule_of_macdonald`
(`MWPairFormProof.lean`) assume `macdonald1995_vi_eq_6_19_norm_formula`, Macdonald VI (6.19). That
formula is proved as `MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`
(`MacNormFormula.lean`, which imports `MWPairFormProof.lean`), so it is discharged in this
separate file.

**Sources.**
* K. Matveev, Y. Wei, arXiv:2301.06500v1, Theorem 1.4.
* `mw_rule.tex` (version of 5 December 2026), Theorem 2.11, Theorem 2.13 and Lemma 13.1. Ours.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (6.19), (6.24),
  (4.9) and (4.15).

* `mw_rule_of_printed_formula`: the rule from Matveev–Wei's formula (1.4) as printed
  (`matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff`) and `mw_rule.tex` Lemma 13.1
  (`MWPsiBlocks`) only.
* `mw_rule_of_macdonald_results`: the rule from Macdonald's vertical and horizontal
  Pieri rules VI (6.24)(iv), (i), VI (4.9) and VI (4.15) only, through `pair_form`
  (`mw_rule.tex` Theorem 2.13), proved in `MWPairFormProof.lean`. Both theorems depend on
  `propext`, `Classical.choice` and `Quot.sound` only.
-/

open YoungDiagram SymFun StanleyDiagram

noncomputable section

/-- **The Matveev–Wei rule from their printed formula.** Assume `matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff` (Matveev–Wei
Theorem 1.4 as printed, `mw_rule.tex` Theorem 13.2) and `MWPsiBlocks` (`mw_rule.tex` Lemma 13.1).
For the columns of a semistandard tableau of shape `ν` and content `λ - μ` with the column
condition and the row gaps `μ_j - μ_{j+1} ≥ N j (j+1)`, where `N j (j+1)` is the number of
columns that contain `j + 1` and not `j`, the diagram `D` of the rule has weight `0` and its
value `[D]` with Macdonald hooks is `⟨J_μ J_ν, J_λ⟩_{q,t}`. -/
theorem mw_rule_of_printed_formula (hMW : matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff) (hψ : MWPsiBlocks)
    (P : YoungDiagram → SymFun QQt) (hP : IsMacdonaldP macQ macT P) (Y : MWTab)
    (hss : Y.Semistandard) (hC : Y.ColCond) (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    weight (Y.ruleDiagram μ ν lam) = 0 ∧
    macPair macQ macT P μ ν lam = value (macHook macQ macT) (Y.ruleDiagram μ ν lam) :=
  mw_rule_of_mwFormula hMW hψ MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds P hP Y hss hC μ ν lam hlam hnu
    hgap

/-- **The Matveev–Wei rule from Macdonald's results.** The conclusion and the hypotheses on the
tableau of `mw_rule_of_printed_formula`, assuming
only Macdonald's vertical Pieri rule VI (6.24)(iv) with (6.13), the horizontal Pieri rule VI
(6.24)(i), VI (4.9) and VI (4.15), through `pair_form` (`mw_rule.tex` Theorem 2.13). -/
theorem mw_rule_of_macdonald_results (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri)
    (hP1 : macdonald1995_vi_eq_4_9_one_row) (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue)
    (P : YoungDiagram → SymFun QQt) (hP : IsMacdonaldP macQ macT P) (Y : MWTab)
    (hss : Y.Semistandard) (hC : Y.ColCond) (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    weight (Y.ruleDiagram μ ν lam) = 0 ∧
    macPair macQ macT P μ ν lam = value (macHook macQ macT) (Y.ruleDiagram μ ν lam) :=
  mw_rule_of_macdonald hV hH hP1 hE MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds P hP Y hss hC μ ν lam hlam
    hnu hgap

end
