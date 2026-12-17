import StanleyConj.MWPsiMain
import StanleyConj.MacOneRow
import StanleyConj.MacEigen
import StanleyConj.MacNormFormula

/-!
# `matveev_wei_2301_06500v1_thm_1_4_pair_form` and `matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff` from the two Pieri formulas

Derives two statements about the Macdonald coefficient from Macdonald's two Pieri formulas:

* `mwPairForm_of_pieri`: `matveev_wei_2301_06500v1_thm_1_4_pair_form` from Macdonald's vertical and
  horizontal Pieri formulas VI (6.24)(iv), (i). VI (4.9), VI (4.15) for `r = 1` and the norm
  formula VI (6.19) are proved in `MacOneRow.lean`, `MacEigen.lean` and `MacNormFormula.lean`.
* `mwFormula_of_pieri`: `matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff` from the two Pieri
  formulas and `MWPsiBlocks`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), Chapter
VI: (6.24)(i), (iv), pp. 340–341, (4.9), p. 323, (4.15), p. 324, (6.19), p. 339. The statements
derived are Theorem 1.4 of K. Matveev and Y. Wei, arXiv:2301.06500v1, in the forms of
`MWFormula.lean`.
-/

open YoungDiagram SymFun StanleyDiagram

noncomputable section

/-- Macdonald's vertical and horizontal Pieri formulas VI (6.24)(iv), (i) (`macdonald1995_vi_eq_6_24_iv_vertical_pieri`,
`macdonald1995_vi_eq_6_24_i_horizontal_pieri`) imply `matveev_wei_2301_06500v1_thm_1_4_pair_form`. -/
theorem mwPairForm_of_pieri (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri) : matveev_wei_2301_06500v1_thm_1_4_pair_form :=
  mwPairForm_of_pairForm hV hH macdonald1995_vi_eq_4_9_one_row_holds macdonald1995_vi_eq_4_15_d1_eigenvalue_holds
    MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds

/-- Macdonald's vertical and horizontal Pieri formulas (`macdonald1995_vi_eq_6_24_iv_vertical_pieri`, `macdonald1995_vi_eq_6_24_i_horizontal_pieri`)
and the value `MWPsiBlocks` of `ψ_Y` imply `matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff`. -/
theorem mwFormula_of_pieri (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri)
    (hψ : MWPsiBlocks) : matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff := by
  intro P hP Y μ ν lam hss hC hlam hnu
  rw [pair_form hV hH macdonald1995_vi_eq_4_9_one_row_holds macdonald1995_vi_eq_4_15_d1_eigenvalue_holds P hP Y hC μ ν lam hlam hnu,
    Y.mwProd_eq_pairProd hss hC μ lam hlam, hψ P hP Y ν hss hC hnu]

end
