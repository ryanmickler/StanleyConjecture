import StanleyConj.MacVPieri
import StanleyConj.MacHPieri
import StanleyConj.MWPsiLimit

/-!
# The five hypotheses, proved

This file proves the five statements that the Matveev–Wei files (`MWFormula.lean`, `MWRule.lean`)
take as hypotheses: the vertical and the horizontal Pieri formulas for Macdonald functions, the
pair form `⟨J_μ J_ν, J_λ⟩_{q,t}` of the Matveev–Wei product formula, the value of the monomial
coefficient `ψ_Y`, and Matveev–Wei's Theorem 1.4 as printed.

* `macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds : macdonald1995_vi_eq_6_24_iv_vertical_pieri` (`MacVPieri.lean`), Macdonald VI (6.24)(iv), (6.13);
* `macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds : macdonald1995_vi_eq_6_24_i_horizontal_pieri`, Macdonald VI (6.24)(i);
* `matveev_wei_2301_06500v1_thm_1_4_pair_form_holds : matveev_wei_2301_06500v1_thm_1_4_pair_form`;
* `mwPsiBlocks_holds : MWPsiBlocks`;
* `matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff_holds : matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff`.

No hypothesis remains. The Lean files of the proofs:
`MacEvalOp.lean`, `MacCommute.lean`, `MacEigenAll.lean` (VI (4.15) for every `r`),
`MacNondeg.lean` (VI (6.8)), `MacSymmetry.lean`, `MacVPieri.lean` (VI (6.6), (6.7), (6.10),
(6.11), (6.13)), `MacDualPieri.lean`, `MacHPieri.lean` (VI (6.24)(i) from (iv)),
`MWOfPieri.lean`, `MWPsiLimit.lean`.

**Sources.**
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (4.9), (4.15),
  (6.13), (6.19), (6.24) (pp. 340–341).
* K. Matveev and Y. Wei, arXiv:2301.06500v1, Theorem 1.4.
* `stanley/hidden_structure_2/mw_rule.tex` (version of 5 December 2026), ours: Theorem 2.13
  (`thm:pair`), Lemma 13.1 (`lem:psi`) and Theorem 13.2 (`thm:mw`).
-/

open YoungDiagram SymFun StanleyDiagram

noncomputable section

/-
Proof (Macdonald, VI (6.24)(i), pp. 340--341). From (6.24)(iv) (`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`) by the
duality $\varpi$; the proof in TeX is in the comment above `macHorizontalPieri_of_vertical`
(`MacHPieri.lean`).
-/
/-- Proof of `macdonald1995_vi_eq_6_24_i_horizontal_pieri`, the horizontal Pieri formula
`P_μ g_r = Σ_λ φ_{λ/μ} P_λ` of Macdonald VI (6.24)(i), p. 340. As in the book, it follows from the
vertical Pieri formula (6.24)(iv) by the duality `ϖ` (`macHorizontalPieri_of_vertical`,
`MacHPieri.lean`). -/
theorem macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds : macdonald1995_vi_eq_6_24_i_horizontal_pieri :=
  macHorizontalPieri_of_vertical macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds

/-
Proof (`stanley/hidden_structure_2/mw_rule.tex`, Theorem `thm:pair`, proof at lines 1061--1068;
verbatim):

\begin{proof}[Proof of Theorem~\ref{thm:pair} from Theorem~\ref{thm:identity}]
Since $\YY$ has shape $\nu$ and content $\lambda-\mu$, we have
$\lambda-\mu\in\mathbb Z_{\ge0}^n$ and $|\lambda|=|\mu|+|\nu|$, and
$\ell(\mu)\le\ell(\lambda)\le n$. By
Lemma~\ref{lem:chains}(b) and Theorem~\ref{thm:identity},
$\gP{\mu}{\nu}{\lambda}=\Phi_{\nu,\lambda-\mu}(X(\mu))=R_{\YY}(X(\mu))$, and
Lemma~\ref{lem:Rvalue} gives the product.
\end{proof}

This is `pair_form` (`MWPairFormProof.lean`), whose hypotheses are now theorems: VI (6.24)(iv),
(i) above, VI (4.9) (`macdonald1995_vi_eq_4_9_one_row_holds`) and VI (4.15) for $r=1$ (`macdonald1995_vi_eq_4_15_d1_eigenvalue_holds`). The
statement `matveev_wei_2301_06500v1_thm_1_4_pair_form` is for the Macdonald coefficient $\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$, and
`mwPairForm_of_pairForm` passes from the expansion coefficient to the Macdonald coefficient with the norm formula
VI (6.19) (`MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`). This last step is not in
`mw_rule.tex`.
-/
/-- Proof of `matveev_wei_2301_06500v1_thm_1_4_pair_form` (`MWRule.lean`), the pair form
`⟨J_μ J_ν, J_λ⟩_{q,t} = c_μ c_ν c'_λ · psiBlocks macB · pairProd μ lam macB` of Matveev–Wei,
Theorem 1.4. The coefficient form is Theorem 2.13 (`thm:pair`) of `mw_rule.tex`, proved there from
Theorem 7.3 (`thm:identity`). In Lean it is `mwPairForm_of_pieri`, from the two Pieri formulas of
Macdonald VI (6.24), with VI (4.9), (4.15) and the norm formula VI (6.19). -/
theorem matveev_wei_2301_06500v1_thm_1_4_pair_form_holds : matveev_wei_2301_06500v1_thm_1_4_pair_form :=
  mwPairForm_of_pieri macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds

/-
Proof (ours; statement: `stanley/hidden_structure_2/mw_rule.tex`, Lemma `lem:psi`, line 1439).
The Lean proof is not the proof of the note (lines 1444--1510): it evaluates Theorem
`thm:identity` at the points $\beta_N=(0,-N,\dots,-(n-1)N)$ and sets $q^N$ to $0$. The proof in
TeX is in the comment above `mwPsiBlocks_of_pieri` (`MWPsiLimit.lean`).
-/
/-- Proof of `MWPsiBlocks` (`MWFormula.lean`): the coefficient `ψ_Y` of the monomial `x^Y` in `P_ν`
(`psiCoeff`) is `psiBlocks macB`. This is Lemma 13.1 (`lem:psi`) of `mw_rule.tex`. The Lean proof
is `mwPsiBlocks_of_pieri` (`MWPsiLimit.lean`), which differs from the proof in `mw_rule.tex`: it
evaluates Theorem 7.3 (`thm:identity`) at the points `β_N` and sets `q^N` to `0`. -/
theorem mwPsiBlocks_holds : MWPsiBlocks :=
  mwPsiBlocks_of_pieri macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds

/-
Proof (`stanley/hidden_structure_2/mw_rule.tex`, Theorem `thm:mw`, proof at lines 1528--1536;
verbatim):

\begin{proof}
Let $\YY$ be the multiset of the columns of $Y$. As in the proof of
Corollary~\ref{cor:pairT}, its columns are subsets of $[n]$ and it satisfies the column
condition. For fixed $j<k\le n$, Lemma~\ref{lem:cols}(c) gives $v_{jkw}=N_{kj}$ for every
$w$, and $u_{jkw}$ runs through $0,\dots,N_{jk}-1$. The two fractions are the value of
$G^{(u,v)}_{jk}$ at $X(\mu)$ (Definition~\ref{def:chains}). So by Lemma~\ref{lem:psi} the
right-hand side is $R_{\YY}(X(\mu))$ (Definition~\ref{def:R}). The statement follows from
Lemma~\ref{lem:Rvalue} and Corollary~\ref{cor:pairT}.
\end{proof}

In Lean: `pair_form` (Corollary `cor:pairT` with Lemma `lem:Rvalue`), `MWTab.mwProd_eq_pairProd`
(the count of $u_{jkw}$, $v_{jkw}$), and `mwPsiBlocks_holds` (Lemma `lem:psi`), composed in
`mwFormula_of_pieri`.
-/
/-- Proof of `matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff` (`MWFormula.lean`), Matveev–Wei,
arXiv:2301.06500v1, Theorem 1.4 as printed: the coefficient of `P_λ` in `P_μ P_ν` is
`ψ_Y · mwProd Y μ`. Their hypothesis "Kostka number `1`" is stated as "semistandard with the column
condition". This is Theorem 13.2 (`thm:mw`) of `mw_rule.tex`. In Lean it is `mwFormula_of_pieri`,
which composes `pair_form`, `MWTab.mwProd_eq_pairProd` and `mwPsiBlocks_holds`. -/
theorem matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff_holds : matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff :=
  mwFormula_of_pieri macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds mwPsiBlocks_holds

end
