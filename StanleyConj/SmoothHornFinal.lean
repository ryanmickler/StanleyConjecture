import StanleyConj.SmoothHornInduction
import StanleyConj.StanleySmoothFinal

/-!
# Statement (S) and Stanley's Conjecture 8.5

Import this module for the five results below. For a specific triple with
`hc : lrCoeff μ ν lam = 1`, use `Horn.smoothAtDim_of_one hc` to retain
the dimension `2 * lam.size`. Use `statementS_holds` for the universally
quantified statement with an existential dimension.

The proof of §4 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026)
uses Statement `F_K` at two points. First, `Horn.onUnion_of_one` places the
monomial triple on the reduced union correspondence. Next, once isotropy
gives smoothness, `StanleySmoothFinal` uses the product comparison to obtain
the Macdonald diagram. The Jack limit gives the hook product and both counts.

For the induction, start with `Horn.fixed_conclusion` in `SmoothHornInduction`.
The five results use the two published inputs of `UnionFKTheorem` and three
more in `SmoothHornSupport`, `SmoothHornSections` and `SmoothHornDilation`.
`SchurLittlewoodRichardson` proves the LR identities used in the induction.
-/

namespace UnionCorr.StanleySmooth

/-- Statement (S). For every triple of Littlewood–Richardson multiplicity
one, the union correspondence is smooth at its monomial point. The linear
tangent cone has dimension twice the number of boxes in the output. -/
theorem statementS_holds : StatementS := by
  intro μ ν lam hc
  exact ⟨2 * lam.size, Horn.smoothAtDim_of_one hc⟩

/-- At Schur multiplicity one the Macdonald coefficient is the
value of a Stanley diagram. This applies the smooth-point comparison to
the general smoothness theorem. -/
theorem macdonald_c1_diagram_value_exists_holds : macdonald_c1_diagram_value_exists :=
  macdonald_c1_diagram_value_exists_of_smoothness statementS_holds

/-- Both conclusions of R. P. Stanley, *Some combinatorial properties of
Jack symmetric functions* (1989), [Conjecture 8.5, (58), p. 111](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=36).
At Schur multiplicity one, the norm-cleared Jack pairing is a product
of one hook per box of the three diagrams. The number of upper hooks
and the number of lower hooks each equal the output size. This follows
from Statement (S) by the Macdonald comparison and the Jack limit. -/
theorem stanley1989_conj_8_5_c1_hook_product_holds : stanley1989_conj_8_5_c1_hook_product :=
  stanley1989_conj_8_5_c1_hook_product_of_smoothness statementS_holds

/-- A single diagram of weight zero gives both the norm-cleared Jack pairing and the Macdonald coefficient
at Schur multiplicity one. This is the common-diagram equivalence of
`MacStanleyC1` applied to the Macdonald product proved above. -/
theorem stanley_conj_8_5_macdonald_c1_common_diagram_exists_holds :
    stanley_conj_8_5_macdonald_c1_common_diagram_exists :=
  stanley_conj_8_5_macdonald_c1_common_diagram_exists_iff_macdonald_c1_diagram_value_exists.mpr
    macdonald_c1_diagram_value_exists_holds

/-- R. Mickler, *The Stanley Conjecture Revisited*, [arXiv:2401.01582v3,
Conjecture 1.5, p. 3](https://arxiv.org/pdf/2401.01582v3#page=3).
At multiplicity one a weight-zero diagram gives the Jack pairing.
We use the equivalence in `Conjectures` to switch the output hook states. -/
theorem mickler_2401_01582v3_conj_1_5_c1_diagram_exists_holds :
    mickler_2401_01582v3_conj_1_5_c1_diagram_exists :=
  stanley1989_conj_8_5_c1_hook_product_iff_mickler_2401_01582v3_conj_1_5_c1_diagram_exists.mp
    stanley1989_conj_8_5_c1_hook_product_holds

end UnionCorr.StanleySmooth
