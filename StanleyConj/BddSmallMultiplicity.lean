import StanleyConj.BddNonneg
import StanleyConj.SmoothHornFinal
import StanleyConj.UnionFKOffUnion

/-!
# Ben Dali–D'Adderio nonnegativity at Schur multiplicity zero or one

The union correspondence detects the vanishing of the Macdonald pairing when
the Schur coefficient is zero. At multiplicity one, Statement (S) gives a
Stanley diagram and each normalized hook has nonnegative integral coefficients.
Both deductions apply to arbitrary inputs and use the geometric results of
`SmoothHornSupport`, `UnionFKOffUnion` and `SmoothHornFinal`.
-/

open SymFun

namespace UnionCorr.StanleySmooth

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- A zero Schur coefficient forces a zero integral Macdonald pairing. In matching
degree this follows from Horn positivity on the union and vanishing off it.
Homogeneity treats every other degree. -/
theorem macPair_eq_zero_of_lrCoeff_eq_zero (hP : IsMacdonaldP macQ macT P)
    (hc : lrCoeff μ ν lam = 0) : macPair macQ macT P μ ν lam = 0 := by
  by_cases hs : lam.size = μ.size + ν.size
  · apply offUnionVanish P hP μ ν lam hs
    intro hon
    exact (Horn.positive_of_onUnion hs hon).ne' hc
  · exact macPair_eq_zero_of_size_ne hP (Ne.symm hs)

/-- Ben Dali–D'Adderio, *Macdonald characters from a new formula for Macdonald
polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=19),
Conjecture 3, p. 19, for triples of Schur multiplicity zero or one.
The multiplicity-one case uses the Macdonald diagram obtained from Statement (S). -/
theorem bddNonneg_of_lrCoeff_zero_or_one (hP : IsMacdonaldP macQ macT P)
    (hc : lrCoeff μ ν lam = 0 ∨ lrCoeff μ ν lam = 1) :
    BddNonneg (bddPair macQ macT P μ ν lam) := by
  rcases hc with h | h
  · rw [bddPair_eq_macPair_div, macPair_eq_zero_of_lrCoeff_eq_zero hP h, zero_div]
    exact BddNonneg.zero
  · obtain ⟨D, hD⟩ := macdonald_c1_diagram_value_exists_holds P hP μ ν lam h
    exact bddNonneg_of_macPair_eq_value hD

end UnionCorr.StanleySmooth
