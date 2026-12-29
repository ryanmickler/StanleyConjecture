import StanleyConj.DolegaComparison
import StanleyConj.DolegaEndpointsComparison
import StanleyConj.DolegaEndpointsSchur
import StanleyConj.UnionFKCharacterComparison

/-!
# Dołęga's Conjecture 1.2

This file completes the proof of Dołęga's conjecture that the Schur coefficients of Macdonald
cumulants are polynomials in q and t with nonnegative integer coefficients. The written proof is in
`notes/macdonald_cumulants/schur_positivity.md`.

The two statements about ordered covers in `StanleyConj.DolegaGeometric` are proved in
`StanleyConj.DolegaComparison` and in this file. The theorem has no remaining hypothesis. It uses
Haiman's Theorems 1 and 2, which the library admits.
-/

namespace Dolega
open SymFun

/-- The graded form of (4) holds for every embedding φ of ℚ(q,t) in ℂ. This is the second of the two
statements in `StanleyConj.DolegaGeometric`. -/
theorem Moving.endpointGradings_holds (φ : QQt →+* ℂ) :
    Moving.EndpointGradings φ :=
  Moving.endpointGradings_of_schurGenerators φ Moving.schurGenerators_holds

/-- Dołęga, *Macdonald cumulants, G-inversion polynomials and G-parking functions*,
arXiv:1707.02656v2, Conjecture 1.2, p. 4, https://arxiv.org/pdf/1707.02656v2#page=4. Every Schur
coefficient of the normalized Macdonald cumulant of one or more partitions is a polynomial in q and
t with nonnegative integer coefficients.

The proof is the geometric one in `notes/macdonald_cumulants/schur_positivity.md`. It uses Haiman's
Theorems 1 and 2 in *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
arXiv:math/0010246v2, in the forms `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`, which the library admits. -/
theorem dolega_1707_02656v2_conj_1_2_macdonald_positivity_holds :
    dolega_1707_02656v2_conj_1_2_macdonald_positivity := by
  obtain ⟨φ⟩ := UnionCorr.nonempty_complexMacdonaldEmbedding
  exact dolega_1707_02656v2_conj_1_2_macdonald_positivity_of_endpoint_gradings
    (Moving.endpointGradings_holds φ)

end Dolega
