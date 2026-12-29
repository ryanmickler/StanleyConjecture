import StanleyConj.DolegaMoving
import StanleyConj.DolegaMultiplicity
import StanleyConj.UnionFKHaimanCited

/-!
# Dołęga's Conjecture 1.2 from two statements about ordered covers

Dołęga, *Macdonald cumulants, G-inversion polynomials and G-parking functions*, arXiv:1707.02656v2,
Conjecture 1.2, p. 4, https://arxiv.org/pdf/1707.02656v2#page=4, says that the Schur coefficients of
normalized Macdonald cumulants are polynomials in q and t with nonnegative integer coefficients.
`notes/macdonald_cumulants/schur_positivity.md` proves it with the geometry of Haiman's isospectral
Hilbert schemes.

The theorem in this file deduces the conjecture, for every number of partitions, from two
statements.

* `Dolega.Moving.DisjointComparisonAll` describes the ordered covers when all shifts are different.
  It is proved in `StanleyConj.DolegaComparison`, which also states the theorem with the other
  hypothesis only.
* `Dolega.Moving.EndpointGradings` gives the bigraded characters of the endpoint algebras. It has a
  written proof in the note and no Lean proof yet.

Neither statement concerns the differential or the cohomology of the complex. The theorem also uses
two results of Haiman that the library admits, the flatness of the ordered covers and the characters
of the fibres at monomial ideals.

For Macdonald functions defined by the formula of Haglund, Haiman and Loehr, the Lean project
accompanying *Schur positivity of LLT and Macdonald cumulants*, Hexagon 2612.09825v1, contributed by
A. Hu, https://github.com/AxelHu/lean-formalizations, states a proof of the same positivity without
such hypotheses, by a different method.
-/

namespace Dolega
noncomputable section
open SymFun MacCongruence UnionCorr

/-- The first of the two statements about ordered covers. It is proved in
`StanleyConj.DolegaComparison`. The written proof is in §3 of
`notes/macdonald_cumulants/schur_positivity.md`.

Let the shifts be pairwise different. The statement says that the ordered cover for an allocation is
then the union of the components in which the labels of each block are divided among its inputs, for
every number of inputs and all shapes. Precisely, every prime of the cover contains the ideal of
such a component, and at every prime of a component the ideals of the cover and of the component are
equal in the local ring. The case of two blocks follows from Haiman's Lemma 3.3.1. -/
def Moving.DisjointComparisonAll : Prop :=
  ∀ (d : ℕ) (lam : Fin (d+1) → YoungDiagram), Moving.DisjointCharts lam

/-- The second of the two statements about ordered covers, and the remaining hypothesis of the main
theorem. It has a written proof in §3 of `notes/macdonald_cumulants/schur_positivity.md` and no Lean
proof yet.

For every tuple of shapes it asks for representations `A π` of the symmetric group on the labels,
graded by nonnegative bidegrees, whose trace at (q,t) is the trace on the fibre at the origin. For
every Schur label μ of the right size it asks for a representation V with that Schur character, and
for projections of the algebras (3) onto graded pieces, compatible with the refinement maps. The
Hilbert series of these pieces at π must have as numerator the multiplicities of V in `A π`. The
parameters are evaluated through one embedding φ of the field ℚ(q,t) in ℂ. -/
def Moving.EndpointGradings (φ : QQt →+* ℂ) : Prop :=
  ∀ (d : ℕ) (lam : Fin (d+1) → YoungDiagram) (h : Moving.DisjointCharts lam),
    ∃ A : Setoid (Fin (d+1)) → FibreGrading (Fin (∑ i, (lam i).size)),
      (∀ π, (A π).trace ![φ macQ, φ macT] = originTrace lam φ π) ∧
      ∀ μ : YoungDiagram, μ.size = ∑ i, (lam i).size →
        ∃ V, IsSchurCharacter μ V ∧
          HasPieces (Moving.orderedDiagram lam h) (fun π => (A π).numerator V)

/-- The two statements give the relative resolutions for all shapes. For a single input the ring of
shifts has no variables. -/
theorem Moving.gradedResolutions {φ : QQt →+* ℂ} (hd : Moving.DisjointComparisonAll)
    (hg : Moving.EndpointGradings φ) : GradedResolutions φ := by
  intro r hr
  cases r with
  | zero => exact False.elim (Nat.lt_irrefl _ hr)
  | succ d =>
    intro lam
    obtain ⟨A, hA, h⟩ := hg d lam (hd d lam)
    refine ⟨A, hA, fun μ hμ => ?_⟩
    obtain ⟨V, hV, hG⟩ := h μ hμ
    exact ⟨V, hV, Moving.relativeResolution lam (hd d lam) hG⟩

/-- The library's admitted form of Haiman, *Hilbert schemes, polygraphs, and the Macdonald
positivity conjecture*, arXiv:math/0010246v2, (55)–(56) and Theorem 2, pp. 22–23, gives
`HaimanLargeFibre`. The library inverts the horizontal parameter, and composing the embedding with
`invertQ` recovers the original convention. https://arxiv.org/pdf/math/0010246v2#page=22 -/
theorem haimanLargeFibre_of_cited (φ : QQt →+* ℂ) : HaimanLargeFibre φ := by
  intro P hP μ _
  rw [← dualPlane_invertQ]
  exact haiman2001_theorem_2_monomial_fibre (φ.comp invertQ) hP μ

/-- Dołęga, *Macdonald cumulants, G-inversion polynomials and G-parking functions*,
arXiv:1707.02656v2, Conjecture 1.2, p. 4, follows from `Moving.DisjointComparisonAll` and
`Moving.EndpointGradings` at one embedding of ℚ(q,t) in ℂ. The first is proved in
`StanleyConj.DolegaComparison`. The second has a written proof in
`notes/macdonald_cumulants/schur_positivity.md` and no Lean proof yet. The conclusion holds for
every positive number of partitions. https://arxiv.org/pdf/1707.02656v2#page=4 -/
theorem dolega_1707_02656v2_conj_1_2_macdonald_positivity_of_moving_charts
    {φ : QQt →+* ℂ} (hd : Moving.DisjointComparisonAll) (hg : Moving.EndpointGradings φ) :
    dolega_1707_02656v2_conj_1_2_macdonald_positivity :=
  dolega_1707_02656v2_conj_1_2_macdonald_positivity_of_graded φ
    (haimanLargeFibre_of_cited φ) (Moving.gradedResolutions hd hg)

end
end Dolega
