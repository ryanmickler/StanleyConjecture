import StanleyConj.UnionHorizontal
import StanleyConj.UnionMacEquivariantCone
import StanleyConj.SchurLittlewoodRichardson

/-!
# The anti-diagonal specialization of the actual union cone

Source: `notes/skew_flag_lr/flag_pushforward.md`, §§1–4 (643222a).
The input to the geometric deduction is the localized version of (4).
Use the transported scheme ideal of `TangentCoordinates`, so the chart
Euler factor is removed before the anti-diagonal substitution. The last
step uses the existing tableau theorem, independently of the cyclic
or geometric construction of the endpoint identity.
-/

noncomputable section
namespace UnionCorr.Horizontal
open MvPolynomial Geo

/-- Substitute the anti-diagonal weights and forget the auxiliary cone degree. -/
def axis : MvPolynomial TBasis ℚ →ₐ[ℚ] ℚ :=
  aeval fun b => match b with
    | .e1 => 1
    | .e2 => -1
    | .deg => 0

/-- The union multidegree in a given product tangent space. -/
def restriction {μ ν lam : YoungDiagram} (A : TangentCoordinates μ ν lam) : ℚ :=
  axis (mdeg A.weight A.coneIdeal)

/-- Choose tangent coordinates pointwise. No incidence assumption is needed.
Only size-matched values are used in the endpoint comparison. -/
def cone (μ ν lam : YoungDiagram) : ℚ :=
  restriction (TangentCoordinates.nonempty μ ν lam).some

/-- The normalized geometric coefficient of §1 in the ambient tangent space. -/
def coefficient (μ ν lam : YoungDiagram) : ℚ := normalize cone μ ν lam

/-- For the actual tangent cone, the localized endpoint identity implies
the Schur product formula. No Jack comparison is used in this direction. -/
theorem coefficient_eq_lrCoeff_of_endpoint (h : Endpoint cone)
    (μ ν lam : YoungDiagram) (hs : lam.size = μ.size + ν.size) :
    coefficient μ ν lam = lrCoeff μ ν lam :=
  normalized_eq_lrCoeff_of_endpoint h μ ν lam hs

/-- The horizontal localization formula for the union cone, in tableau
coordinates. The last conversion uses `SchurFacts.lrCoeff_eq_card_tableaux`
(Stanley, EC2, Theorem A1.3.3 in the library's conventions). -/
theorem coefficient_eq_card_of_endpoint (h : Endpoint cone)
    (μ ν lam : YoungDiagram) (hs : lam.size = μ.size + ν.size) :
    coefficient μ ν lam = (Nat.card (SchurFacts.LRTableaux μ ν lam) : ℚ) := by
  rw [coefficient_eq_lrCoeff_of_endpoint h μ ν lam hs, SchurFacts.lrCoeff_eq_card_tableaux]

end UnionCorr.Horizontal
