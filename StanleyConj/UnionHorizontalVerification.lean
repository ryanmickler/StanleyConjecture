import StanleyConj.UnionHorizontalFlags
import StanleyConj.StanleySumDegeneration
import StanleyConj.UnionJackTheorem

/-!
# Checking the horizontal endpoint identity against the existing union theorem

Source: `notes/skew_flag_lr/flag_pushforward.md` (643222a), §§1–4.
This module verifies the localized comparison on all actual union cones
by a second route, using the library union theorem and specialization.
It is not a construction of refined intersection products in Chow groups.
The separate implication `coefficient_eq_lrCoeff_of_endpoint` requires
neither this verification nor the Jack theorem.

The verification inherits the two cited Haiman inputs of `UnionCorr.unionJack`
(see `UnionJackTheorem.lean`). The tangent chart factor is cancelled before
evaluating the remaining polynomial at one.
-/

noncomputable section
namespace UnionCorr.Horizontal
open MvPolynomial Geo SymFun

/-- Keep the first plane weight as a polynomial variable until the chart
Euler class has been cancelled. -/
def line : MvPolynomial TBasis ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval fun b => match b with
    | .e1 => Polynomial.X
    | .e2 => -1
    | .deg => 0

/-- The lift represents the chart substitution used by the union theorem. -/
theorem line_map (p : MvPolynomial TBasis ℚ) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (line p) = evalJack p := by
  let f := IsScalarTower.toAlgHom ℚ (Polynomial ℚ) (RatFunc ℚ)
  have he : f.comp line = evalJack := by
    ext i
    cases i <;> simp [line, evalJack, f, jackAlpha]
  exact DFunLike.congr_fun he p

/-- The value of the polynomial lift at one is the anti-diagonal restriction. -/
theorem line_one (p : MvPolynomial TBasis ℚ) : (line p).eval 1 = axis p := by
  have he : (Polynomial.aeval (1 : ℚ)).comp line = axis := by
    ext i
    cases i <;> simp [line, axis]
  simpa using DFunLike.congr_fun he p

/-- Coordinate independence already holds over the polynomial ring.
Only the nonvanishing of the generic ambient factor is required. -/
theorem line_restriction {μ ν lam : YoungDiagram} (A : TangentCoordinates μ ν lam)
    (hs : lam.size = μ.size + ν.size) :
    evalJack (mdeg A.weight A.coneIdeal) = corrRestr μ ν lam := by
  rw [corrRestr, ite_eq_left hs, A.classTC_eq, map_mul, mul_comm,
    mul_div_cancel_right₀ _ (tangentSpaceNonzero μ ν lam hs)]

/-- The chosen tangent coordinates have no effect on the answer. -/
theorem restriction_eq_cone {μ ν lam : YoungDiagram} (A : TangentCoordinates μ ν lam)
    (hs : lam.size = μ.size + ν.size) : restriction A = cone μ ν lam := by
  unfold cone restriction
  rw [← line_one, ← line_one]
  apply congrArg (Polynomial.eval 1)
  apply RatFunc.algebraMap_injective ℚ
  rw [line_map, line_map, line_restriction A hs, line_restriction _ hs]

/-- The signed polynomial lift represents the integral Jack pairing for
any Jack family. This deduction isolates the use of `UnionJack`. -/
theorem line_signed {μ ν lam : YoungDiagram} (A : TangentCoordinates μ ν lam)
    (hs : lam.size = μ.size + ν.size) (h : UnionJack)
    {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ)
      ((-1)^lam.size * line (mdeg A.weight A.coneIdeal)) = jackPair jackAlpha P μ ν lam := by
  rw [map_mul, map_pow, map_neg, map_one, line_map, line_restriction A hs,
    corrRestr, ite_eq_left hs, h P hP μ ν lam hs,
    mul_div_cancel_right₀ _ (tangentSpaceNonzero μ ν lam hs), ← mul_assoc, ← pow_two,
    ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- Verify the localized comparison by the already formalized union identity
and the specialization of integral Jack functions. This supplies a check
independent of the proposed geometric proof of the endpoint comparison. -/
theorem endpoint_of_unionJack (h : UnionJack) (hj : StanleySum.JackAtOne) :
    Endpoint cone := by
  obtain ⟨P,hP,_⟩ := macdonald1995_vi_sec_10_jack_exists_unique
  apply endpoint_of_hall
  intro μ ν lam hs
  let A := (TangentCoordinates.nonempty μ ν lam).some
  have hv := hj P hP μ ν lam _ (line_signed A hs h hP)
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    line_one] at hv
  rw [← lrCoeff_eq_hallForm, normalize, div_eq_iff (mul_ne_zero (mul_ne_zero
    (hooks_ne μ) (hooks_ne ν)) (hooks_ne lam))]
  exact hv

/-- The horizontal endpoint comparison for the actual union restriction.
The proof here passes through `unionJack`, with its two Haiman inputs. -/
theorem endpoint : Endpoint cone :=
  endpoint_of_unionJack unionJack StanleySum.jackAtOne_holds

/-- For matching sizes the normalized union multidegree equals the Schur
coefficient. The endpoint verification uses the existing union theorem. -/
theorem coefficient_eq_lrCoeff (μ ν lam : YoungDiagram)
    (hs : lam.size = μ.size + ν.size) : coefficient μ ν lam = lrCoeff μ ν lam :=
  coefficient_eq_lrCoeff_of_endpoint endpoint μ ν lam hs

/-- In any tangent presentation, evaluation of the actual union cone at
(1,-1,0) is the signed hook product times the number of LR tableaux.
This uses the coordinate-flag reflection and the verified endpoint identity. -/
theorem restriction_eq_card {μ ν lam : YoungDiagram} (A : TangentCoordinates μ ν lam)
    (hs : lam.size = μ.size + ν.size) :
    restriction A = (-1)^lam.size * (Nat.card (SchurFacts.LRTableaux μ ν lam) : ℚ) *
      (hooks μ * hooks ν * hooks lam) := by
  have h := coefficient_eq_card_of_endpoint endpoint μ ν lam hs
  rw [coefficient, normalize, div_eq_iff (mul_ne_zero (mul_ne_zero
    (hooks_ne μ) (hooks_ne ν)) (hooks_ne lam))] at h
  rw [restriction_eq_cone A hs, mul_assoc, ← h, ← mul_assoc, ← pow_two,
    ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- The signed coordinate-flag formula for the union multidegree, for
arbitrary determinant padding. Here the endpoint input is supplied by
the existing union comparison via Jack specialization. -/
theorem coefficient_eq_flag_sum {μ lam : YoungDiagram} {l : ℕ}
    (ν : YoungDiagram) (hs : lam.size = μ.size + ν.size) (h : μ ≤ lam) (hl : ν.length ≤ l) :
    coefficient μ ν lam = ∑ σ : Equiv.Perm (Fin l), ((Equiv.Perm.sign σ : ℤ) : ℚ) *
      flagCount μ lam (fun j => (ν.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + j) :=
  coefficient_eq_flag_sum_of_endpoint endpoint ν hs h hl

end UnionCorr.Horizontal
