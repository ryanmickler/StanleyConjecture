import StanleyConj.SmoothHornMove

/-!
# Tangent dimensions at a single support point

The termination argument in Section 3 of
`notes/geometric_ktt/horn_separation.md` needs a bound for the tangent
dimension of the union at a point supported at a single ordinate. Such a point
is a common vertical translate of a monomial triple. We prove that its tangent
dimension is at most that at the monomial triple. The differential of the
translation of `SmoothHornMove` is injective on the coordinates of the three
charts and maps tangent vectors of the union to tangent vectors of the union.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn

open MvPolynomial WGA Isospectral Module

variable {μ ν lam ρ : YoungDiagram} {P : Fin 2 → ℂ}

/-- On one chart, the linear part of the vertical translation by `-P` is a
left inverse of the linear part of the translation by `P`. -/
theorem Move.linear_neg (hP : P 0 = 0) (z : ChartVar ρ → ℂ) :
    Move.linear ρ (-P) (Move.linear ρ P z) = z := by
  funext i
  change (Move.basisChange ρ (-P) * tanMat ρ i.val.1 (Move.linear ρ P z) *
    Move.basisChange ρ (- -P)) i.val.2.1 i.val.2.2 = z i
  rw [Move.tanMat_linear hP, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Move.basisChange_mul_rev ρ hP, Matrix.one_mul, Matrix.mul_assoc,
    Move.basisChange_mul_rev ρ hP, Matrix.mul_one, tanMat_apply, dite_eq_left i.property]
  rfl

/-- The linear part of a common vertical translation is injective on the
coordinates of the three charts. -/
theorem Move.linearT_injective (hP : P 0 = 0) :
    Function.Injective (Move.linearT μ ν lam P) := by
  suffices Function.LeftInverse (Move.linearT μ ν lam (-P)) (Move.linearT μ ν lam P) from
    this.injective
  intro z
  funext i
  rcases i with i | i | i
  · exact congrFun (Move.linear_neg hP (comp1 z)) i
  · exact congrFun (Move.linear_neg hP (comp2 z)) i
  · exact congrFun (Move.linear_neg hP (comp3 z)) i

/-- If a common vertical translation takes z to the monomial triple, the
tangent dimension of the union at z is at most that at the monomial triple. -/
theorem finrank_move_le {z : TVar μ ν lam → ℂ}
    (hP : P 0 = 0) (he : Move.triple P z = 0) :
    finrank ℂ (tanAt (unionIdeal μ ν lam) z) ≤ finrank ℂ (tanAt (unionIdeal μ ν lam) 0) := by
  have ht : ∀ v ∈ tanAt (unionIdeal μ ν lam) z,
      Move.linearT μ ν lam P v ∈ tanAt (unionIdeal μ ν lam) 0 := by
    intro v hv
    apply mem_tanAt.mpr
    intro f hf
    rw [← Move.derivAt_pull z]
    exact mem_tanAt.mp hv _ (Move.pull_mem hP he hf)
  have inj : Function.Injective ((Move.linearT μ ν lam P).restrict ht) := by
    intro x y h
    exact Subtype.ext (Move.linearT_injective hP (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective inj

end UnionCorr.StanleySmooth.Horn
