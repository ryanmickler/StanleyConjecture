import StanleyConj.DolegaChains
import StanleyConj.DolegaSeries

/-!
# The relative resolution from the bidegrees of a partition diagram

Fix one Schur label. Suppose that every bidegree gives a diagram of finite-dimensional complex
vector spaces on set partitions. This file takes the complex (5) of
`notes/macdonald_cumulants/schur_positivity.md` with its differential (6) in each bidegree and
packages it as a `Dolega.RelativeResolution`. The Hilbert series of the endpoints, exactness below
the last degree and the finite support of the last cokernel are hypotheses here. They are proved in
`StanleyConj.DolegaAssembly`.
-/

namespace Dolega.Chains
noncomputable section
open Module

variable {ι : Type} [Fintype ι] {f : Setoid ι → MvPolynomial (Fin 2) ℤ}
  (A : Bidegree → Complex.Diagram.{0, 0, 0} ℂ (Setoid ι))
  [∀ b π, FiniteDimensional ℂ ((A b).obj π)]
  (numerator : ∀ π, HasNumerator (Fintype.card ι - 1)
    (fun b => finrank ℂ ((A b).obj π)) (f π))
  (he : ∀ b, ExactBelow (Complex.d (A b)) (Fintype.card ι - 1))
  (hs : (Function.support fun b =>
    finrank ℂ (Complex.Cochain (A b) (Fintype.card ι - 1) ⧸
      boundaries (Complex.d (A b)) (Fintype.card ι - 1))).Finite)

/-- The partition cochains in each bidegree form a relative resolution. The endpoint numerators,
exactness and finite support are hypotheses on the diagram and its differential, and the dimension
formula is proved. -/
def relativeResolution : RelativeResolution f where
  m π b := finrank ℂ ((A b).obj π)
  numerator := numerator
  C k b := Complex.Cochain (A b) k
  finite k b := cochain_finite (A b) k
  dim k _ b := finrank_cochain (A b) k
  δ b := Complex.d (A b)
  exact := he
  support := hs

variable [Nonempty ι]

include numerator he hs in
/-- Under these three hypotheses the weighted sum of the endpoint numerators is divisible by the
power of q − 1 in §6. The coefficients of the quotient are the dimensions of the last cokernels. One
input, with no differential, is allowed. -/
theorem exists_quotient :
    ∃ p : MvPolynomial (Fin 2) ℕ,
      (∀ b, MvPolynomial.coeff b p =
        finrank ℂ (Complex.Cochain (A b) (Fintype.card ι - 1) ⧸
          boundaries (Complex.d (A b)) (Fintype.card ι - 1))) ∧
      ∑ π, weight (blocks π) • f π =
        (MvPolynomial.X (0 : Fin 2) - 1) ^ (Fintype.card ι - 1) *
          MvPolynomial.map (Nat.castRingHom ℤ) p :=
  (relativeResolution A numerator he hs).exists_quotient

end
end Dolega.Chains
