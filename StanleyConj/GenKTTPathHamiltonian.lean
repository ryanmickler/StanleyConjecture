import StanleyConj.GenKTTGeometricBound
import StanleyConj.GenKTTHomogeneousLift
import StanleyConj.GenKTTOrbitForm
import StanleyConj.GenKTTSymplecticJoin
import StanleyConj.GenKTTCollisionVelocity
import StanleyConj.GenKTTClock

/-!
# The polynomial Hamiltonian of the prescribed row splitting

Section 2 of `notes/geometric_ktt/horn_separation.md`, (2)–(3). Let `T` be the row union of `A` and
`B`, and write e for the union tangent dimension at the monomial point. Assume that
e(T) = e(A) + e(B) and that the moving child `A` has nonempty output. We construct one polynomial of
weight (1,0) in the reduced union ideal whose differential at every point of the collision path is
the contraction of the signed symplectic form with the velocity of the path. The signed form is the
sum of the trace forms of the two inputs minus that of the output.

This is an identity of covectors at the points of the path. `GenKTTPathField` and
`GenKTTSeparatingField` construct from it a polynomial field with the prescribed velocity.
`GenKTTJetEquiv` and `GenKTTJetTransport` exponentiate that field on finite jets and compare the
union ideals. An analytic flow on a neighborhood of the path is not constructed in Lean.
-/

noncomputable section
namespace UnionCorr.KTT

open WGA Module MvPolynomial StanleySmooth StanleySmooth.Horn

variable {T A B : Triple} {z : T.V → ℂ}

/-- At the disjoint point `z`, the contraction of the signed symplectic form with the velocity of
the collision path vanishes on the union tangent space. It involves only coordinates of horizontal
weight one and vertical weight at most zero. The hypotheses `ha` and `hb` say that the output size
of each child is the sum of its input sizes and that its monomial point lies on its union. -/
theorem JoinPoint.velocity_conormal (J : JoinPoint T A B A.displaced 0 z)
    (hz : XFixedTriple z) (ha : A.onUnionOfSize) (hb : B.onUnionOfSize) :
    VerticalConormal T z (T.form (T.collisionVelocity z)) := by
  have h := J.orthogonal_of_translation ha.1 hb.1 (A.onUnionAt_zero_iff.mpr ha.2)
    (B.onUnionAt_zero_iff.mpr hb.2) (J.collisionVelocity hz)
  exact ⟨h.2, velocity_form_support hz⟩

/-- `H` is a Hamiltonian for the collision path of `z`. It lies in the reduced union ideal of `T`,
it has horizontal weight one and vertical weight zero, and at every complex parameter `s` its
differential is the contraction of the signed symplectic form with the derivative of the path. -/
def PathHamiltonian (T : Triple) (z : T.V → ℂ) (H : MvPolynomial T.V ℂ) : Prop :=
  H ∈ unionIdeal T.1 T.2.1 T.2.2 ∧ H.IsWeightedHomogeneous T.w (Finsupp.single .e1 1) ∧
  ∀ s : ℂ, derivAt (T.collision z s) H = T.form (deriv (T.collision z) s)

/-- **Hamiltonian for the prescribed path.** Let `A` and `B` have matching sizes and monomial points
on their unions, and let the output of the moving child `A` be nonempty. If equality holds in (3),
then the collision path of the disjoint point `z` has a Hamiltonian. The identity of
`PathHamiltonian` holds at every complex parameter, including zero, on the whole ambient chart
space. -/
theorem JoinPoint.pathHamiltonian (J : JoinPoint T A B A.displaced 0 z)
    (hz : XFixedTriple z) (ha : A.onUnionOfSize) (hb : B.onUnionOfSize)
    (hp : 0 < A.2.2.size) (he : T.tangentDim = A.tangentDim + B.tangentDim) :
    ∃ H, PathHamiltonian T z H := by
  obtain ⟨hu,hd,-⟩ := J.at_centres ha.1 hb.1
    (A.onUnionAt_zero_iff.mpr ha.2) (B.onUnionAt_zero_iff.mpr hb.2)
  obtain ⟨u,wu,eu⟩ := J.exists_clock hz hp
  obtain ⟨H,hH,wH,dH⟩ := (J.velocity_conormal hz ha hb).lift hz hu
    (he.trans hd.symm) wu eu
  refine ⟨H,hH,wH,fun s => ?_⟩
  rw [(hasDerivAt_collision z s).deriv]
  exact derivAt_collision_of_hom hz wH dH s

/-- **The path (2) in the case of equality in (3).** Let `T` be the row union of `A` and `B`, which
have matching sizes and monomial points on their unions. Suppose that the output of `A` is nonempty
and that e(T) = e(A) + e(B). Then there are a horizontally fixed disjoint point `z` and a
Hamiltonian `H` for its collision path. Every point of the path lies on the union of `T` and has
union tangent dimension e(T), and the normalized output trace `T.clock A` has the value `s` at
parameter `s`. No Horn condition and no factorization of Littlewood–Richardson coefficients is
assumed. -/
theorem RowUnion.hamiltonian_collision (h : RowUnion T [A,B])
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize) (hp : 0 < A.2.2.size)
    (he : T.tangentDim = A.tangentDim + B.tangentDim) :
    ∃ (z : T.V → ℂ) (H : MvPolynomial T.V ℂ), XFixedTriple z ∧
      JoinPoint T A B A.displaced 0 z ∧ PathHamiltonian T z H ∧
      ∀ s : ℂ, T.onUnionAt (T.collision z s) ∧
        finrank ℂ (T.tangentAt (T.collision z s)) = T.tangentDim ∧
        eval (T.collision z s) (T.clock A) = s := by
  obtain ⟨z,hz,J⟩ := h.centres
  obtain ⟨H,hH⟩ := J.pathHamiltonian hz ha hb hp he
  have hx := A.onUnionAt_zero_iff.mpr ha.2
  have hy := B.onUnionAt_zero_iff.mpr hb.2
  exact ⟨z,H,hz,J,hH,fun s =>
    ⟨collision_mem hz (J.at_centres ha.1 hb.1 hx hy).1 s,
      (J.constant_rank_iff hz ha.1 hb.1 hx hy).mpr he s,
      J.eval_clock_collision hp s⟩⟩

end UnionCorr.KTT
