import StanleyConj.GenKTTCollisionVelocity
import StanleyConj.GenKTTConormalLeading
import StanleyConj.SmoothOneHook
import StanleyConj.WGAChartIso
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The differential of a homogeneous Hamiltonian on the collision curve

Section 2 of `notes/geometric_ktt/horn_separation.md`, proof of the lemma after (3). A Hamiltonian
for the path (2) is a function whose differential at each point of the path is the contraction of
the signed symplectic form with the velocity. The signed form is the sum of the trace forms of the
two inputs minus that of the output. For a polynomial of weight ε₁ we prove that this identity at
parameter one implies it at every parameter, including zero (`derivAt_collision_of_hom`).
`GenKTTPathHamiltonian` applies this to the union equation constructed in `GenKTTHomogeneousLift`.
We also determine which coordinates occur in the contraction with the velocity
(`velocity_form_support`).
-/

open MvPolynomial Module

noncomputable section
namespace UnionCorr.KTT

open WGA StanleySmooth StanleySmooth.Horn Window.AidealAux

variable {T : Triple} {z : T.V → ℂ}

/-- The velocity of the collision path at parameter `s`. Its `i`-th entry is
`n * s ^ (n - 1) * z i`, where `n` is the vertical weight of `i`, replaced by zero if it is
negative. If `n = 1` this is `z i`, also at `s = 0`. -/
def velocityAt (z : T.V → ℂ) (s : ℂ) (i : T.V) : ℂ :=
  ((T.vertical i).toNat : ℂ) * s ^ ((T.vertical i).toNat - 1) * z i

/-- The collision path has derivative `velocityAt z s` at every complex parameter `s`, including
zero. This holds for every chart point `z`. -/
theorem hasDerivAt_collision (z : T.V → ℂ) (s : ℂ) :
    HasDerivAt (T.collision z) (velocityAt z s) s := by
  apply hasDerivAt_pi.mpr
  exact fun i => (hasDerivAt_pow (T.vertical i).toNat s).mul_const (z i)

/-- For a horizontally fixed point `z`, the velocity at parameter one is `T.collisionVelocity z`,
the vertical weight times the coordinate. -/
theorem velocityAt_one (hz : XFixedTriple z) : velocityAt z 1 = T.collisionVelocity z := by
  funext i
  by_cases hi : z i = 0
  · simp [velocityAt, Triple.collisionVelocity, hi]
  · rw [velocityAt, Triple.collisionVelocity, one_pow, mul_one, ← Int.cast_natCast,
      Int.toNat_of_nonneg (vertical_pos hz i hi).le]

/-- Expand the first argument of the signed form in the coordinate basis. -/
private theorem sympL_sum (x y : T.V → ℂ) :
    sympL T.1 T.2.1 T.2.2 x y =
      ∑ j, x j * sympL T.1 T.2.1 T.2.2 (Pi.single j 1) y := by
  have hx : x = ∑ j, x j • (Pi.single j 1 : T.V → ℂ) := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using (Finset.univ_sum_single x).symm
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- If the signed symplectic form pairs two coordinate vectors to a nonzero number, then their
horizontal weights have sum one and their vertical weights have sum one. -/
private theorem weights_of_pairing {j i : T.V}
    (hne : sympL T.1 T.2.1 T.2.2 (Pi.single j 1) (Pi.single i 1) ≠ 0) :
    T.w j .e1 + T.w i .e1 = 1 ∧ T.vertical j + T.vertical i = 1 := by
  have hw (k : T.V) : (Pi.single k 1 : T.V → ℂ) ∈ wtPiece T.w (T.w k) :=
    fun l hl => Pi.single_eq_of_ne (fun h => hl (congrArg T.w h)) _
  have he : T.w j + T.w i = wt2 1 1 := by
    by_contra h
    exact hne (sympT_eq_zero_of_wt (hw j) (hw i) h)
  exact ⟨(DFunLike.congr_fun he .e1).trans (wt2_e1 1 1),
    (DFunLike.congr_fun he .e2).trans (wt2_e2 1 1)⟩

/-- Let `z` be horizontally fixed. If the coordinate `i` has a nonzero coefficient in the
contraction of the signed symplectic form with the velocity at parameter one, then `i` has
horizontal weight one and vertical weight at most zero. -/
theorem velocity_form_support (hz : XFixedTriple z) (i : T.V)
    (hne : sympL T.1 T.2.1 T.2.2 (T.collisionVelocity z) (Pi.single i 1) ≠ 0) :
    T.w i .e1 = 1 ∧ T.vertical i ≤ 0 := by
  rw [sympL_sum (T := T)] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hx, hy⟩ := weights_of_pairing (T := T) (right_ne_zero_of_mul hj)
  have hn : z j ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj)
  have hzj : T.w j .e1 = 0 := by_contra fun h => hn (hz j h)
  have hp := vertical_pos hz j hn
  omega

/-- The contrapositive of `velocity_form_support`. The contraction with the velocity at parameter
one vanishes on every coordinate vector whose horizontal weight is not one or whose vertical weight
is positive. -/
theorem velocity_form_zero (hz : XFixedTriple z) (i : T.V)
    (hi : T.w i .e1 ≠ 1 ∨ 0 < T.vertical i) :
    sympL T.1 T.2.1 T.2.2 (T.collisionVelocity z) (Pi.single i 1) = 0 := by
  by_contra h
  obtain ⟨hx, hy⟩ := velocity_form_support hz i h
  exact hi.elim (fun h => h hx) (fun h => h.not_ge hy)

/-- At a nonzero parameter `s`, the `i`-th coefficient of the contraction with the velocity is
`s ^ (-T.vertical i)` times the coefficient at parameter one. Indeed, a coordinate that pairs with
`i` has vertical weight `1 - T.vertical i`, and the exponent of `s` in its velocity is one less. -/
theorem velocity_form_scale (hz : XFixedTriple z) (s : ℂˣ) (i : T.V) :
    sympL T.1 T.2.1 T.2.2 (velocityAt z s) (Pi.single i 1) =
      (↑(s ^ (-T.vertical i)) : ℂ) *
        sympL T.1 T.2.1 T.2.2 (T.collisionVelocity z) (Pi.single i 1) := by
  rw [sympL_sum (T := T), sympL_sum (T := T), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : z j = 0
  · simp [velocityAt, Triple.collisionVelocity, hj]
  by_cases hji : sympL T.1 T.2.1 T.2.2 (Pi.single j 1) (Pi.single i 1) = 0
  · rw [hji, mul_zero, mul_zero, mul_zero]
  have hw := (weights_of_pairing (T := T) hji).2
  have hp := vertical_pos hz j hj
  have hpow : (s : ℂ) ^ ((T.vertical j).toNat - 1) = (↑(s ^ (-T.vertical i)) : ℂ) := by
    have hdeg : (((T.vertical j).toNat - 1 : ℕ) : ℤ) = -T.vertical i := by omega
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hdeg]
  rw [velocityAt, Triple.collisionVelocity, hpow, ← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
  ring

/-- On the punctured vertical orbit, the partial derivative of a polynomial
of weight `ε₁` transforms by the negative vertical weight of its variable. -/
private theorem pderiv_collision_unit (hz : XFixedTriple z) {f : MvPolynomial T.V ℂ}
    (hf : f.IsWeightedHomogeneous T.w (Finsupp.single .e1 (1 : ℤ))) (s : ℂˣ) (i : T.V) :
    eval (T.collision z s) (pderiv i f) =
      (↑(s ^ (-T.vertical i)) : ℂ) * eval z (pderiv i f) := by
  have hh : (pderiv i f).IsWeightedHomogeneous T.w
      (Finsupp.single .e1 (1 : ℤ) - T.w i) := hf.pderiv (sub_add_cancel _ _)
  have hc : T.collision z s = torusAct T.w (Pi.mulSingle .e2 s) z := by
    rw [collision_scale hz]
    funext j
    simp only [Flow.scale, torusAct, chiU_mulSingle]
  rw [hc, ChartNum.eval_torusAct_of_hom _ _ _ hh, chiU_mulSingle, Finsupp.sub_apply,
    Finsupp.single_eq_of_ne (by decide : TBasis.e2 ≠ .e1), zero_sub]

/-- **The Hamiltonian identity on the whole path.** Let `z` be horizontally fixed and let `f` be a
polynomial of weight ε₁. Suppose that the differential of `f` at `z` is the contraction of the
signed symplectic form with the velocity at parameter one. Then the same identity holds at every
complex parameter `s`. For `s ≠ 0` the coefficients of both sides at each coordinate scale by the
same power of `s`. The case `s = 0` follows because both sides are continuous in `s`. -/
theorem derivAt_collision_of_hom (hz : XFixedTriple z) {f : MvPolynomial T.V ℂ}
    (hf : f.IsWeightedHomogeneous T.w (Finsupp.single .e1 (1 : ℤ)))
    (he : derivAt z f = sympL T.1 T.2.1 T.2.2 (T.collisionVelocity z)) (s : ℂ) :
    derivAt (T.collision z s) f = sympL T.1 T.2.1 T.2.2 (velocityAt z s) := by
  have hc : Continuous (T.collision z) :=
    continuous_iff_continuousAt.mpr fun a => (hasDerivAt_collision z a).continuousAt
  have hv : Continuous (velocityAt z) := by
    apply continuous_pi
    intro j
    exact (continuous_const.mul (continuous_id.pow _)).mul continuous_const
  apply (Pi.basisFun ℂ T.V).ext
  intro i
  rw [Pi.basisFun_apply, derivAt_axis]
  have hΩ : Continuous (fun a => sympL T.1 T.2.1 T.2.2 (velocityAt z a) (Pi.single i 1)) :=
    ((sympL T.1 T.2.1 T.2.2).flip (Pi.single i 1)).continuous_of_finiteDimensional.comp hv
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ))
    ((MvPolynomial.continuous_eval (pderiv i f)).comp hc) hΩ ?_) s
  intro a ha
  let u := Units.mk0 a (show a ≠ 0 from ha)
  change eval (T.collision z (u : ℂ)) (pderiv i f) =
    sympL T.1 T.2.1 T.2.2 (velocityAt z u) (Pi.single i 1)
  rw [pderiv_collision_unit hz hf, velocity_form_scale hz, ← he, derivAt_axis]

end UnionCorr.KTT

end
