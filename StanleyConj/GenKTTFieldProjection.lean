import StanleyConj.GenKTTOrbitForm
import StanleyConj.GenKTTConormalWeight
import StanleyConj.GeoKTheory
import StanleyConj.WGAAssembly

/-!
# Projection of a polynomial field along the vertical collision

Section 2 of `notes/geometric_ktt/horn_separation.md`, equation (2) and the lemma after (3).
`GenKTTPathField` gives a polynomial field that preserves the union ideal and equals the velocity of
the collision path times a polynomial factor d. We project this field to weight −ε₂, so that
differentiation along it preserves horizontal weight and lowers vertical weight by one. The
projected field still preserves the union ideal. On the collision path it equals the velocity times
the constant d(0). `GenKTTSeparatingField` divides by this constant.
-/

open MvPolynomial Geo

noncomputable section
namespace UnionCorr.KTT

open WGA StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flow

variable {T : Triple} {H : T.V → MvPolynomial T.V ℂ} {z : T.V → ℂ}

/-- The part of weight −ε₂ of a polynomial field `H`. Its component at the coordinate `i` is the
part of `H i` of weight `T.w i - ε₂`. Differentiation along this field preserves horizontal weight
and lowers vertical weight by one. -/
def verticalFieldPart (T : Triple) (H : T.V → MvPolynomial T.V ℂ) (i : T.V) :=
  weightedHomogeneousComponent T.w (T.w i - Finsupp.single .e2 1) (H i)

/-- If `f` is homogeneous of weight `m`, then its derivative along the projected field is the part
of weight `m - ε₂` of its derivative along `H`. -/
theorem along_verticalFieldPart (H : T.V → MvPolynomial T.V ℂ)
    {m : TBasis →₀ ℤ} {f : MvPolynomial T.V ℂ} (hf : f.IsWeightedHomogeneous T.w m) :
    along (verticalFieldPart T H) f =
      weightedHomogeneousComponent T.w (m - Finsupp.single .e2 1) (along H f) := by
  rw [along, along, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (pderiv i f).IsWeightedHomogeneous T.w (m - T.w i) :=
    hf.pderiv (sub_add_cancel _ _)
  rw [mul_comm (pderiv i f) (H i), KTheory.component_mul_right T.w hi,
    show m - Finsupp.single .e2 (1 : ℤ) - (m - T.w i) = T.w i - Finsupp.single .e2 1 by abel,
    mul_comm]
  rfl

/-- If differentiation along `H` maps the reduced union ideal into itself, then so does
differentiation along the projected field. The union ideal is homogeneous for the horizontal and
vertical weights, so it suffices to differentiate homogeneous equations. -/
theorem verticalFieldPart_stable (hH : Stable H (unionIdeal T.1 T.2.1 T.2.2)) :
    Stable (verticalFieldPart T H) (unionIdeal T.1 T.2.1 T.2.2) := by
  classical
  have hI : IsHomogeneousIdeal T.w (unionIdeal T.1 T.2.1 T.2.2) :=
    LinCone.unionIdeal_homogeneous _ _ _
  intro f hf
  have hs := weightedHomogeneousComponent_finsupp (w := T.w) f
  rw [← finsum_weightedHomogeneousComponent T.w f, finsum_eq_sum _ hs]
  have hsum : along (verticalFieldPart T H)
        (∑ m ∈ hs.toFinset, weightedHomogeneousComponent T.w m f) =
      ∑ m ∈ hs.toFinset, along (verticalFieldPart T H) (weightedHomogeneousComponent T.w m f) := by
    simp only [along, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum]
  apply Submodule.sum_mem
  intro m _
  rw [along_verticalFieldPart H (weightedHomogeneousComponent_isWeightedHomogeneous m f)]
  exact hI _ (hH _ (hI _ hf m)) _

/-- Give the single parameter of the collision line weight `ε₂`. -/
private def parameterWeight (_ : Unit) : TBasis →₀ ℤ := Finsupp.single .e2 1

/-- The polynomial in the collision parameter giving coordinate `i`. -/
private def collisionCoordinate (z : T.V → ℂ) (i : T.V) : MvPolynomial Unit ℂ :=
  C (z i) * X () ^ (T.vertical i).toNat

/-- Substitution of the collision curve preserves weights. Every nonzero
coordinate at the fixed point has positive, purely vertical weight. -/
private theorem collisionCoordinate_homogeneous (hz : XFixedTriple z) (i : T.V) :
    (collisionCoordinate z i).IsWeightedHomogeneous parameterWeight (T.w i) := by
  by_cases hi : z i = 0
  · rw [collisionCoordinate, hi, map_zero, zero_mul]
    exact isWeightedHomogeneous_zero _ _ _
  have hx : T.w i .e1 = 0 := by_contra fun h => hi (hz i h)
  have he : (T.vertical i).toNat • parameterWeight () = T.w i := by
    ext b
    cases b with
    | e1 => simp [parameterWeight, hx]
    | e2 =>
      rw [Finsupp.smul_apply, parameterWeight, Finsupp.single_eq_same, nsmul_eq_mul,
        mul_one, Int.toNat_of_nonneg (vertical_pos hz i hi).le]
    | deg => simp [parameterWeight, Triple.w, wT_deg]
  rw [← he]
  exact ((isWeightedHomogeneous_X ℂ parameterWeight ()).pow _).C_mul _

/-- Evaluation after substitution is evaluation at the corresponding point
of the collision, including parameter zero. -/
private theorem eval_collision_subst (z : T.V → ℂ) (f : MvPolynomial T.V ℂ) (a : Unit → ℂ) :
    eval a (aeval (collisionCoordinate z) f) = eval (T.collision z (a ())) f := by
  rw [eval_aeval_eq]
  have h : (fun i => eval a (collisionCoordinate z i)) = T.collision z (a ()) := by
    funext i
    simp [collisionCoordinate, Triple.collision, mul_comm]
  rw [h]

/-- The derivative in the parameter of the coordinate polynomial evaluates
to the corresponding entry of the collision velocity. -/
private theorem eval_collision_pderiv (z : T.V → ℂ) (i : T.V) (a : Unit → ℂ) :
    eval a (pderiv () (collisionCoordinate z i)) = velocityAt z (a ()) i := by
  simp [collisionCoordinate, velocityAt, mul_comm]

/-- The weight-zero component of a scalar polynomial restricts to its
constant term on the collision curve of a horizontally fixed point. -/
private theorem eval_zero_component_collision (hz : XFixedTriple z)
    (d : MvPolynomial T.V ℂ) (s : ℂ) :
    eval (T.collision z s) (weightedHomogeneousComponent T.w 0 d) = eval 0 d := by
  have hs : XFixedTriple (T.collision z s) := by
    intro i hi
    rw [Triple.collision, hz i hi, mul_zero]
  rw [eval_eq_zero_point hs (weightedHomogeneousComponent_isWeightedHomogeneous 0 d)
    (Or.inr le_rfl)]
  simp [eval_zero, constantCoeff_eq, coeff_weightedHomogeneousComponent]

/-- Let `z` be horizontally fixed. Suppose that at every parameter `s` of the collision path the
value of `H` is the velocity times the value of a polynomial `d`. Then at every parameter the value
of the projected field is the velocity times the constant d(0). The parameter can be zero, and d(0)
can be zero. The field `H` need not preserve the union ideal. -/
theorem eval_verticalFieldPart_collision (hz : XFixedTriple z) {d : MvPolynomial T.V ℂ}
    (he : ∀ s : ℂ, eval (T.collision z s) ∘ H =
      eval (T.collision z s) d • velocityAt z s) (s : ℂ) :
    eval (T.collision z s) ∘ verticalFieldPart T H = eval 0 d • velocityAt z s := by
  let Φ : MvPolynomial T.V ℂ →ₐ[ℂ] MvPolynomial Unit ℂ := aeval (collisionCoordinate z)
  have hcomp (f : MvPolynomial T.V ℂ) (m : TBasis →₀ ℤ) :
      weightedHomogeneousComponent parameterWeight m (Φ f) =
        Φ (weightedHomogeneousComponent T.w m f) :=
    KTheory.component_map T.w parameterWeight Φ.toLinearMap
      (fun _ _ hf => isWeightedHomogeneous_aeval hf _ (collisionCoordinate_homogeneous hz)) f m
  funext i
  have hp : Φ (H i) = Φ d * pderiv () (collisionCoordinate z i) := by
    apply MvPolynomial.funext
    intro a
    unfold Φ
    rw [map_mul, eval_collision_subst, eval_collision_subst, eval_collision_pderiv]
    exact congrFun (he (a ())) i
  have hv : (pderiv () (collisionCoordinate z i)).IsWeightedHomogeneous parameterWeight
      (T.w i - Finsupp.single .e2 1) :=
    (collisionCoordinate_homogeneous hz i).pderiv (sub_add_cancel _ _)
  have hproj : Φ (verticalFieldPart T H i) =
      Φ (weightedHomogeneousComponent T.w 0 d) * pderiv () (collisionCoordinate z i) := by
    rw [verticalFieldPart, ← hcomp, hp, KTheory.component_mul_right parameterWeight hv,
      sub_self, hcomp]
  have h := congrArg (eval (fun _ : Unit => s)) hproj
  unfold Φ at h
  rw [map_mul, eval_collision_subst, eval_collision_subst, eval_collision_pderiv,
    eval_zero_component_collision hz] at h
  exact h

end UnionCorr.KTT

end
