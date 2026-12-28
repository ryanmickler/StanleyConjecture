import StanleyConj.GenKTTDisjointLift

/-!
# The vertical collision path

Section 2 of `notes/geometric_ktt/horn_separation.md`, equation (2) and inequality (3). Let `z` be a
chart point fixed by horizontal scaling, that is, by scaling x. Scaling y by a nonzero number s
moves `z` in the chart. The nonzero coordinates of `z` have positive vertical weight, so the moving
point is polynomial in s and extends to s = 0. This is the collision path. It is at `z` for s = 1
and at the monomial point for s = 0. In (2) the point `z` consists of two factors with disjoint
supports.

We prove that the path stays on the reduced union if `z` lies on it, and that the union tangent
dimension is constant for s ≠ 0. At the point `z` of (2) the dimension is constant on the whole path
if and only if equality holds in (3).
-/

open Geo MvPolynomial Module Filter Topology
noncomputable section
namespace UnionCorr.KTT

open WGA StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flow Window.AidealAux

variable {T A B : Triple} {z : T.V → ℂ}

/-- The vertical weight of the chart coordinate `i`: its weight for scaling y, which is the
component of ε₂ in `wT`. -/
abbrev Triple.vertical (T : Triple) (i : T.V) := wT T.1 T.2.1 T.2.2 i .e2

/-- The collision path of a chart point `z`. At parameter `a` its `i`-th coordinate is
`a ^ n * z i`, where `n` is the vertical weight of `i`, replaced by zero if it is negative. We use
the path for `z` fixed by horizontal scaling. Then only coordinates of positive vertical weight can
be nonzero (`vertical_pos`). -/
def Triple.collision (T : Triple) (z : T.V → ℂ) (a : ℂ) (i : T.V) :=
  a ^ (T.vertical i).toNat * z i

/-- Nonzero entries of a horizontally fixed point have positive vertical degree. -/
theorem vertical_pos (hz : XFixedTriple z) (i : T.V) (hi : z i ≠ 0) :
    0 < T.vertical i := by
  have h : wT T.1 T.2.1 T.2.2 i .e1 = 0 := by_contra fun h => hi (hz i h)
  rcases i with i | i | i <;> exact chart_vertical_positive i h

/-- At parameter zero the collision path of a horizontally fixed point is at the monomial point. -/
theorem collision_zero (hz : XFixedTriple z) : T.collision z 0 = 0 := by
  funext i
  by_cases hi : z i = 0
  · simp [Triple.collision, hi]
  · simp [Triple.collision, vertical_pos hz i hi]

/-- At parameter one the collision path of `z` is at `z`. -/
theorem collision_one (T : Triple) (z : T.V → ℂ) : T.collision z 1 = z := by
  ext i
  simp [Triple.collision]

/-- At a nonzero parameter `a` the collision path of a horizontally fixed point `z` is at the image
of `z` under vertical scaling by `a`. -/
theorem collision_scale (hz : XFixedTriple z) (a : ℂˣ) :
    T.collision z a = scale (fun i => a ^ T.vertical i) z := by
  funext i
  by_cases hi : z i = 0
  · simp [Triple.collision, scale, hi]
  · have hw := Int.toNat_of_nonneg (vertical_pos hz i hi).le
    change (a : ℂ) ^ (T.vertical i).toNat * z i = ((a ^ T.vertical i : ℂˣ) : ℂ) * z i
    conv_rhs => rw [← hw, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Vertical scaling by a nonzero number maps `unionSet` into itself. The points of `unionSet` are
the triples of two ideals with disjoint supports and their intersection. -/
theorem Triple.vertical_mapsTo (T : Triple) (a : ℂˣ) :
    Set.MapsTo (scale (fun i => a ^ T.vertical i))
      (unionSet T.1 T.2.1 T.2.2) (unionSet T.1 T.2.1 T.2.2) := by
  intro p hp
  have he : scale (fun i => a ^ T.vertical i) p =
      torusAct (wT T.1 T.2.1 T.2.2) (Pi.mulSingle .e2 a) p := by
    funext i
    simp only [scale, Triple.vertical, torusAct, chiU_mulSingle]
  rw [he]
  exact LinCone.unionSet_torusAct _ hp

/-- At every nonzero parameter the union tangent space at the point of the collision path has the
same dimension as the union tangent space at `z`. -/
theorem collision_finrank (hz : XFixedTriple z) {a : ℂ} (ha : a ≠ 0) :
    finrank ℂ (T.tangentAt (T.collision z a)) = finrank ℂ (T.tangentAt z) := by
  let u := Units.mk0 a ha
  rw [show T.collision z a = _ from collision_scale hz u]
  refine le_antisymm ?_ (finrank_scale_le (T.vertical_mapsTo u) z)
  have h := finrank_scale_le (T.vertical_mapsTo u⁻¹) (scale (fun i => u ^ T.vertical i) z)
  have he : (fun i => u⁻¹ ^ T.vertical i) = (fun i => u ^ T.vertical i)⁻¹ := by
    ext i
    simp
  rw [he, scale_cancel] at h
  exact h

/-- If a horizontally fixed point `z` lies on the reduced union, then so does every point of its
collision path, including the monomial point. -/
theorem collision_mem (hz : XFixedTriple z) (hu : T.onUnionAt z) (a : ℂ) :
    T.onUnionAt (T.collision z a) := by
  intro f hf
  rw [aeval_eq_eval]
  have h (t : ℂ) (ht : t ≠ 0) : eval (T.collision z t) f = 0 := by
    let u := Units.mk0 t ht
    let c := fun i => u ^ T.vertical i
    have hh : aeval (substScale c) f ∈ unionIdeal T.1 T.2.1 T.2.2 := by
      rw [unionIdeal, mem_vanishingIdeal_iff]
      intro p hp
      rw [aeval_eq_eval, eval_scale, ← aeval_eq_eval]
      exact mem_vanishingIdeal_iff.mp hf _ (T.vertical_mapsTo u hp)
    have e := hu _ hh
    rw [aeval_eq_eval, eval_scale] at e
    rw [show T.collision z t = _ from collision_scale hz u]
    exact e
  by_cases ha : a ≠ 0
  · exact h a ha
  have hc : Continuous (T.collision z) := by
    apply continuous_pi
    intro i
    exact (continuous_id.pow _).mul continuous_const
  apply IsClosed.mem_of_tendsto (isClosed_eq (MvPolynomial.continuous_eval f) continuous_const)
    (show Tendsto (T.collision z) (𝓝[≠] a) (𝓝 (T.collision z a))
      from hc.continuousAt.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t (by simpa [not_ne_iff.mp ha] using ht)

/-- **Equality in (3) means constant tangent dimension along the path.** Let `A` and `B` have output
size equal to the sum of the input sizes, and let their monomial points lie on their unions. Let `z`
be the disjoint point with `A` moved up by one unit and `B` at the origin. The union tangent
dimension equals e(T) at every parameter of the collision path if and only if e(T) = e(A) + e(B).
Here e is `Triple.tangentDim`. -/
theorem JoinPoint.constant_rank_iff (J : JoinPoint T A B A.displaced 0 z)
    (hz : XFixedTriple z) (ha : A.2.2.size = A.1.size + A.2.1.size)
    (hb : B.2.2.size = B.1.size + B.2.1.size)
    (hx : A.onUnionAt 0) (hy : B.onUnionAt 0) :
    (∀ t : ℂ, finrank ℂ (T.tangentAt (T.collision z t)) = T.tangentDim) ↔
      T.tangentDim = A.tangentDim + B.tangentDim := by
  have hd := (J.at_centres ha hb hx hy).2.1
  constructor
  · intro h
    exact (h 1).symm.trans (by rw [collision_one, hd])
  intro h t
  by_cases ht : t = 0
  · rw [ht, collision_zero hz]
    rfl
  exact (collision_finrank hz ht).trans (hd.trans h.symm)

end UnionCorr.KTT
