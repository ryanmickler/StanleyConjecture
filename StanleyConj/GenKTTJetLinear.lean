import StanleyConj.GenKTTJetTransport
import StanleyConj.GenKTTJetCenter
import StanleyConj.WGAAssembly

/-!
# The linear part of a horizontal jet transport

Let `E` be a `JetTransport` from the jets at `q` to the jets at `p`, where both points are
horizontally fixed. In coordinates centered at the two points, its map of order two sends each
variable to a linear form modulo terms of degree at least two. There is no constant term, because
the map is compatible with truncation to order one, which is evaluation at the points. The linear
form has the horizontal weight of the variable.

These linear forms define a substitution that represents the differential of the transport on
functions. For the collision path this is the finite-jet form of the differential of the local
analytic flow in Section 3 of `notes/geometric_ktt/gktt_weights.md`. `GenKTTConeTransport` uses it
to identify the union tangent cones.
-/

namespace UnionCorr.KTT

open MvPolynomial StairTC StanleySmooth.Horn

variable {T : Triple} {p q : T.V → ℂ}

/-- Translation by a horizontally fixed point preserves horizontal degree.
Only coordinates of horizontal degree zero can acquire a nonzero constant. -/
private theorem transl_horizontal (hp : XFixedTriple p)
    {f : MvPolynomial T.V ℂ} {c : ℤ} (hf : f.IsWeightedHomogeneous T.horizontal c) :
    (Window.transl p f).IsWeightedHomogeneous T.horizontal c := by
  refine isWeightedHomogeneous_algHom (Window.transl p) (fun i => ?_) hf
  rw [transl_X']
  refine (isWeightedHomogeneous_X ℂ T.horizontal i).add ?_
  by_cases hi : T.horizontal i = 0
  · rw [hi]
    exact isWeightedHomogeneous_C _ _
  · rw [hp i hi, map_zero]
    exact isWeightedHomogeneous_zero _ _ _

/-- At horizontally fixed endpoints, each centered coordinate pulls back
modulo the square of the point ideal to a linear form of the same horizontal
weight. Truncation to order one forces the centered constant term to vanish. -/
private theorem JetTransport.linear_coordinate (E : JetTransport T p q)
    (hp : XFixedTriple p) (hq : XFixedTriple q) (i : T.V) :
    ∃ l : MvPolynomial T.V ℂ, l.IsHomogeneous 1 ∧
      l.IsWeightedHomogeneous T.horizontal (T.horizontal i) ∧
      jetCenter p 2 (E.pull 2 ((jetCenter q 2).symm (Ideal.Quotient.mk _ (X i)))) =
        Ideal.Quotient.mk _ l := by
  have hneg : XFixedTriple (-q) := fun j hj => by rw [Pi.neg_apply, hq j hj, neg_zero]
  obtain ⟨g, hg, he⟩ := E.horizontal 2
    (transl_horizontal hneg (isWeightedHomogeneous_X ℂ T.horizontal i))
  have hq0 : Ideal.Quotient.mk (WGA.ptIdeal q ^ 1) (Window.transl (-q) (X i)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, WGA.mem_ptIdeal]
    simp [transl_X']
  have h0 := E.truncate (show 1 ≤ 2 by decide) (Ideal.Quotient.mk _ (Window.transl (-q) (X i)))
  rw [← he, Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.factorₐ_apply_mk, hq0,
    map_zero, Ideal.Quotient.eq_zero_iff_mem, pow_one, WGA.mem_ptIdeal] at h0
  refine ⟨homogeneousComponent 1 (Window.transl p g), homogeneousComponent_isHomogeneous _ _,
    ?_, ?_⟩
  · have hw := transl_horizontal hp hg
    have hc := homogeneousComponent_comm T.horizontal (T.horizontal i) 1 (Window.transl p g)
    rw [hw.weightedHomogeneousComponent_same] at hc
    rw [hc]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  · rw [jetCenter_symm_mk, ← he, jetCenter_mk, Ideal.Quotient.eq]
    exact sub_homogeneousComponent_mem (mem_degGe_one ((constantCoeff_transl p g).trans h0))

/-- Let `E` be a jet transport from the jets at `q` to the jets at `p`, both horizontally fixed.
There is a substitution `L` of each chart variable by a linear form of the same horizontal weight,
such that `L` agrees with `E` on every polynomial in centered coordinates, modulo terms of degree at
least two. The polynomials are functions on the ambient chart. The equations of the union are not
used. -/
theorem JetTransport.exists_linear (E : JetTransport T p q)
    (hp : XFixedTriple p) (hq : XFixedTriple q) :
    ∃ L : MvPolynomial T.V ℂ →ₐ[ℂ] MvPolynomial T.V ℂ,
      (∀ i, (L (X i)).IsHomogeneous 1) ∧
      (∀ i, (L (X i)).IsWeightedHomogeneous T.horizontal (T.horizontal i)) ∧
      ∀ f, jetCenter p 2 (E.pull 2 ((jetCenter q 2).symm (Ideal.Quotient.mk _ f))) =
        Ideal.Quotient.mk _ (L f) := by
  choose l hl hw he using E.linear_coordinate hp hq
  refine ⟨aeval l, fun i => ?_, fun i => ?_, ?_⟩
  · rw [aeval_X]
    exact hl i
  · rw [aeval_X]
    exact hw i
  · exact algEquiv_mk_eq_aeval
      (((jetCenter q 2).symm.trans (E.pull 2)).trans (jetCenter p 2)) l he

end UnionCorr.KTT
