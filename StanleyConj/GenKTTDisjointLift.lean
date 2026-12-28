import StanleyConj.GenKTTDisjointPoint
import StanleyConj.GenKTTJoinInjective
import StanleyConj.GenKTTJoinJets

/-!
# Independent tangent directions at disjoint supports

Write `e(U)` for the dimension of the tangent space of the union correspondence of `U` at its
monomial point (`Triple.tangentDim`). Let `z` be the disjoint union of two children `A` and `B`
at ordinates one and zero. `JoinPoint.at_centres` proves that the tangent space at `z` has
dimension `e(A) + e(B)`. Joining tangent vectors over the dual numbers gives a linear map from
the product of the two child tangent spaces to this space. It is injective because the parent
velocity determines both child velocities. The opposite bound is `JoinPoint.finrank_le`.

The tangent dimension does not decrease when `z` moves to the monomial point along the path (2)
of `notes/geometric_ktt/horn_separation.md`. This gives the inequality (3), `e(T) ≥ e(A) + e(B)`.
`tangentLowerBound_holds` states it for any finite list of children with positive Schur
coefficients. `GenKTTGeometricBound.lean` proves it from geometric hypotheses, without Schur
coefficients.
-/

noncomputable section
namespace UnionCorr.KTT

open WGA MvPolynomial Module StanleySmooth StanleySmooth.Horn

variable {T A B : Triple} {x : A.V → ℂ} {y : B.V → ℂ} {z : T.V → ℂ}

/-- If a parent velocity of zero is related to child velocities `v` and `w`, then `v = 0` and `w
= 0`. -/
theorem JoinVelocity.input_zero {J : JoinPoint T A B x y z}
    {v : A.V → ℂ} {w : B.V → ℂ} (h : JoinVelocity J v w 0) : v = 0 ∧ w = 0 := by
  have hm := join_injective (v := comp1 v) (w := comp1 w) (x := comp1 x)
    (y := comp1 y) (z := comp1 z) J.hm J.mu h.mu
  have hn := join_injective (v := comp2 v) (w := comp2 w) (x := comp2 x)
    (y := comp2 y) (z := comp2 z) J.hn J.nu h.nu
  have hl := join_injective (v := comp3 v) (w := comp3 w) (x := comp3 x)
    (y := comp3 y) (z := comp3 z) J.hl J.lam h.lam
  exact ⟨Etale.triple_ext hm.1 hn.1 hl.1, Etale.triple_ext hm.2 hn.2 hl.2⟩

/-- Let `x` and `y` lie on the union correspondences of two children, where the output size of
each child is the sum of its input sizes, and let `z` be their disjoint union in the sense of
`JoinPoint`. Then `z` lies on the union correspondence of `T`. There is an injective linear map
from the product of the tangent spaces at `x` and `y` to the tangent space at `z`, and each pair
is related to its image by `JoinVelocity`. -/
theorem JoinPoint.injection_with_relation (J : JoinPoint T A B x y z)
    (ha : A.2.2.size = A.1.size + A.2.1.size)
    (hb : B.2.2.size = B.1.size + B.2.1.size)
    (hx : A.onUnionAt x) (hy : B.onUnionAt y) :
    T.onUnionAt z ∧
    ∃ f : (A.tangentAt x × B.tangentAt y) →ₗ[ℂ] T.tangentAt z, Function.Injective f ∧
      ∀ p, JoinVelocity J p.1.val p.2.val (f p).val := by
  refine ⟨(J.lift ha hb hx hy (Submodule.zero_mem _) (Submodule.zero_mem _)).1, ?_⟩
  have lift : ∀ v : A.tangentAt x, ∀ w : B.tangentAt y,
      ∃ u : T.tangentAt z, JoinVelocity J v.val w.val u.val := by
    intro v w
    obtain ⟨t,ht,hj⟩ := (J.lift ha hb hx hy v.property w.property).2
    exact ⟨⟨t,ht⟩,
      joined_jet_tangent (x := comp1 x) (y := comp1 y) (z := comp1 z)
        (v := comp1 v.val) (w := comp1 w.val) (u := comp1 t) J.hm hj.h₁,
      joined_jet_tangent (x := comp2 x) (y := comp2 y) (z := comp2 z)
        (v := comp2 v.val) (w := comp2 w.val) (u := comp2 t) J.hn hj.h₂,
      joined_jet_tangent (x := comp3 x) (y := comp3 y) (z := comp3 z)
        (v := comp3 v.val) (w := comp3 w.val) (u := comp3 t) J.hl hj.h₃⟩
  obtain ⟨f,hf⟩ := J.linearLift lift
  refine ⟨f, (injective_iff_map_eq_zero f).mpr ?_, hf⟩
  intro p hp
  have hh := hf p
  rw [hp] at hh
  obtain ⟨h₁,h₂⟩ := JoinVelocity.input_zero hh
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

/-- The statement of `JoinPoint.injection_with_relation` without the relation between a pair of
tangent vectors and its image. -/
theorem JoinPoint.injection (J : JoinPoint T A B x y z)
    (ha : A.2.2.size = A.1.size + A.2.1.size)
    (hb : B.2.2.size = B.1.size + B.2.1.size)
    (hx : A.onUnionAt x) (hy : B.onUnionAt y) :
    T.onUnionAt z ∧
    ∃ f : (A.tangentAt x × B.tangentAt y) →ₗ[ℂ] T.tangentAt z, Function.Injective f := by
  obtain ⟨hz,f,hf,-⟩ := J.injection_with_relation ha hb hx hy
  exact ⟨hz,f,hf⟩

set_option maxHeartbeats 450000 in
/-- Let `z` be the disjoint union of `A` at `(0, 1)` and `B` at the origin. Suppose that the
output size of each child is the sum of its input sizes and that both monomial points lie on
their union correspondences. Then `z` lies on the union correspondence of `T`, and the tangent
space at `z` has dimension `A.tangentDim + B.tangentDim`. The last assertion gives an injective
linear map to it from the product of the tangent spaces at the two monomial points. -/
theorem JoinPoint.at_centres (J : JoinPoint T A B A.displaced 0 z)
    (ha : A.2.2.size = A.1.size + A.2.1.size)
    (hb : B.2.2.size = B.1.size + B.2.1.size)
    (hx : A.onUnionAt 0) (hy : B.onUnionAt 0) :
    T.onUnionAt z ∧ finrank ℂ (T.tangentAt z) = A.tangentDim + B.tangentDim ∧
    ∃ f : (A.tangent × B.tangent) →ₗ[ℂ] T.tangentAt z, Function.Injective f := by
  obtain ⟨hxl,L,hL⟩ := Triple.translate_out hx
  obtain ⟨hz,f,hf⟩ := J.injection ha hb hxl hy
  let F : (A.tangent × B.tangent) →ₗ[ℂ] T.tangentAt z := f.comp (L.prodMap LinearMap.id)
  have hi : Function.Injective F := by
    intro p r he
    have ee : (L p.1, p.2) = (L r.1, r.2) := hf he
    exact Prod.ext (hL (Prod.mk.inj ee).1) (Prod.mk.inj ee).2
  refine ⟨hz, le_antisymm (J.finrank_le ha hb hz) ?_, F, hi⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod] at hd
  exact hd

/-- Proof of `DisjointTangentLift`. If `T` is the row union of two children with positive Schur
coefficients, the product of the tangent spaces at their monomial points embeds linearly in the
tangent space of the union correspondence of `T` at the point of (2) with `s = 1`. -/
theorem disjointTangentLift_holds : DisjointTangentLift := by
  intro T A B h ha hb
  obtain ⟨z,hz,J⟩ := h.centres
  obtain ⟨hu,_,hf⟩ := J.at_centres (lrCoeff_ne_zero_size ha.ne').symm
    (lrCoeff_ne_zero_size hb.ne').symm (Triple.onUnionAt_zero ha) (Triple.onUnionAt_zero hb)
  exact ⟨z,A.displaced,hz,A.displaced_back,J.mu,J.nu,J.lam,hu,hf⟩

/-- Proof of `TangentLowerBound`, the inequality (3) for a finite list. If `T` is the row union
of triples with positive Schur coefficients, then the sum of their tangent dimensions is at most
the tangent dimension of `T`. All tangent dimensions are taken at monomial points. -/
theorem tangentLowerBound_holds : TangentLowerBound := disjointTangentLift_holds.lower

end UnionCorr.KTT
