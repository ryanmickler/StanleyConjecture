import StanleyConj.GenKTTDisjointGraph
import StanleyConj.GenKTTConeTransport

/-!
# The scheme cone at a separated union point

`JoinPoint.disjointCone` identifies the scheme tangent cone of the union correspondence at a
disjoint point `z` with the product of the scheme tangent cones of the two children. The
isomorphism is the differential of joining and its inverse is the differential of splitting, both
from `GenKTTDisjointGraph.lean`. This is the disjoint-support step in §2 of
`notes/geometric_ktt/horn_separation.md`, applied to scheme tangent cones. The cone of the first
child is taken at its displaced point, at ordinate one. `GenKTTMoveCone.lean` identifies it with
the cone at the monomial point.
-/

noncomputable section
namespace UnionCorr.KTT
open MvPolynomial StairTC

variable {T A B : Triple} {z : T.V → ℂ}

/-- If all polynomials in `I` and in `J` have zero constant term, so do all polynomials in the
ideal of the product. -/
theorem prodIdeal_le_degGe_one {σ τ : Type} {I : Ideal (MvPolynomial σ ℂ)}
    {J : Ideal (MvPolynomial τ ℂ)} (hi : I ≤ degGe 1) (hj : J ≤ degGe 1) :
    prodIdeal I J ≤ degGe 1 := by
  rw [prodIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  constructor
  · intro f hf
    rw [Ideal.mem_comap]
    exact algHom_mem_degGe _ (fun i => by simp) (hi hf)
  · intro g hg
    rw [Ideal.mem_comap]
    exact algHom_mem_degGe _ (fun i => by simp) (hj hg)

/-- Suppose that both children satisfy `Triple.onUnionOfSize`. Then the ideal of the product of
the two children and the ideal of the parent, centered at the displaced point, the origin and
`z`, contain only polynomials with zero constant term. Equivalently, these points lie on the
three union correspondences. -/
theorem JoinPoint.centered (J : JoinPoint T A B A.displaced 0 z)
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize) :
    prodIdeal (A.centerIdeal A.displaced) (B.centerIdeal 0) ≤ degGe 1 ∧
      T.centerIdeal z ≤ degGe 1 := by
  have hx := A.onUnionAt_zero_iff.mpr ha.2
  have hy := B.onUnionAt_zero_iff.mpr hb.2
  have hz := (J.at_centres ha.1 hb.1 hx hy).1
  exact ⟨prodIdeal_le_degGe_one (map_transl_le_degGe_one _ _ (Triple.translate_out hx).1)
    (map_transl_le_degGe_one _ _ hy), map_transl_le_degGe_one _ _ hz⟩

/-- **Scheme cone product at disjoint supports.** There is a linear isomorphism from the
coordinate ring of the tangent cone of the parent at `z` to that of the product of the tangent
cones of `A` at its displaced point and of `B` at the origin. The rings are the quotients by the
full tangent cone ideals, which need not be radical. In the proof the isomorphism is induced by
the differential of joining, and its inverse by the differential of splitting. The hypotheses on
the children are size matching and membership of their monomial points in their union
correspondences. No Horn condition and no equality of tangent dimensions is assumed. -/
theorem JoinPoint.disjointCone (J : JoinPoint T A B A.displaced 0 z)
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize) :
    ∃ e : (MvPolynomial T.V ℂ ⧸ T.coneAt z) ≃ₐ[ℂ]
      (MvPolynomial (A.V ⊕ B.V) ℂ ⧸ prodIdeal (A.coneAt A.displaced) (B.coneAt 0)),
      IsLinearIso e := by
  obtain ⟨hi,hj⟩ := J.centered ha hb
  obtain ⟨d⟩ := (J.joinMap ha.1 hb.1).differential hi
  obtain ⟨e⟩ := (J.splitMap ha.1 hb.1).differential hj
  obtain ⟨L,hL⟩ := d.coneEquiv e hi hj (by intros; exact Iff.rfl)
  unfold Triple.coneAt tcAt
  rw [← tangentConeIdeal_prodIdeal]
  exact ⟨L,fun i => ⟨_,d.linear i,hL (X i)⟩⟩

end UnionCorr.KTT
