import StanleyConj.GenKTTDisjointLift
import StanleyConj.GenKTTTranslationPairing

/-!
# The symplectic form at the disjoint point

The signed form of a triple is the sum of the trace forms of its two inputs minus that of its
output. At a disjoint point each of the three disjoint graphs is isotropic, so on related
velocities the signed form of the parent is the sum of the signed forms of the children
(`JoinVelocity.pairing`). At the point of (2) with `s = 1`, relating velocities identifies the
tangent space of the parent with the product of the tangent spaces of the children
(`JoinPoint.tangentEquiv`).

`JoinPoint.orthogonal_of_translation` concludes that the velocity which moves only the first
child is orthogonal to the whole tangent space of the parent. This is the orthogonality in §2 of
`notes/geometric_ktt/horn_separation.md` from which the Hamiltonian along (2) is constructed. The
parent may be singular at this point.
-/

noncomputable section
namespace UnionCorr.KTT

open WGA Module SmoothLag StanleySmooth StanleySmooth.Horn

variable {T A B : Triple} {x : A.V → ℂ} {y : B.V → ℂ} {z : T.V → ℂ}

/-- The signed symplectic form of `T` on vectors in the chart coordinates, the sum of the trace
forms of the two input diagrams minus the trace form of the output. -/
abbrev Triple.form (T : Triple) := sympL T.1 T.2.1 T.2.2

/-- Let `(v, w, u)` and `(v', w', u')` be triples of related velocities at a disjoint point. The
signed form of `T` on `u` and `u'` is the sum of the signed form of `A` on `v` and `v'` and the
signed form of `B` on `w` and `w'`. The points `x` and `y` need not be smooth points of the union
correspondences of `A` and `B`, or lie on them. -/
theorem JoinVelocity.pairing {J : JoinPoint T A B x y z}
    {v v' : A.V → ℂ} {w w' : B.V → ℂ} {u u' : T.V → ℂ}
    (h : JoinVelocity J v w u) (h' : JoinVelocity J v' w' u') :
    T.form u u' = A.form v v' + B.form w w' := by
  have hm := sympT_eq_zero_of_mem_unionSet J.hm J.mu h.mu h'.mu
  have hn := sympT_eq_zero_of_mem_unionSet J.hn J.nu h.nu h'.nu
  have hl := sympT_eq_zero_of_mem_unionSet J.hl J.lam h.lam h'.lam
  change symp A.1 (comp1 v) (comp1 v') + symp B.1 (comp1 w) (comp1 w') -
    symp T.1 (comp1 u) (comp1 u') = 0 at hm
  change symp A.2.1 (comp2 v) (comp2 v') + symp B.2.1 (comp2 w) (comp2 w') -
    symp T.2.1 (comp2 u) (comp2 u') = 0 at hn
  change symp A.2.2 (comp3 v) (comp3 v') + symp B.2.2 (comp3 w) (comp3 w') -
    symp T.2.2 (comp3 u) (comp3 u') = 0 at hl
  simp only [Triple.form, sympL_apply, sympT]
  rw [← sub_eq_zero.mp hm, ← sub_eq_zero.mp hn, ← sub_eq_zero.mp hl]
  ring

/-- Let `z` be the disjoint union of `A` at `(0, 1)` and `B` at the origin, where both children
have matching sizes and monomial points on their union correspondences. There is a linear
isomorphism from the product of the tangent spaces of `A` at its displaced point and of `B` at
the origin to the tangent space of `T` at `z`. It sends each pair to the related parent velocity. -/
theorem JoinPoint.tangentEquiv (J : JoinPoint T A B A.displaced 0 z)
    (ha : A.2.2.size = A.1.size + A.2.1.size)
    (hb : B.2.2.size = B.1.size + B.2.1.size)
    (hx : A.onUnionAt 0) (hy : B.onUnionAt 0) :
    ∃ e : (A.tangentAt A.displaced × B.tangent) ≃ₗ[ℂ] T.tangentAt z,
      ∀ p, JoinVelocity J p.1.val p.2.val (e p).val := by
  obtain ⟨hx',L,hL⟩ := Triple.translate_out hx
  obtain ⟨hz,f,hf,hj⟩ := J.injection_with_relation ha hb hx' hy
  have hd := LinearMap.finrank_le_finrank_of_injective hL
  have he : finrank ℂ (A.tangentAt A.displaced × B.tangentAt 0) =
      finrank ℂ (T.tangentAt z) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hf) ?_
    rw [finrank_prod]
    exact (J.finrank_le ha hb hz).trans (Nat.add_le_add hd le_rfl)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hf
  exact ⟨LinearEquiv.ofBijective f ⟨hf,hs⟩, hj⟩

/-- Let `z` be as in `JoinPoint.tangentEquiv`, and let `u` be a parent velocity related to the
upward unit translation of `A` and to the zero velocity of `B`. Then `u` is tangent at `z` to the
union correspondence of `T`, and the signed form of `u` with every tangent vector at `z` is zero. -/
theorem JoinPoint.orthogonal_of_translation (J : JoinPoint T A B A.displaced 0 z)
    (ha : A.2.2.size = A.1.size + A.2.1.size)
    (hb : B.2.2.size = B.1.size + B.2.1.size)
    (hx : A.onUnionAt 0) (hy : B.onUnionAt 0)
    {u : T.V → ℂ} (hu : JoinVelocity J (verticalVelocityT A.displaced) 0 u) :
    u ∈ T.tangentAt z ∧ ∀ w ∈ T.tangentAt z, T.form u w = 0 := by
  obtain ⟨e,he⟩ := J.tangentEquiv ha hb hx hy
  have hx' := (Triple.translate_out hx).1
  let p : A.tangentAt A.displaced := ⟨_,verticalVelocityT_mem_tanAt hx'⟩
  constructor
  · rw [hu.unique (he (p,0))]
    exact (e (p,0)).property
  intro w hw
  obtain ⟨v,hv⟩ := e.surjective ⟨w,hw⟩
  have hh := he v
  rw [hv] at hh
  have h : A.form (verticalVelocityT A.displaced) v.1.val = 0 :=
    sympT_verticalVelocityT hx' v.1.property
  rw [hu.pairing hh, h, map_zero, LinearMap.zero_apply, add_zero]

end UnionCorr.KTT
