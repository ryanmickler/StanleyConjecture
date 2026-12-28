import StanleyConj.GenKTTJetCone
import StanleyConj.GenKTTJetLinear
import StanleyConj.GenKTTJetInverse
import StanleyConj.GenKTTTangentSplit

/-!
# Linear identification of the union cones at the two collision endpoints

In §2 of `notes/geometric_ktt/horn_separation.md`, equation (2), the rows of `A` move vertically
away from the rows of `B`. This gives a path from the monomial point of `T` to a point `z` where
`A` and `B` have disjoint supports. `GenKTTJetTransport` identifies the neighborhoods of the union
correspondence at the two endpoints to every finite order. This file takes the linear part of that
identification. It is a linear change of the chart coordinates that preserves horizontal weights
and identifies the ideals of the two tangent cones. The hypothesis is that (3) in §2 is an
equality of tangent dimensions.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial StanleySmooth StanleySmooth.Horn

variable {T A B : Triple} {p q : T.V → ℂ}

/-- The ideal of the tangent cone of the union correspondence at the chart point `p`, in chart
coordinates centered at `p`. -/
abbrev Triple.coneAt (T : Triple) (p : T.V → ℂ) :=
  tcAt (unionIdeal T.1 T.2.1 T.2.2) p

/-- A linear change of chart coordinates that preserves horizontal weights and identifies the
tangent cones of the union correspondence at the chart points `p` and `q`. The condition
`equations` is an equality of ideals and not only of radicals. -/
structure ConeTransport (T : Triple) (p q : T.V → ℂ) where
  /-- The substitution, from coordinates centered at `q` to coordinates centered at `p`. -/
  pull : MvPolynomial T.V ℂ ≃ₐ[ℂ] MvPolynomial T.V ℂ
  /-- Each variable is sent to a linear form. -/
  linear : ∀ i, (pull (X i)).IsHomogeneous 1
  /-- Each variable is sent to a form of its own horizontal weight. -/
  horizontal : ∀ i, (pull (X i)).IsWeightedHomogeneous T.horizontal (T.horizontal i)
  /-- The ideal of the cone at `q` is the inverse image of the ideal of the cone at `p`. -/
  equations : ∀ f, pull f ∈ T.coneAt p ↔ f ∈ T.coneAt q

/-- Suppose the neighborhoods of the union correspondence at two horizontally fixed points `p`
and `q` are identified compatibly to every finite order (`JetTransport`). Then the linear part
of the identification is a `ConeTransport` between `p` and `q`. To see that an equation of
degree `d` is preserved, the proof uses the identification to order `d + 1`, in both
directions. -/
theorem JetTransport.cone (E : JetTransport T p q) (hp : XFixedTriple p)
    (hq : XFixedTriple q) : Nonempty (ConeTransport T p q) := by
  obtain ⟨L,hl,hw,hL⟩ := E.exists_linear hp hq
  obtain ⟨R,hr,_,hR⟩ := (E.symm hp).exists_linear hq hp
  obtain ⟨hlr,hrl⟩ := E.linear_inverse L R hl hr hL hR
  refine ⟨AlgEquiv.ofAlgHom L R hlr hrl, hl, hw, fun f => ⟨fun h => ?_,
    E.tcAt_map_mem L hl hL f⟩⟩
  have hg := (E.symm hp).tcAt_map_mem R hr hR (L f) h
  change (R.comp L) f ∈ _ at hg
  rwa [hrl, AlgHom.id_apply] at hg

/-- A `ConeTransport` between `p` and `q` induces a linear isomorphism from the coordinate ring
of the tangent cone at `q` to that of the tangent cone at `p`. -/
theorem ConeTransport.quotient (E : ConeTransport T p q) :
    ∃ e : (MvPolynomial T.V ℂ ⧸ T.coneAt q) ≃ₐ[ℂ]
      (MvPolynomial T.V ℂ ⧸ T.coneAt p), IsLinearIso e := by
  have he : T.coneAt q = (T.coneAt p).comap E.pull.toAlgHom := by
    ext f
    exact (E.equations f).symm
  obtain ⟨e,h⟩ := exists_quotEquiv _ _ E.pull.toAlgHom he E.pull.surjective
  exact ⟨e,fun i => ⟨_, E.linear i,h (X i)⟩⟩

/-- **The cone at the monomial point and at the disjoint point.** Let the rows of `T` be the
rows of `A` and `B` together. Suppose `A` and `B` have matching sizes and monomial points on
their union correspondences, and that the tangent dimension of `T` is the sum of those of `A`
and `B`, which is equality in (3). Then there is a horizontally fixed chart point `z` that is
the disjoint union of `A`, moved up by one unit, and `B`, together with a linear change of
coordinates identifying the tangent cones at `z` and at the monomial point and preserving
horizontal weights. -/
theorem RowUnion.coneTransport (h : RowUnion T [A,B]) (ha : A.onUnionOfSize)
    (hb : B.onUnionOfSize) (he : T.tangentDim = A.tangentDim + B.tangentDim) :
    ∃ z : T.V → ℂ, XFixedTriple z ∧ JoinPoint T A B A.displaced 0 z ∧
      Nonempty (ConeTransport T z 0) := by
  obtain ⟨z,hz,J,⟨E⟩⟩ := h.jetTransport ha hb he
  have h₀ : XFixedTriple (0 : T.V → ℂ) := fun _ _ => rfl
  exact ⟨z,hz,J,(E.symm h₀).cone hz h₀⟩

/-- **The case of an essential Horn splitting.** Let `|λ| = |μ| + |ν|`, let `(I, J, K)` be an
essential Horn splitting of `T = (μ, ν; λ)`, and let the monomial point of `T` lie on the union
correspondence. Then the conclusion of `RowUnion.coneTransport` holds for the two factors. The
hypotheses on the factors and on tangent dimensions follow from `children_onUnionOfSize` and
`tangentDim_split_of_essential`. -/
theorem coneTransport_of_essential {μ ν lam : YoungDiagram} {I J K : Finset ℕ}
    (hs : lam.size = μ.size + ν.size) (hspl : IsSplitting μ ν lam I J K)
    (hH : IsEssentialHorn I J K) (hon : OnUnion μ ν lam) :
    ∃ z : Triple.V (μ,ν,lam) → ℂ, XFixedTriple z ∧
      JoinPoint (μ,ν,lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K)
        (fac1 μ ν lam I J K).displaced 0 z ∧ Nonempty (ConeTransport (μ,ν,lam) z 0) := by
  obtain ⟨ha,hb⟩ := children_onUnionOfSize hs hspl hH hon
  exact (rowUnion_factors _ _ _ _ _ _).coneTransport ha hb
    (tangentDim_split_of_essential hs hspl hH hon)

end UnionCorr.KTT
