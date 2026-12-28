import StanleyConj.GenKTTArtinScale
import StanleyConj.GenKTTDisjointCone
import StanleyConj.GenKTTInfScale
import StanleyConj.GenKTTInfWeight
import StanleyConj.GenKTTProductLinear

/-!
# Horizontal equivariance of the disjoint cone product

`JoinPoint.horizontal` gives an isomorphism of the scheme tangent cone at a disjoint point with
the product of the cones of the two children that respects horizontal weights. It is the
equivariance of the disjoint-support identification in §6 of
`notes/geometric_ktt/horn_separation.md`, and `GenKTTHorizontalProduct.lean` uses it for the
product of cones at the monomial points.

The centers of the two children in (2) of §2 are fixed by horizontal scaling. If the parent point
is fixed as well, scaling the three sets of centered coordinates preserves the relation of
joining. Applied to families with square-zero residue kernel, this gives linear representatives
of the required horizontal weights.
-/

namespace UnionCorr.KTT

open MvPolynomial Isospectral StanleySmooth.Horn

variable {T A B : Triple} {z : T.V → ℂ}

/-- The displaced point of `A` is fixed by horizontal scaling, that is, its coordinates of
nonzero horizontal weight are zero. The proof checks that vertical translation of a monomial
ideal commutes with the substitution doubling `x`. -/
theorem Triple.displaced_fixed (A : Triple) : XFixedTriple A.displaced := by
  have hp : (- ![0,1] : Fin 2 → ℂ) 0 = 0 := by simp
  have h (ρ : YoungDiagram) : XFixed ρ (Move.move (- ![0,1]) 0) := by
    have h₀ := (fixed_iff_doubling (origin_isChartPoint ρ)).mp (fun _ _ => rfl)
    rw [fixed_iff_doubling (Move.isChartPoint_move hp (origin_isChartPoint ρ)),
      Move.pointIdeal_move hp (origin_isChartPoint ρ), Ideal.map_map, doubleX_translate hp,
      ← Ideal.map_map, h₀]
  exact fixed_sum (h A.1) (h A.2.1) (h A.2.2)

/-- Suppose that `z` is fixed by horizontal scaling. Scaling the centered coordinates of the two
children and of the parent by the same `c` preserves the relation `disjointGraph` over any
commutative ℂ-algebra. -/
theorem disjointGraph.scale {R : Type} [CommRing R] [Algebra ℂ R]
    {u : A.V ⊕ B.V → R} {v : T.V → R}
    (h : disjointGraph T A B z u v) (hz : XFixedTriple z) (c : ℂˣ) :
    disjointGraph T A B z
      (fun i => algebraMap ℂ R (↑(c ^ Sum.elim A.horizontal B.horizontal i) : ℂ) * u i)
      (fun i => algebraMap ℂ R (↑(c ^ T.horizontal i) : ℂ) * v i) := by
  have h₀ : XFixedTriple (0 : B.V → ℂ) := fun _ _ => rfl
  unfold disjointGraph at h
  have hs := joinedTriple_horizontal (A := A) (B := B) (T := T) h c
  rw [← funext (restore_scale A.displaced_fixed (u ∘ Sum.inl) c),
    ← funext (restore_scale h₀ (u ∘ Sum.inr) c), ← funext (restore_scale hz v c)] at hs
  exact hs

/-- Let `z` be a disjoint point fixed by horizontal scaling, for two children that satisfy
`Triple.onUnionOfSize`. There is an isomorphism from the coordinate ring of the scheme tangent
cone of the parent at `z` to that of the product of the child cones which sends each variable to
the class of a linear form of the same horizontal weight. The cone of `A` is taken at its
displaced point. -/
theorem JoinPoint.horizontal (J : JoinPoint T A B A.displaced 0 z)
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize) (hz : XFixedTriple z) :
    ∃ e : (MvPolynomial T.V ℂ ⧸ T.coneAt z) ≃ₐ[ℂ]
      (MvPolynomial (A.V ⊕ B.V) ℂ ⧸ prodIdeal (A.coneAt A.displaced) (B.coneAt 0)),
      HorizontalIso T.horizontal (Sum.elim A.horizontal B.horizontal) e := by
  obtain ⟨hi, hj⟩ := J.centered ha hb
  obtain ⟨d⟩ := (J.joinMap ha.1 hb.1).differential hi
  obtain ⟨e⟩ := (J.splitMap ha.1 hb.1).differential hj
  obtain ⟨L, hL⟩ := d.coneEquiv e hi hj (by intros; exact Iff.rfl)
  unfold Triple.coneAt tcAt
  rw [← tangentConeIdeal_prodIdeal]
  refine ⟨L, fun i => ?_⟩
  obtain ⟨g, hg, hw, he⟩ := d.weight (Sum.elim A.horizontal B.horizontal) T.horizontal hi (by
    intro c R _ _ r u v _ hu hv huv
    obtain ⟨hl, hr⟩ := (InfPoint.prodIdeal_iff _ _ _ _).mp hu
    have h₀ : XFixedTriple (0 : B.V → ℂ) := fun _ _ => rfl
    exact ⟨(InfPoint.prodIdeal_iff _ _ _ _).mpr
      ⟨hl.scale A.displaced_fixed c, hr.scale h₀ c⟩, hv.scale hz c,
      disjointGraph.scale huv hz c⟩) i
  exact ⟨g, hg, hw, (hL (X i)).trans (Ideal.Quotient.eq.mpr he)⟩

end UnionCorr.KTT
