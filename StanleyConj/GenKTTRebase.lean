import StanleyConj.GenKTTGrading

/-!
# Changing the ambient tangent coordinates in Geometric KTT

Any basis of the linear forms on the ambient tangent space of a triple that consists of weight
vectors gives new tangent coordinates (`rebase`). The change of coordinates preserves plane
weights and dilation degree, and it transports the whole ideal of the cone. The simultaneous
coordinates of `notes/geometric_ktt/gktt_weights.md`, §§1 and 6, are constructed in this way.
-/

open MvPolynomial Geo

namespace UnionCorr.KTT

/-- Substitution by a basis of linear forms is bijective. The inverse on
linear forms extends to an algebra map by specifying its values on the
variables. Spanning gives surjectivity since the variables generate the ring. -/
private theorem aeval_bijective_of_linear_basis {σ ι : Type} (g : ι → MvPolynomial σ ℂ)
    (hl : LinearIndependent ℂ g)
    (hs : Submodule.span ℂ (Set.range g) = homogeneousSubmodule σ ℂ 1) :
    Function.Bijective (aeval (R := ℂ) g) := by
  constructor
  · let b := Module.Basis.span hl
    obtain ⟨L, hL⟩ := ((b.constr ℂ) (X : ι → MvPolynomial ι ℂ)).exists_extend
    have hLg (i : ι) : L (g i) = X i := by
      have h := LinearMap.congr_fun hL (b i)
      rw [Module.Basis.constr_basis] at h
      simpa only [b, LinearMap.comp_apply, Submodule.subtype_apply,
        Module.Basis.span_apply] using h
    let ψ := aeval (R := ℂ) (fun j : σ => L (X j))
    have hψ : ψ.comp (aeval g) = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, ← hLg i]
      refine LinearMap.eqOn_span (f := ψ.toLinearMap) (g := L)
        (s := Set.range (X : σ → MvPolynomial σ ℂ)) ?_ ?_
      · rintro _ ⟨j, rfl⟩
        exact aeval_X _ j
      · rw [← homogeneousSubmodule_one_eq_span_X, ← hs]
        exact Submodule.subset_span (Set.mem_range_self i)
    exact Function.LeftInverse.injective (g := ψ) (fun f => AlgHom.congr_fun hψ f)
  · rw [← AlgHom.range_eq_top, aeval_range, ← Algebra.adjoin_span, hs,
      homogeneousSubmodule_one_eq_span_X, Algebra.adjoin_span, adjoin_range_X]

/-- An invertible weighted substitution preserves the grading in the inverse
direction too. Projecting a preimage to the given weight leaves its image
unchanged, so injectivity identifies the preimage with its projection. -/
private theorem inverse_weight {σ ι : Type} {v : ι → PlaneDegree} {w : σ → PlaneDegree}
    (E : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ)
    (hE : ∀ i, (E (X i)).IsWeightedHomogeneous w (v i))
    {f : MvPolynomial σ ℂ} {m : PlaneDegree} (hf : f.IsWeightedHomogeneous w m) :
    (E.symm f).IsWeightedHomogeneous v m := by
  have hc : weightedHomogeneousComponent w m (E (E.symm f)) =
      E (weightedHomogeneousComponent v m (E.symm f)) :=
    KTheory.component_map v w E.toAlgHom.toLinearMap
      (fun _ _ h => StairTC.isWeightedHomogeneous_algHom E.toAlgHom hE h) _ _
  rw [E.apply_symm_apply, hf.weightedHomogeneousComponent_same] at hc
  have he : weightedHomogeneousComponent v m (E.symm f) = E.symm f :=
    E.injective (by rw [← hc, E.apply_symm_apply])
  rw [← he]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- Let `P` be ambient coordinates for `T`, and let `g` be a basis of the linear forms in them
such that `g i` has weight `v i`, of dilation degree one. Then there are ambient coordinates
`Q` for `T` with the same index set and with weights `v i`. The ideal of the cone in the
coordinates `Q` is the inverse image of the ideal in the coordinates `P` under the substitution
of the forms `g i`. The monomial point of `T` need not lie on the union correspondence. -/
theorem rebase {T : Triple} (P : Ambient T) {ι : Type} [Fintype ι]
    (v : ι → PlaneDegree) (hv : ∀ i, v i .deg = 1)
    (g : ι → MvPolynomial P.Coord ℂ)
    (hg : ∀ i, (g i).IsWeightedHomogeneous P.weight (v i))
    (hl : LinearIndependent ℂ g)
    (hs : Submodule.span ℂ (Set.range g) = homogeneousSubmodule P.Coord ℂ 1) :
    ∃ (Q : Ambient T) (e : ι ≃ Q.Coord), (∀ i, Q.weight (e i) = v i) ∧
      Q.coneIdeal.comap (rename e) = P.coneIdeal.comap (aeval g) := by
  classical
  let E := AlgEquiv.ofBijective (aeval (R := ℂ) g) (aeval_bijective_of_linear_basis g hl hs)
  have hE (i : ι) : (E (X i)).IsWeightedHomogeneous P.weight (v i) := by
    rw [show E (X i) = g i from aeval_X g i]
    exact hg i
  have hp : TSProof.IsPres (wT' T.1 T.2.1 T.2.2) v
      (tangentConeIdeal (chartIdealT T.1 T.2.1 T.2.2))
      (E.symm.toAlgHom.comp P.restrict) (P.lift.comp E.toAlgHom) := by
    obtain ⟨hwt, hker, hr, hlift⟩ := P.presentation
    have hid : P.restrict.comp P.lift = AlgHom.id ℂ _ := MvPolynomial.algHom_ext hr
    refine ⟨fun i => inverse_weight E hE (hwt i), ?_, ?_, ?_⟩
    · intro f hf
      rw [AlgHom.comp_apply, hker f hf, map_zero]
    · intro i
      change E.symm ((P.restrict.comp P.lift) (E (X i))) = X i
      rw [hid, AlgHom.id_apply, E.symm_apply_apply]
    · intro i
      change X i - P.lift (E (E.symm (P.restrict (X i)))) ∈ _
      rw [E.apply_symm_apply]
      exact hlift i
  let Q : Ambient T := {
    Coord := ι
    weight := v
    degree := hv
    restrict := E.symm.toAlgHom.comp P.restrict
    lift := P.lift.comp E.toAlgHom
    presentation := hp }
  refine ⟨Q, Equiv.refl ι, fun _ => rfl, ?_⟩
  change (T.tc.map (E.symm.toAlgHom.comp P.restrict)).comap (rename (id : ι → ι)) = _
  rw [rename_id, ← Ideal.map_mapₐ]
  change (P.coneIdeal.map E.symm.toAlgHom).comap (RingHom.id _) = _
  rw [Ideal.comap_id]
  exact Ideal.map_symm E.toRingEquiv

end UnionCorr.KTT
