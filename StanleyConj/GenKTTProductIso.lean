import StanleyConj.GenTangentCone
import StanleyConj.WGAFlatTensor
import StanleyConj.WGAAssembly

/-!
# Products and inverses of equivariant quotient isomorphisms

For the two factors in *The correction in Geometric KTT and the equivariant Macdonald
coefficient* (`notes/geometric_ktt/gktt_weights.md`, 27 December 2026, §1,
equation (1)), the product map acts separately on the two sets of coordinates.
Here we construct it for arbitrary polynomial quotients over ℂ.

`IsEquivariant` asks for representatives of the images of the variables with the given
weights. Homogeneity of the target ideal lets us project any equality of classes to a
single weight, which gives representatives for the inverse map.
-/

open MvPolynomial Geo

namespace UnionCorr.KTT

variable {σ τ υ κ : Type}
  {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
  {K : Ideal (MvPolynomial υ ℂ)} {M : Ideal (MvPolynomial κ ℂ)}
  {v : σ → TBasis →₀ ℤ} {w : τ → TBasis →₀ ℤ}
  {x : υ → TBasis →₀ ℤ} {y : κ → TBasis →₀ ℤ}
  {e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)}
  {f : (MvPolynomial υ ℂ ⧸ K) ≃ₐ[ℂ] (MvPolynomial κ ℂ ⧸ M)}

/-- Two equivariant quotient isomorphisms induce an equivariant isomorphism of the
scheme product rings for the combined weights. Under the tensor product description
of each quotient, the two maps act on their respective tensor factors. -/
theorem equivariant_prod (he : IsEquivariant v w e) (hf : IsEquivariant x y f) :
    ∃ F : (MvPolynomial (σ ⊕ υ) ℂ ⧸ prodIdeal I K) ≃ₐ[ℂ]
        (MvPolynomial (τ ⊕ κ) ℂ ⧸ prodIdeal J M),
      IsEquivariant (Sum.elim v x) (Sum.elim w y) F := by
  rw [show prodIdeal I K = WGA.idealK I K from rfl,
    show prodIdeal J M = WGA.idealK J M from rfl]
  let A := (WGA.tensorEquiv I K).restrictScalars ℂ
  let B := (WGA.tensorEquiv J M).restrictScalars ℂ
  refine ⟨(A.trans (Algebra.TensorProduct.congr e f)).trans B.symm, ?_⟩
  rintro (i | j)
  · obtain ⟨p, hp, hi⟩ := he i
    refine ⟨rename Sum.inl p, ProductAux.isWeightedHomogeneous_rename _ _ hp, ?_⟩
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply,
      ← rename_X Sum.inl i, AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply,
      WGA.tensorEquiv_mk_inl, WGA.tensorEquiv_mk_inl]
    simp [hi]
  · obtain ⟨q, hq, hj⟩ := hf j
    refine ⟨rename Sum.inr q, ProductAux.isWeightedHomogeneous_rename _ _ hq, ?_⟩
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply,
      ← rename_X Sum.inr j, AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply,
      WGA.tensorEquiv_mk_inr, WGA.tensorEquiv_mk_inr]
    simp [hj]

/-- If the target ideal is homogeneous, projecting a representative and its image to
the same weight preserves their equality under the quotient isomorphism. -/
private theorem equivariant_component (he : IsEquivariant v w e) (hJ : IsHomogeneousIdeal w J)
    {p : MvPolynomial σ ℂ} {q : MvPolynomial τ ℂ}
    (h : e (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J q) (γ : TBasis →₀ ℤ) :
    e (Ideal.Quotient.mk I (weightedHomogeneousComponent v γ p)) =
      Ideal.Quotient.mk J (weightedHomogeneousComponent w γ q) := by
  choose g hg hcoord using he
  have hφ : ∀ δ r, IsWeightedHomogeneous v r δ → IsWeightedHomogeneous w (aeval g r) δ :=
    fun _ _ hr => isWeightedHomogeneous_aeval hr g hg
  rw [algEquiv_mk_eq_aeval e g hcoord, Ideal.Quotient.eq] at h ⊢
  have hc := hJ _ h γ
  rwa [map_sub, KWReverse.map_weightedHomogeneousComponent v w _ hφ] at hc

/-- The inverse of an equivariant quotient isomorphism is equivariant if the target
ideal is homogeneous. Project a preimage of each target coordinate to its weight. -/
theorem equivariant_symm (he : IsEquivariant v w e) (hJ : IsHomogeneousIdeal w J) :
    IsEquivariant w v e.symm := by
  intro j
  obtain ⟨a, ha⟩ := e.surjective (Ideal.Quotient.mk J (X j))
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous (w j) p, ?_⟩
  have h := equivariant_component he hJ ha (w j)
  rw [(isWeightedHomogeneous_X ℂ w j).weightedHomogeneousComponent_same] at h
  exact e.symm_apply_eq.mpr h.symm

/-- For an equivariant quotient isomorphism with homogeneous source ideal, the inverse
is equivariant exactly when the target ideal is homogeneous. For necessity, apply the
component identity for the inverse to a representative of zero.

For example, take `ℂ[z] ≃ ℂ[X,Y]/(X - Y)` by `z ↦ X`, with weights `ε₁` on `z` and `X`
and `2ε₁` on `Y`. The source ideal is zero. The target ideal contains `X - Y` but omits
its component `X` of weight `ε₁`, so the inverse fails the coordinate condition. -/
theorem equivariant_symm_iff (he : IsEquivariant v w e) (hI : IsHomogeneousIdeal v I) :
    IsEquivariant w v e.symm ↔ IsHomogeneousIdeal w J := by
  refine ⟨?_, equivariant_symm he⟩
  intro hs q hq γ
  have hz : e.symm (Ideal.Quotient.mk J q) = Ideal.Quotient.mk I 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero, map_zero]
  have hc := equivariant_component hs hI hz γ
  rwa [map_zero, map_zero, map_eq_zero_iff _ e.symm.injective,
    Ideal.Quotient.eq_zero_iff_mem] at hc

end UnionCorr.KTT
