import StanleyConj.UnionFibreKoszulInvariants

/-!
# Equivariant augmentation from a cyclic homology presentation

A specified generator fixes the scalar normalization of a cyclic zeroth
homology module. An action preserving the translated multiples of that
generator therefore gives an equivariant augmentation onto the quotient.
-/

open CategoryTheory
namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] (L : ChainComplex (ModuleCat R) ℕ)

/-- If a cyclic presentation of zeroth homology takes 1 to `v`, then
the class of a representative of `r • v` maps to `r` modulo the defining
ideal. Consequently any action translating such representatives gives
an equivariant augmentation. No linearity of the actions over the base
ring is needed. -/
theorem equivariant_augmentation_of_generator {J : Ideal R} (v : L.homology 0)
    (h : ∃ e : (R ⧸ J) ≃ₗ[R] (L.homology 0), e 1 = v)
    {τ : Type*} (b : τ → R → R) (t : τ → L.X 0 → L.X 0) (u : τ → R ⧸ J → R ⧸ J)
    (hu : ∀ a r, u a (Ideal.Quotient.mk J r) = Ideal.Quotient.mk J (b a r))
    (ht : ∀ a r y, (L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) y = r • v →
      (L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) (t a y) = b a r • v) :
    ∃ q : L.X 0 →ₗ[R] (R ⧸ J), (L.d 1 0).hom.range = q.ker ∧ Function.Surjective q ∧
      ∀ a y, u a (q y) = q (t a y) := by
  obtain ⟨e,he⟩ := h
  let a := e.trans (homologyZeroEquivQuotient L)
  let q := a.symm.toLinearMap.comp (L.d 1 0).hom.range.mkQ
  refine ⟨q, ?_, a.symm.surjective.comp (Submodule.mkQ_surjective _), ?_⟩
  · ext y
    change _ ↔ a.symm ((L.d 1 0).hom.range.mkQ y) = 0
    rw [map_eq_zero_iff _ a.symm.injective]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  intro z y
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (q y)
  have repr (s : R) :
      a (Ideal.Quotient.mk J s) = homologyZeroEquivQuotient L (s • v) := by
    have hs : Ideal.Quotient.mk J s = s • (1 : R ⧸ J) := by
      change Ideal.Quotient.mk J s = Ideal.Quotient.mk J (s * 1)
      rw [mul_one]
    rw [hs, LinearEquiv.trans_apply, map_smul, he]
  have hy : (L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) y = r • v := by
    apply (homologyZeroEquivQuotient L).injective
    rw [homologyZeroEquivQuotient_projection, ← repr, hr]
    exact (a.apply_symm_apply _).symm
  rw [← hr, hu]
  apply a.injective
  rw [repr, ← ht z r y hy, homologyZeroEquivQuotient_projection]
  exact (a.apply_symm_apply _).symm

/-- Exactness of a nonnegative complex of modules at a positive degree
identifies the image of the incoming boundary with the outgoing kernel. -/
theorem positive_exact_range (i : ℕ) (he : L.ExactAt (i+1)) :
    (L.d (i+2) (i+1)).hom.range = (L.d (i+1) i).hom.ker :=
  ((L.exactAt_iff' (i+2) (i+1) i (by simp) (by simp)).mp he).moduleCat_range_eq_ker

end
end UnionCorr.Isospectral
