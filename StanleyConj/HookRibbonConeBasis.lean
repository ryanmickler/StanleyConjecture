import StanleyConj.HookRibbonConeWeights
import StanleyConj.SmoothOneHook

/-!
# Equivariant coordinates on a linear cone

A subspace of a coordinate vector space admits a coordinate system
obtained by restricting a subset of the ambient coordinates. For a
homogeneous ideal the inverse of this projection also preserves
weights. This gives a polynomial quotient with explicit weights for
every diagonal grading preserving a linear cone.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Module

variable {B C L : Type} {I : Ideal (MvPolynomial B ℂ)} {J : Ideal (MvPolynomial C ℂ)}

/-- For a graded isomorphism with homogeneous target ideal, the inverse
images of the target coordinates have representatives of the prescribed
weights. Project any representative to that weight. -/
theorem GradedQuotientEquiv.symm {w : B → L →₀ ℤ} {v : C → L →₀ ℤ}
    {e : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial C ℂ ⧸ J)}
    (he : GradedQuotientEquiv w v e) (hJ : IsHomogeneousIdeal v J) :
    GradedQuotientEquiv v w e.symm := by
  classical
  choose g hg eq using he
  have hφ : ∀ γ f, IsWeightedHomogeneous w f γ → IsWeightedHomogeneous v (aeval g f) γ :=
    fun _ _ hf => isWeightedHomogeneous_aeval hf g hg
  intro i
  obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk J (X i)))
  have h := congrArg e hq
  rw [AlgEquiv.apply_symm_apply, algEquiv_mk_eq_aeval e g eq] at h
  have sub := hJ _ (Ideal.Quotient.eq.mp h) (v i)
  rw [map_sub, KWReverse.map_weightedHomogeneousComponent w v _ hφ,
    (isWeightedHomogeneous_X ℂ v i).weightedHomogeneousComponent_same] at sub
  refine ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous (v i) q, ?_⟩
  apply e.injective
  rw [AlgEquiv.apply_symm_apply, algEquiv_mk_eq_aeval e g eq]
  exact (Ideal.Quotient.eq.mpr sub).symm

/-- Projection to a subset of the ambient coordinates gives a linear
isomorphism from `V` onto a full coordinate space. Choose a basis of
the dual from restrictions of the coordinate forms. -/
theorem exists_coordinate_projection [Fintype B] (V : Submodule ℂ (B → ℂ)) :
    ∃ (H : Type) (_ : Fintype H) (j : H → B) (e : V ≃ₗ[ℂ] (H → ℂ)),
      ∀ x i, e x i = (x : B → ℂ) (j i) := by
  classical
  let π : B → Dual ℂ V := fun i => (LinearMap.proj i).comp V.subtype
  have ht : Submodule.span ℂ (Set.range π) = ⊤ := by
    have hz : (Submodule.span ℂ (Set.range π)).dualCoannihilator = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      apply Subtype.ext
      funext i
      exact (Submodule.mem_dualCoannihilator x).mp hx (π i)
        (Submodule.subset_span (Set.mem_range_self i))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span ℂ (Set.range π)), hz, Submodule.dualAnnihilator_bot]
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent ℂ (Set.range π)
  let _ : Fintype b := (Set.finite_range π |>.subset hb).fintype
  have ht' : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : b → Dual ℂ V)) := by
    rw [Subtype.range_coe, hs, ht]
  let u := Basis.mk hi ht'
  choose j hj using fun i : b => hb i.property
  refine ⟨b, inferInstance, j, (Module.evalEquiv ℂ V).trans u.dualBasis.equivFun, ?_⟩
  intro x i
  rw [LinearEquiv.trans_apply, Basis.dualBasis_equivFun, show u i = i.val from
    congrFun (Basis.coe_mk hi ht') i, ← hj i]
  rfl
/-- A coordinate projection which is bijective on a subspace identifies
its ring of polynomial functions with a polynomial ring. The inverse
is graded for the weights of the selected coordinates. -/
theorem graded_projection {H : Type} [Fintype H] (V : Submodule ℂ (B → ℂ))
    (hI : ∀ q, q ∈ I ↔ ∀ z ∈ V, eval z q = 0)
    (j : H → B) (e : V ≃ₗ[ℂ] (H → ℂ)) (he : ∀ x i, e x i = (x : B → ℂ) (j i))
    (w : B → L →₀ ℤ) (hi : IsHomogeneousIdeal w I) :
    ∃ φ : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial H ℂ ⧸ (⊥ : Ideal (MvPolynomial H ℂ))),
      GradedQuotientEquiv w (w ∘ j) φ := by
  classical
  let A := V.subtype.comp e.symm.toLinearMap
  let Φ := Window.pullLin A
  have hX : ∀ i, Φ (X (j i)) = X i := by
    intro i
    apply MvPolynomial.funext
    intro z
    rw [show Φ = Window.pullLin A from rfl, WGA.Cor44.eval_pullLin, eval_X, eval_X]
    exact (he (e.symm z) i).symm.trans (congrFun (e.apply_symm_apply z) i)
  have hker : I = RingHom.ker Φ := by
    ext q
    rw [RingHom.mem_ker, hI]
    constructor
    · intro h
      apply MvPolynomial.funext
      intro z
      rw [show Φ = Window.pullLin A from rfl, WGA.Cor44.eval_pullLin, map_zero]
      exact h _ (e.symm z).property
    · intro h z hz
      have h' := congrArg (eval (e ⟨z,hz⟩)) h
      have hz' : A (e ⟨z,hz⟩) = z := congrArg Subtype.val (e.symm_apply_apply ⟨z,hz⟩)
      rwa [show Φ = Window.pullLin A from rfl, WGA.Cor44.eval_pullLin, hz', map_zero] at h'
  have surj : Function.Surjective Φ := by
    have heq : Φ.comp (rename j) = AlgHom.id ℂ (MvPolynomial H ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, rename_X, hX]
      rfl
    exact fun q => ⟨rename j q, AlgHom.congr_fun heq q⟩
  let φ := ((Ideal.quotientEquivAlgOfEq ℂ hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective surj)).trans (AlgEquiv.quotientBot ℂ _).symm
  have hφ : GradedQuotientEquiv (w ∘ j) w φ.symm := by
    intro i
    refine ⟨X (j i), isWeightedHomogeneous_X ℂ w (j i), ?_⟩
    apply φ.injective
    rw [AlgEquiv.apply_symm_apply]
    dsimp only [φ]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      Ideal.quotientKerAlgEquivOfSurjective_mk, hX]
    rfl
  exact ⟨φ,hφ.symm hi⟩

/-- **A homogeneous linear cone has polynomial coordinates for the full
torus.** It suffices to have an ungraded linear isomorphism to an affine
space. All the grading weights in the resulting coordinates come from
ambient coordinates. -/
theorem graded_polynomial_of_linear [Fintype B] {d : ℕ}
    (w : B → L →₀ ℤ) (hi : IsHomogeneousIdeal w I)
    {e : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ]
      (MvPolynomial (Fin d) ℂ ⧸ (⊥ : Ideal (MvPolynomial (Fin d) ℂ)))}
    (he : IsLinearIso e) :
    ∃ (H : Type) (_ : Fintype H) (j : H → B)
      (φ : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial H ℂ ⧸ (⊥ : Ideal (MvPolynomial H ℂ)))),
      Fintype.card H = d ∧ GradedQuotientEquiv w (w ∘ j) φ := by
  classical
  obtain ⟨A, ha, hI⟩ := StanleySmooth.exists_linMap_inj_of_linearIso e he
  obtain ⟨H, inst, j, ψ, hψ⟩ := exists_coordinate_projection (LinearMap.range A)
  obtain ⟨φ,hφ⟩ := graded_projection _ hI j ψ hψ w hi
  refine ⟨H, inst, j, φ, ?_, hφ⟩
  rw [← Module.finrank_pi ℂ, ← ψ.finrank_eq, LinearMap.finrank_range_of_inj ha,
    Module.finrank_fin_fun]

end SymFun.HookRibbon.Characters
