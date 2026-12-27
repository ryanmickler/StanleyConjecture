import StanleyConj.WGAFlatTensor
import StanleyConj.GenTangentConeDefs
import StanleyConj.GeoProduct

/-!
# Free variables in an equivariant isomorphism of cone rings

We use the maps of `WGAFlatTensor` to extend an isomorphism of
polynomial quotients by the identity on a polynomial ring. We also
combine two successive free factors by a renaming. The ideals may
be nonreduced and the new weights are arbitrary.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open Geo UnionCorr MvPolynomial TensorProduct

variable {B C F G : Type} {I : Ideal (MvPolynomial B ℂ)}
  {J : Ideal (MvPolynomial C ℂ)} {w : B → TBasis →₀ ℤ} {v : C → TBasis →₀ ℤ}

/-- The tensor product description of a quotient by two sets of
equations in disjoint variables, viewed as a complex algebra so that
the base quotient can also change. -/
def tensorQuotient (I : Ideal (MvPolynomial B ℂ)) (K : Ideal (MvPolynomial F ℂ)) :
    (MvPolynomial (B ⊕ F) ℂ ⧸ WGA.idealK I K) ≃ₐ[ℂ]
      (MvPolynomial B ℂ ⧸ I) ⊗[ℂ] (MvPolynomial F ℂ ⧸ K) :=
  AlgEquiv.ofBijective (WGA.tensorFwd I K)
    ⟨Function.LeftInverse.injective (WGA.tensorBwd_fwd I K),
      Function.RightInverse.surjective (WGA.tensorFwd_bwd I K)⟩

/-- Tensoring a graded isomorphism with the identity preserves
equivariance for the sum of the weights. The second factor may
itself be a quotient. -/
theorem equivariant_tensor {e : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial C ℂ ⧸ J)}
    (he : IsEquivariant w v e) (K : Ideal (MvPolynomial F ℂ)) (f : F → TBasis →₀ ℤ) :
    ∃ E : (MvPolynomial (B ⊕ F) ℂ ⧸ WGA.idealK I K) ≃ₐ[ℂ]
        (MvPolynomial (C ⊕ F) ℂ ⧸ WGA.idealK J K),
      IsEquivariant (Sum.elim w f) (Sum.elim v f) E := by
  let t := Algebra.TensorProduct.congr e (AlgEquiv.refl :
    (MvPolynomial F ℂ ⧸ K) ≃ₐ[ℂ] (MvPolynomial F ℂ ⧸ K))
  refine ⟨((tensorQuotient I K).trans t).trans (tensorQuotient J K).symm, ?_⟩
  rintro (i|j)
  · obtain ⟨p, hp, hi⟩ := he i
    refine ⟨rename Sum.inl p, ProductAux.isWeightedHomogeneous_rename _ _ hp, ?_⟩
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply]
    change t (WGA.tensorFwd I K (Ideal.Quotient.mk _ (X (.inl i)))) =
      WGA.tensorFwd J K (Ideal.Quotient.mk _ (rename Sum.inl p))
    rw [WGA.tensorFwd_mk, WGA.tensorFwd_mk, WGA.tensorPoly_inl]
    simp [t, WGA.tensorPoly, hi]
  · refine ⟨X (.inr j), isWeightedHomogeneous_X ℂ _ _, ?_⟩
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply]
    change t (WGA.tensorFwd I K (Ideal.Quotient.mk _ (X (.inr j)))) =
      WGA.tensorFwd J K (Ideal.Quotient.mk _ (X (.inr j)))
    simp [t, WGA.tensorFwd_mk, WGA.tensorPoly]

/-- Adjoin the same free variables to the two rings, preserving all
the original and new weights. -/
theorem equivariant_free {e : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial C ℂ ⧸ J)}
    (he : IsEquivariant w v e) (f : F → TBasis →₀ ℤ) :
    ∃ E : (MvPolynomial (B ⊕ F) ℂ ⧸ I.map (rename Sum.inl)) ≃ₐ[ℂ]
        (MvPolynomial (C ⊕ F) ℂ ⧸ J.map (rename Sum.inl)),
      IsEquivariant (Sum.elim w f) (Sum.elim v f) E := by
  have hb {T : Type} (P : Ideal (MvPolynomial T ℂ)) :
      WGA.idealK P (⊥ : Ideal (MvPolynomial F ℂ)) =
        P.map (rename (Sum.inl : T → T ⊕ F)) := by
    exact sup_eq_left.mpr (Ideal.map_le_iff_le_comap.mpr bot_le)
  have h := equivariant_tensor he ⊥ f
  rw [hb, hb] at h
  exact h

/-- Reassociate two successive extensions by free variables. The
renaming fixes every original variable and collects the two sets
of new variables in the right summand. -/
theorem equivariant_free_assoc (I : Ideal (MvPolynomial B ℂ)) (w : B → TBasis →₀ ℤ)
    (f : F → TBasis →₀ ℤ) (g : G → TBasis →₀ ℤ) :
    ∃ E : (MvPolynomial ((B ⊕ F) ⊕ G) ℂ ⧸
          (I.map (rename (Sum.inl : B → B ⊕ F))).map (rename Sum.inl)) ≃ₐ[ℂ]
        (MvPolynomial (B ⊕ (F ⊕ G)) ℂ ⧸ I.map (rename Sum.inl)),
      IsEquivariant (Sum.elim (Sum.elim w f) g) (Sum.elim w (Sum.elim f g)) E := by
  let s := Equiv.sumAssoc B F G
  have h : I.map (rename (Sum.inl : B → B ⊕ (F ⊕ G))) =
      ((I.map (rename (Sum.inl : B → B ⊕ F))).map
        (rename (Sum.inl : B ⊕ F → (B ⊕ F) ⊕ G))).map
          (rename s) := by
    rw [Ideal.map_mapₐ, Ideal.map_mapₐ, rename_comp_rename, rename_comp_rename]
    rfl
  refine ⟨Ideal.quotientEquivAlg _ _ (renameEquiv ℂ s) h, fun i => ?_⟩
  refine ⟨X (s i), ?_, ?_⟩
  · have hw : Sum.elim (Sum.elim w f) g i = Sum.elim w (Sum.elim f g) (s i) := by
      rcases i with (i|j)|k <;> rfl
    rw [hw]
    exact isWeightedHomogeneous_X _ _ _
  · change Ideal.Quotient.mk (I.map (rename Sum.inl)) (rename s (X i)) = _
    rw [rename_X]

end SymFun.HookRibbon.Nodal
