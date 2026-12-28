import StanleyConj.GenTangentCone

/-!
# Equivariant changes of coordinates for Geometric KTT

Statement 1.2(c), in the form `TwistedStableIso` of `GenKTT`, compares cones after adding free
variables to either side. In our proofs no free variables are needed. This file gives the
equivariant isomorphisms that add or remove an empty set of free variables, and those that reindex
the variables by a bijection. They hold for arbitrary ideals and weights.
-/

open MvPolynomial

namespace UnionCorr.KTT

variable {σ τ : Type*}

/-- Reindexing the variables along a bijection `e : σ ≃ τ` gives an equivariant isomorphism
from the quotient by `I` to the quotient by the inverse image of `I` under `rename e`. The
variable `i` of the new ring has weight `w (e i)`. -/
theorem equivariant_rename (e : σ ≃ τ) (w : τ → TBasis →₀ ℤ) (I : Ideal (MvPolynomial τ ℂ)) :
    ∃ f : (MvPolynomial τ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial σ ℂ ⧸ I.comap (rename e)),
      IsEquivariant w (fun i => w (e i)) f := by
  refine ⟨Ideal.quotientEquivAlg I _ (renameEquiv ℂ e).symm
    (Ideal.map_symm (I := I) (renameEquiv ℂ e).toRingEquiv).symm, ?_⟩
  intro j
  refine ⟨X (e.symm j), ?_, ?_⟩
  · simpa only [e.apply_symm_apply] using
      isWeightedHomogeneous_X ℂ (fun i => w (e i)) (e.symm j)
  · change Ideal.Quotient.mk _ (rename e.symm (X j)) = _
    rw [rename_X]

/-- Removing a stabilization by zero variables sends the class of `X (Sum.inl i)`
to the class of `X i` and preserves its weight. -/
theorem equivariant_stab_zero (w : σ → TBasis →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) :
    ∃ f : (MvPolynomial (σ ⊕ Fin 0) ℂ ⧸ stab I 0) ≃ₐ[ℂ] (MvPolynomial σ ℂ ⧸ I),
      IsEquivariant (Sum.elim w Fin.elim0) w f := by
  refine ⟨(Ideal.quotientEquivAlg I (stab I 0)
    (renameEquiv ℂ (Equiv.sumEmpty σ (Fin 0)).symm) rfl).symm, ?_⟩
  rintro (i | j)
  · refine ⟨X i, isWeightedHomogeneous_X ℂ w i, ?_⟩
    change Ideal.Quotient.mk I (rename (Equiv.sumEmpty σ (Fin 0)) (X (Sum.inl i))) = _
    rw [rename_X, Equiv.sumEmpty_apply_inl]
  · exact Fin.elim0 j

/-- Stabilizing by zero variables sends the class of `X i` to the class of
`X (Sum.inl i)` and preserves its weight. -/
theorem equivariant_to_stab_zero (w : σ → TBasis →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) :
    ∃ f : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial (σ ⊕ Fin 0) ℂ ⧸ stab I 0),
      IsEquivariant w (Sum.elim w Fin.elim0) f := by
  refine ⟨Ideal.quotientEquivAlg I (stab I 0)
    (renameEquiv ℂ (Equiv.sumEmpty σ (Fin 0)).symm) rfl, ?_⟩
  intro i
  refine ⟨X (Sum.inl i), isWeightedHomogeneous_X ℂ (Sum.elim w Fin.elim0) (Sum.inl i), ?_⟩
  change Ideal.Quotient.mk (stab I 0) (rename Sum.inl (X i)) = _
  rw [rename_X]

end UnionCorr.KTT
