import StanleyConj.MacdonaldFlowGeneratorSpace
import StanleyConj.UnionKPolyFree

/-!
# Free coordinates in the linear part of a graded quotient

A frame on the skew module introduces independent coordinates.
We count the extra degree-one generators separately in each plane
weight. In the lower bound the old ideal must vanish at the origin.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


variable {σ τ : Type} [Fintype σ] [Fintype τ]

/-- Extend the equations to a polynomial ring with extra variables. -/
abbrev extend (I : Ideal (MvPolynomial σ ℂ)) (τ : Type) :=
  I.map (rename (Sum.inl : σ → σ ⊕ τ))

/-- A weight-preserving linear map on coordinate classes gives an
upper bound on the number of generators in its image. -/
theorem number_map_le {I : Ideal (MvPolynomial σ ℂ)} {w : σ → Weight}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (f : (MvPolynomial σ ℂ ⧸ I) →ₗ[ℂ] M) (d : Weight) :
    Module.finrank ℂ ((piece w I d).map f) ≤ number w I d :=
  Submodule.finrank_map_le _ _

/-- Adjoining free variables adds at most their weight multiplicities. -/
theorem number_extend_le (w : σ → Weight) (v : τ → Weight) (I : Ideal (MvPolynomial σ ℂ))
    (d : Weight) :
    number (Sum.elim w v) (extend I τ) d ≤ number w I d + Fintype.card (Slot v d) := by
  let J := extend I τ
  let f := Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ ℂ J).comp (rename Sum.inl))
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  let M := (piece w I d).map f.toLinearMap
  let N := Submodule.span ℂ (Set.range fun j : Slot v d => coord J (.inr j.val))
  have : Module.Finite ℂ N := Module.Finite.span_of_finite _ (Set.finite_range _)
  have h : piece (Sum.elim w v) J d ≤ M ⊔ N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i|j,hi⟩,rfl⟩
    · apply Submodule.mem_sup_left
      refine ⟨coord I i,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩,?_⟩
      change Ideal.Quotient.mk J (rename Sum.inl (X i)) = _
      rw [rename_X]; rfl
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j,hi⟩,rfl⟩)
  refine (Submodule.finrank_mono h).trans ?_
  have hs := Submodule.finrank_sup_add_finrank_inf_eq M N
  exact ((Nat.le_add_right _ _).trans hs.le).trans
    (Nat.add_le_add (number_map_le (w := w) f.toLinearMap d) (finrank_range_le_card _))

omit [Fintype σ] [Fintype τ] in
/-- Extension of a point of the old quotient by arbitrary values
of the free variables. -/
def extendMap {B : Type} [CommRing B] [Algebra ℂ B] (I : Ideal (MvPolynomial σ ℂ))
    (g : MvPolynomial σ ℂ →ₐ[ℂ] B) (hg : ∀ p ∈ I, g p = 0) (y : τ → B) :
    (MvPolynomial (σ ⊕ τ) ℂ ⧸ extend I τ) →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim (fun i => g (X i)) y)) (by
    let f : MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] B := aeval (Sum.elim (fun i => g (X i)) y)
    have he : f.comp (rename Sum.inl) = g := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [f]
    suffices h : extend I τ ≤ RingHom.ker f from fun _ ha => h ha
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change (f.comp (rename Sum.inl)) p = 0
    rw [he]
    exact hg p hp)

omit [Fintype σ] [Fintype τ] in
/-- On a coordinate the extension evaluates the corresponding
branch of the two lists. -/
theorem extendMap_coord {B : Type} [CommRing B] [Algebra ℂ B] (I : Ideal (MvPolynomial σ ℂ))
    (g : MvPolynomial σ ℂ →ₐ[ℂ] B) (hg : ∀ p ∈ I, g p = 0) (y : τ → B) (i : σ ⊕ τ) :
    extendMap I g hg y (coord (extend I τ) i) = Sum.elim (fun j => g (X j)) y i :=
  aeval_X _ _

omit [Fintype σ] in
/-- At an origin of the old ideal all extra variables in the
specified weight give linearly independent classes. -/
theorem free_independent (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ p ∈ I, constantCoeff p = 0) (v : τ → Weight) (d : Weight) :
    LinearIndependent ℂ (fun j : Slot v d => coord (extend I τ) (.inr j.val)) := by
  let g : MvPolynomial σ ℂ →ₐ[ℂ] ℂ := aeval 0
  have hg : ∀ p ∈ I, g p = 0 := by
    intro p hp
    simpa [g,aeval_eq_eval,eval_zero] using hI p hp
  let L := LinearMap.pi fun j : Slot v d =>
    (extendMap I g hg (Pi.single j.val 1)).toLinearMap
  apply LinearIndependent.of_comp L
  have he : (L ∘ fun j : Slot v d => coord (extend I τ) (.inr j.val)) =
      ⇑(Pi.basisFun ℂ (Slot v d)) := by
    funext i j
    change extendMap I g hg (Pi.single j.val 1) (coord (extend I τ) (.inr i.val)) = _
    rw [extendMap_coord,Sum.elim_inr,Pi.basisFun_apply,Pi.single_apply,Pi.single_apply]
    simp [Subtype.ext_iff,eq_comm]
  rw [he]
  exact (Pi.basisFun ℂ (Slot v d)).linearIndependent

/-- At the origin the multiplicity is exactly additive. Projection
onto the original piece kills the independent frame variables. -/
theorem number_extend (w : σ → Weight) (v : τ → Weight) (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ p ∈ I, constantCoeff p = 0) (d : Weight) :
    number (Sum.elim w v) (extend I τ) d = number w I d + Fintype.card (Slot v d) := by
  apply le_antisymm (number_extend_le w v I d)
  let M := piece (Sum.elim w v) (extend I τ) d
  have hg : ∀ p ∈ I, Ideal.Quotient.mkₐ ℂ I p = 0 :=
    fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr hp
  let A := extendMap I (Ideal.Quotient.mkₐ ℂ I) hg (0 : τ → _)
  let f := A.toLinearMap.comp M.subtype
  have hr : piece w I d ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨⟨coord (extend I τ) (.inl i.val), Submodule.subset_span ⟨⟨.inl i.val,i.property⟩,rfl⟩⟩,?_⟩
    change A (coord (extend I τ) (.inl i.val)) = _
    unfold A
    rw [extendMap_coord]
    rfl
  have hk (j : Slot v d) : ∃ x : LinearMap.ker f, x.val.val = coord (extend I τ) (.inr j.val) := by
    refine ⟨⟨⟨_,Submodule.subset_span ⟨⟨.inr j.val,j.property⟩,rfl⟩⟩,?_⟩,rfl⟩
    change A (coord (extend I τ) (.inr j.val)) = 0
    unfold A
    rw [extendMap_coord]
    rfl
  choose b hb using hk
  have hi : LinearIndependent ℂ b := by
    apply LinearIndependent.of_comp (M.subtype.comp (LinearMap.ker f).subtype)
    change LinearIndependent ℂ (fun i => (b i).val.val)
    simp_rw [hb]
    exact free_independent I hI v d
  exact (Nat.add_le_add (Submodule.finrank_mono hr) hi.fintype_card_le_finrank).trans
    (LinearMap.finrank_range_add_finrank_ker f).le

end MacdonaldFlow.Cone.Generators
