import StanleyConj.MacdonaldFlowGeneratorSpace

/-!
# Choosing a graded presentation from multiplicity bounds

A plane weight may occur on several ambient coordinates. For each
weight we put a basis of its degree-one piece into the available
slots, and set all surplus coordinates to zero. The kernel gives
the scheme-theoretic equations in the new ambient space.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


variable {σ τ : Type} [Fintype σ] [Fintype τ]
    {w : σ → Weight} {v : τ → Weight} {I : Ideal (MvPolynomial σ ℂ)}
    {J : Ideal (MvPolynomial τ ℂ)}

/-- For an algebra isomorphism that preserves refined degrees, homogeneity
of the target ideal implies homogeneity of the source ideal and gradedness
of the inverse. Extract a homogeneous preimage for each target coordinate.
Applied to the quotient by the kernel of the new presentation, this
gives both the ideal condition and the return map in `Presentation`. -/
theorem graded_inverse (hw : ∀ i, w i .deg = 0) (hv : ∀ i, v i .deg = 0)
    (hJ : IsHomogeneousIdeal (addDeg ∘ v) J)
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J))
    (he : IsEquivariant (addDeg ∘ w) (addDeg ∘ v) e) :
    IsHomogeneousIdeal (addDeg ∘ w) I ∧
      IsEquivariant (addDeg ∘ v) (addDeg ∘ w) e.symm := by
  have hn {α : Type} {u : α → Weight} (h : ∀ i, u i .deg = 0) (i : α) :
      (addDeg ∘ u) i ≠ 0 := by
    intro hh
    simpa [addDeg,h] using congrArg (fun t : Weight => t .deg) hh
  obtain ⟨hI,Φ,Ψ,_,hΨ,_,_,_,_,_,hi,hf⟩ :=
    StairTC.exists_maps_of_equiv _ _ (hn hw) (hn hv) I J hJ e he
  refine ⟨hI,fun j => ⟨Ψ (X j),hΨ j,?_⟩⟩
  apply e.injective
  rw [AlgEquiv.apply_symm_apply,← hf,eq_comm,Ideal.Quotient.eq]
  exact hi _

/-- Suppose the coordinate system v has at least `number w I d` slots
in every plane weight d. Choose a basis of each span of classes,
inject its indices into the slots of that weight and send the unused
slots to zero. The resulting family spans all original coordinate
classes even if some weight occurs more often than necessary. -/
theorem choose_slots (h : ∀ d, number w I d ≤ Fintype.card (Slot v d)) :
    ∃ y : τ → MvPolynomial σ ℂ ⧸ I,
      (∀ j, y j ∈ piece w I (v j)) ∧
        ∀ i, coord I i ∈ Submodule.span ℂ (Set.range y) := by
  have hm (d : Weight) : Nonempty (Fin (number w I d) ↪ Slot v d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h d)
  let a (d : Weight) := Classical.choice (hm d)
  let b (d : Weight) : Module.Basis (Fin (number w I d)) ℂ (piece w I d) :=
    Module.finBasis ℂ _
  let f (d : Weight) : Slot v d → piece w I d :=
    Function.extend (a d) (b d) 0
  let y (j : τ) := (f (v j) ⟨j,rfl⟩).val
  refine ⟨y,fun j => (f (v j) ⟨j,rfl⟩).property,fun i => ?_⟩
  have he (d : Weight) (j : Slot v d) : (f d j).val = y j.val := by
    obtain ⟨j,rfl⟩ := j
    rfl
  have hh (d : Weight) :
      ⊤ ≤ (Submodule.span ℂ (Set.range y)).comap (piece w I d).subtype := by
    rw [← (b d).span_eq,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    apply Submodule.subset_span
    refine ⟨(a d j).val, ?_⟩
    rw [← he d (a d j)]
    simp [f, (a d).injective.extend_apply]
  exact hh (w i) (Submodule.mem_top (x := (⟨_,coord_mem w I i⟩ : piece w I (w i))))

omit [Fintype σ] [Fintype τ] in
/-- Linear spanning of the original coordinates suffices to generate
the quotient as an algebra. -/
theorem surjective_of_span {y : τ → MvPolynomial σ ℂ ⧸ I}
    (hy : ∀ i, coord I i ∈ Submodule.span ℂ (Set.range y)) :
    Function.Surjective (aeval y : MvPolynomial τ ℂ →ₐ[ℂ] _) := by
  let φ : MvPolynomial τ ℂ →ₐ[ℂ] _ := aeval y
  have hi : Submodule.span ℂ (Set.range y) ≤ φ.range.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨X i,aeval_X y i⟩
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk I p ∈ φ.range
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c,by simp [φ,show C c = algebraMap ℂ (MvPolynomial σ ℂ) c from rfl]⟩
  | add p q hp hq => rw [map_add]; exact φ.range.add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact φ.range.mul_mem hp (hi (hy i))

/-- Given two systems w and v of plane weights, assume that I is homogeneous
after adjoining ordinary degree to w. If each weight d occurs among
the v-coordinates at least as often as the dimension of `piece w I d`,
the ring modulo I has a presentation by v-coordinates.

Map the new polynomial ring onto the old quotient using `choose_slots`.
Its kernel J defines the new scheme. The quotient isomorphism preserves
the plane grading and ordinary degree in both directions. This construction
allows linear relations and uses the whole ideal, including any nilpotent
structure in the quotient. -/
theorem presentation_of_bound (hw : ∀ i, w i .deg = 0) (hv : ∀ i, v i .deg = 0)
    (hI : IsHomogeneousIdeal (addDeg ∘ w) I)
    (h : ∀ d, number w I d ≤ Fintype.card (Slot v d)) :
    ∃ (J : Ideal (MvPolynomial τ ℂ))
      (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)),
      IsHomogeneousIdeal (addDeg ∘ v) J ∧
        IsEquivariant (addDeg ∘ w) (addDeg ∘ v) e ∧
        IsEquivariant (addDeg ∘ v) (addDeg ∘ w) e.symm := by
  obtain ⟨y,hm,hy⟩ := choose_slots h
  let φ : MvPolynomial τ ℂ →ₐ[ℂ] _ := aeval y
  have hφ : Function.Surjective φ := surjective_of_span hy
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  have he : IsEquivariant (addDeg ∘ v) (addDeg ∘ w) e := by
    intro j
    obtain ⟨f,hf,hj⟩ := exists_representative (hm j)
    refine ⟨f,hf,?_⟩
    rw [← hj,show e _ = φ (X j) from Ideal.quotientKerAlgEquivOfSurjective_mk hφ (X j)]
    exact aeval_X y j
  obtain ⟨hJ,hf⟩ := graded_inverse hv hw hI e he
  exact ⟨_,e.symm,hJ,hf,he⟩

end MacdonaldFlow.Cone.Generators
