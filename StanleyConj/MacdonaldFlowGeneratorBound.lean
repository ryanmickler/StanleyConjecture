import StanleyConj.MacdonaldFlowGeneratorSpace

/-!
# A graded presentation from bounds on the multiplicities

This module proves `MacdonaldFlow.Cone.Generators.presentation_of_bound`.
Let ℂ[x]/I be a quotient whose coordinates have plane weights w and
ordinary degree one, with I homogeneous. If a second coordinate system
with plane weights v has, for every plane weight d, at least as many
coordinates of weight d as the degree-one multiplicity of d in ℂ[x]/I,
then ℂ[x]/I is isomorphic to a
quotient ℂ[y]/J of the polynomial ring in the new coordinates, with J
homogeneous and the isomorphism and its inverse preserving refined
weights. For each weight d, a basis of the degree-one piece of weight d is
assigned to coordinates of weight d, and the remaining coordinates of
weight d are sent to zero (`choose_slots`). The ideal J is the kernel of the
resulting surjection ℂ[y] → ℂ[x]/I. The construction uses the whole ideal
I, without passing to its radical.

This is the last step of the construction of a graded presentation of the
union tangent cone in the ambient space 𝒱_s
(`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation", item 5). The bounds on the
multiplicities are proved in `MacdonaldFlowGeneratorMultiplicity`.

## Sources

`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation".
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


variable {σ τ : Type} [Fintype σ] [Fintype τ]
    {w : σ → Weight} {v : τ → Weight} {I : Ideal (MvPolynomial σ ℂ)}
    {J : Ideal (MvPolynomial τ ℂ)}

/-- Let w and v be plane weights and e : ℂ[x]/I ≃ ℂ[y]/J a ℂ-algebra
isomorphism that sends each coordinate class to the class of a polynomial
of the same refined weight. If J is homogeneous, then I is homogeneous
and the inverse of e also sends each coordinate class to the class of a
polynomial of the same refined weight. In `presentation_of_bound` this
gives the homogeneity of the kernel and the equivariance of the inverse
map. -/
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

/-- If for every plane weight d the coordinate system v has at least as many
slots of weight d as the degree-one multiplicity of d in ℂ[x]/I, there is a
family y of classes in ℂ[x]/I, indexed by the v-coordinates, such that
y_j lies in the span of the coordinate classes of weight v_j for every j,
and every coordinate class of ℂ[x]/I lies in the span of the y_j. The
family is obtained by assigning, for each d, a basis of the span of the
coordinate classes of weight d to slots of weight d and sending the other
slots to zero. -/
theorem choose_slots (h : ∀ d, weightMultiplicity w I d ≤ Fintype.card (Slot v d)) :
    ∃ y : τ → MvPolynomial σ ℂ ⧸ I,
      (∀ j, y j ∈ weightSpan w I (v j)) ∧
        ∀ i, coord I i ∈ Submodule.span ℂ (Set.range y) := by
  have hm (d : Weight) : Nonempty (Fin (weightMultiplicity w I d) ↪ Slot v d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h d)
  let a (d : Weight) := Classical.choice (hm d)
  let b (d : Weight) : Module.Basis (Fin (weightMultiplicity w I d)) ℂ (weightSpan w I d) :=
    Module.finBasis ℂ _
  let f (d : Weight) : Slot v d → weightSpan w I d :=
    Function.extend (a d) (b d) 0
  let y (j : τ) := (f (v j) ⟨j,rfl⟩).val
  refine ⟨y,fun j => (f (v j) ⟨j,rfl⟩).property,fun i => ?_⟩
  have he (d : Weight) (j : Slot v d) : (f d j).val = y j.val := by
    obtain ⟨j,rfl⟩ := j
    rfl
  have hh (d : Weight) :
      ⊤ ≤ (Submodule.span ℂ (Set.range y)).comap (weightSpan w I d).subtype := by
    rw [← (b d).span_eq,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    apply Submodule.subset_span
    refine ⟨(a d j).val, ?_⟩
    rw [← he d (a d j)]
    simp [f, (a d).injective.extend_apply]
  exact hh (w i) (Submodule.mem_top (x := (⟨_,coord_mem w I i⟩ : weightSpan w I (w i))))

omit [Fintype σ] [Fintype τ] in
/-- If every coordinate class of ℂ[x]/I lies in the linear span of the family y,
then the algebra map from the polynomial ring in the y-variables to ℂ[x]/I
that sends each variable to y_j is surjective. -/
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

/-- Let w and v be plane weights on finite coordinate sets and let I be
homogeneous for the refined weights of w. If every plane weight d has at
least as many slots among the v-coordinates as its degree-one multiplicity
in ℂ[x]/I, then there are an ideal J homogeneous for the refined weights
of v and a ℂ-algebra isomorphism
e : ℂ[x]/I ≃ ℂ[y]/J such that e and its inverse send each coordinate class
to the class of a polynomial of the same refined weight.

The ideal J is the kernel of the surjection given by `choose_slots` and
`surjective_of_span`. The construction allows linear relations in I and
uses the whole ideal, including nilpotent elements of the quotient. Item 5
of the section "Constructing the presentation" of `lean_formalization.md`
applies this to the union tangent cone. -/
theorem presentation_of_bound (hw : ∀ i, w i .deg = 0) (hv : ∀ i, v i .deg = 0)
    (hI : IsHomogeneousIdeal (addDeg ∘ w) I)
    (h : ∀ d, weightMultiplicity w I d ≤ Fintype.card (Slot v d)) :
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
