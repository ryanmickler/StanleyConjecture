import StanleyConj.MacdonaldFlowCone
import StanleyConj.GenLinearCone

/-!
# Multiplicities of the degree-one generators of a graded quotient

This module defines the multiplicity of a plane weight d among the
degree-one generators of a quotient ring ℂ[x_i : i ∈ σ]/I, in which the
coordinate x_i has plane weight w_i and ordinary degree one. It is the
dimension of the span of the classes of the coordinates of weight d
(`MacdonaldFlow.Cone.Generators.weightMultiplicity`). When I is homogeneous for plane
weight and ordinary degree, this span is the whole graded piece of the
quotient of weight d in ordinary degree one (`mk_mem`), so the multiplicity
depends only on the graded algebra. The main result,
`MacdonaldFlow.Cone.Generators.weightMultiplicity_le_of_equivariant`, proves that an
isomorphism of quotients that preserves the refined weights of the
coordinates cannot decrease these multiplicities.

The multiplicities are the first step of the construction of a graded
presentation of the union tangent cone in the ambient space 𝒱_s
(`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation", item 1). `MacdonaldFlowGeneratorBound`
turns bounds on them into a presentation.

## Notation

A weight (`MacdonaldFlow.Weight`) has a component for each of the two plane
characters and one for ordinary degree. A *plane weight* is a weight with
degree component zero. The *refined weight* of a coordinate x_i is its
plane weight w_i with ordinary degree one (`addDeg`).

## Sources

`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation".
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


variable {σ τ : Type} [Fintype σ] [Fintype τ]

/-- The slots of plane weight d: the indices i with w_i = d. Different
indices are different slots, even when they have the same weight.
`presentation_of_bound` requires the number of slots of weight d to be at
least the degree-one multiplicity of d. -/
abbrev Slot (w : σ → Weight) (d : Weight) := {i : σ // w i = d}

/-- The class of the coordinate x_i in the quotient by I. -/
def coord (I : Ideal (MvPolynomial σ ℂ)) (i : σ) : MvPolynomial σ ℂ ⧸ I :=
  Ideal.Quotient.mk I (X i)

/-- The complex span of the classes, in the quotient by I, of the coordinates of
plane weight d. For a homogeneous ideal and plane weights it consists of
the classes of the homogeneous polynomials of plane weight d and ordinary
degree one (`exists_representative`, `mk_mem`). A linear equation in I can make the
classes of different slots of weight d dependent. -/
def weightSpan (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ)) (d : Weight) :=
  Submodule.span ℂ (Set.range fun i : Slot w d => coord I i.val)

/-- The multiplicity of the plane weight d among the degree-one generators of
the quotient by I: the dimension of the span of the classes of the
coordinates of weight d. It is compared with the
number of slots of weight d in a proposed presentation, one weight at a
time. -/
def weightMultiplicity (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ)) (d : Weight) : ℕ :=
  Module.finrank ℂ (weightSpan w I d)

variable {w : σ → Weight} {v : τ → Weight} {I : Ideal (MvPolynomial σ ℂ)}
    {J : Ideal (MvPolynomial τ ℂ)} {d : Weight}

/-- The span of the coordinate classes of weight d is finite-dimensional, since
it is spanned by the classes of the finitely many coordinates of weight d. -/
instance weightSpan_finite : Module.Finite ℂ (weightSpan w I d) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

omit [Fintype σ] in
/-- The class of x_i lies in the span of the coordinate classes of its own
weight w_i. -/
theorem coord_mem (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ)) (i : σ) :
    coord I i ∈ weightSpan w I (w i) :=
  Submodule.subset_span ⟨⟨i,rfl⟩,rfl⟩

omit [Fintype σ] in
/-- Every element of the span of the coordinate classes of weight d is the
class of a polynomial that is homogeneous of plane weight d and ordinary
degree one. -/
theorem exists_representative {x : MvPolynomial σ ℂ ⧸ I} (hx : x ∈ weightSpan w I d) :
    ∃ f : MvPolynomial σ ℂ, IsWeightedHomogeneous (addDeg ∘ w) f (addDeg d) ∧
      x = Ideal.Quotient.mk I f := by
  have hi : weightSpan w I d ≤
      (gradedPiece (addDeg ∘ w) (addDeg d)).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨X i.val,?_,rfl⟩
    change IsWeightedHomogeneous _ _ _
    simpa only [Function.comp_apply,i.property] using isWeightedHomogeneous_X ℂ (addDeg ∘ w) i.val
  obtain ⟨f,hf,he⟩ := hi hx
  exact ⟨f,hf,he.symm⟩

omit [Fintype σ] in
/-- If every w_i is a plane weight, the degree component of the refined weight
of a monomial is its ordinary degree. -/
theorem degree_weight (hw : ∀ i, w i .deg = 0) (a : σ →₀ ℕ) :
    Finsupp.weight (addDeg ∘ w) a .deg = a.degree := by
  simp [Finsupp.weight_apply,Finsupp.sum,Finsupp.degree_apply,addDeg,hw]

/-- If the w_i and d are plane weights and f is homogeneous of plane weight d
and ordinary degree one, then f is a linear form in the coordinates of
weight d, so its class lies in the span of their classes. -/
theorem mk_mem (hw : ∀ i, w i .deg = 0) (hd : d .deg = 0)
    (I : Ideal (MvPolynomial σ ℂ)) {f : MvPolynomial σ ℂ}
    (hf : IsWeightedHomogeneous (addDeg ∘ w) f (addDeg d)) :
    Ideal.Quotient.mk I f ∈ weightSpan w I d := by
  have hh : f.IsHomogeneous 1 := by
    intro a ha
    have he := congrArg (fun b : Weight => b .deg) (hf ha)
    simp [degree_weight hw,addDeg,hd,Finsupp.degree_eq_weight_one] at he
    exact he
  rw [LinCone.eq_sum_of_isHomogeneous_one hh,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : coeff (Finsupp.single i 1) f = 0
  · simp [hi]
  have he : w i = d := by simpa [Finsupp.weight_single,addDeg] using hf hi
  rw [← he,C_mul',← Ideal.Quotient.mkₐ_eq_mk ℂ,map_smul]
  exact Submodule.smul_mem _ _ (coord_mem w I i)

omit [Fintype σ] in
/-- Let w and v be plane weights on two coordinate sets and let
e : ℂ[x]/I ≃ ℂ[y]/J be a ℂ-algebra isomorphism that sends each coordinate
class to the class of a polynomial of the same refined weight. Then for
every plane weight d, the degree-one multiplicity of d in ℂ[x]/I is at most
that in ℂ[y]/J. The image of a
coordinate of weight d is the class of a linear form in the coordinates of
weight d (`mk_mem`). No hypothesis on the inverse of e is needed. -/
theorem weightMultiplicity_le_of_equivariant (hw : ∀ i, w i .deg = 0) (hv : ∀ i, v i .deg = 0)
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J))
    (he : IsEquivariant (addDeg ∘ w) (addDeg ∘ v) e) (d : Weight) :
    weightMultiplicity w I d ≤ weightMultiplicity v J d := by
  have hm : (weightSpan w I d).map e.toLinearEquiv.toLinearMap ≤ weightSpan v J d := by
    rw [weightSpan,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    obtain ⟨f,hf,h⟩ := he i.val
    change e (Ideal.Quotient.mk I (X i.val)) ∈ _
    rw [h]
    have hm := mk_mem hv (hw i.val) J hf
    rw [i.property] at hm
    exact hm
  exact le_trans (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap e.injective (weightSpan w I d)).finrank_eq.le
    (Submodule.finrank_mono hm)

end MacdonaldFlow.Cone.Generators
