import StanleyConj.MacdonaldFlowCone
import StanleyConj.GenLinearCone

/-!
# Weight spaces of the degree-one generators

For a homogeneous quotient with all coordinates of ordinary
degree one, the span of the coordinates of a given plane weight
is intrinsic to the refined graded algebra. We will compare
these dimensions before and after adjoining the frame variables.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


variable {σ τ : Type} [Fintype σ] [Fintype τ]

/-- An index of an ambient coordinate with prescribed plane weight d.
Two different indices give two slots even when their weights coincide.
The cardinality of this subtype is the available multiplicity in
`presentation_of_bound`. -/
abbrev Slot (w : σ → Weight) (d : Weight) := {i : σ // w i = d}

/-- Coordinate class in the quotient by the given ideal. -/
def coord (I : Ideal (MvPolynomial σ ℂ)) (i : σ) : MvPolynomial σ ℂ ⧸ I :=
  Ideal.Quotient.mk I (X i)

/-- The complex span in the quotient by I of the coordinate classes with
plane weight d. When the variables have ordinary degree one and I is
homogeneous for the refined grading, this is the entire component of
weight `addDeg d`. A linear equation in I can identify classes of
different slots of weight d. -/
def piece (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ)) (d : Weight) :=
  Submodule.span ℂ (Set.range fun i : Slot w d => coord I i.val)

/-- Dimension of `piece w I d`. It counts independent degree-one classes
of weight d after imposing the linear relations. This is the number
to compare with the available slots of that weight in a proposed
presentation. A bound only on the sum of these dimensions would lose
the torus grading. -/
def number (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ)) (d : Weight) : ℕ :=
  Module.finrank ℂ (piece w I d)

variable {w : σ → Weight} {v : τ → Weight} {I : Ideal (MvPolynomial σ ℂ)}
    {J : Ideal (MvPolynomial τ ℂ)} {d : Weight}

/-- For a finite ambient coordinate set, each plane weight has only
finitely many slots. Their images span `piece w I d` even if the ideal
imposes relations between the images. -/
instance piece_finite : Module.Finite ℂ (piece w I d) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

omit [Fintype σ] in
/-- A coordinate is a generator in its own plane weight. -/
theorem coord_mem (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ)) (i : σ) :
    coord I i ∈ piece w I (w i) :=
  Submodule.subset_span ⟨⟨i,rfl⟩,rfl⟩

omit [Fintype σ] in
/-- The span of the linear coordinates in weight d consists of
classes represented by homogeneous polynomials of refined weight
d plus one unit of total degree. -/
theorem exists_representative {x : MvPolynomial σ ℂ ⧸ I} (hx : x ∈ piece w I d) :
    ∃ f : MvPolynomial σ ℂ, IsWeightedHomogeneous (addDeg ∘ w) f (addDeg d) ∧
      x = Ideal.Quotient.mk I f := by
  have hi : piece w I d ≤
      (gradedPiece (addDeg ∘ w) (addDeg d)).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨X i.val,?_,rfl⟩
    change IsWeightedHomogeneous _ _ _
    simpa only [Function.comp_apply,i.property] using isWeightedHomogeneous_X ℂ (addDeg ∘ w) i.val
  obtain ⟨f,hf,he⟩ := hi hx
  exact ⟨f,hf,he.symm⟩

omit [Fintype σ] in
/-- Evaluating the degree coordinate recovers the ordinary monomial
degree. All the original weights are plane weights. -/
theorem degree_weight (hw : ∀ i, w i .deg = 0) (a : σ →₀ ℕ) :
    Finsupp.weight (addDeg ∘ w) a .deg = a.degree := by
  simp [Finsupp.weight_apply,Finsupp.sum,Finsupp.degree_apply,addDeg,hw]

/-- A refined homogeneous representative of degree one is a linear
combination of exactly the allowed coordinates. -/
theorem mk_mem (hw : ∀ i, w i .deg = 0) (hd : d .deg = 0)
    (I : Ideal (MvPolynomial σ ℂ)) {f : MvPolynomial σ ℂ}
    (hf : IsWeightedHomogeneous (addDeg ∘ w) f (addDeg d)) :
    Ideal.Quotient.mk I f ∈ piece w I d := by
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
/-- A quotient isomorphism that preserves the refined weights of coordinate
classes gives a multiplicity inequality in the forward direction.
The representatives of the images have ordinary degree one, so each
lies in the target span of the same plane weight. Equivariance of the
inverse is unnecessary for this bound. -/
theorem number_le_of_equivariant (hw : ∀ i, w i .deg = 0) (hv : ∀ i, v i .deg = 0)
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J))
    (he : IsEquivariant (addDeg ∘ w) (addDeg ∘ v) e) (d : Weight) :
    number w I d ≤ number v J d := by
  have hm : (piece w I d).map e.toLinearEquiv.toLinearMap ≤ piece v J d := by
    rw [piece,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    obtain ⟨f,hf,h⟩ := he i.val
    change e (Ideal.Quotient.mk I (X i.val)) ∈ _
    rw [h]
    have hm := mk_mem hv (hw i.val) J hf
    rw [i.property] at hm
    exact hm
  exact le_trans (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap e.injective (piece w I d)).finrank_eq.le
    (Submodule.finrank_mono hm)

end MacdonaldFlow.Cone.Generators
