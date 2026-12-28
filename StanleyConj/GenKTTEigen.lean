import StanleyConj.GenKTTInfWeight
import StanleyConj.GenKTTGrading

/-!
# Simultaneous plane weights of linear representatives

Let `I` be a homogeneous ideal and let the class of a linear form be a weight vector for the
horizontal and for the vertical scaling of the quotient by `I`. This file proves that the class is
represented by a linear form that is itself a weight vector, with the same weights. If `I`
contains linear equations, the given form need not have this property. The proof projects the form
to its vertical weight and then to its horizontal weight. The second projection is defined on
classes because `I` is homogeneous. The result is used for the coordinates of (1) in
`notes/geometric_ktt/gktt_weights.md`, §1.
-/

namespace UnionCorr.KTT

open MvPolynomial Geo

variable {σ : Type}

/-- The eigenvalue equation on the classes of the variables identifies
the polynomial with its weight-`k` component in the quotient. This part
holds for every ideal, even if the scaling does not preserve the ideal. -/
private theorem mk_weight_component (v : σ → ℤ) (I : Ideal (MvPolynomial σ ℂ))
    (f : MvPolynomial σ ℂ) (k : ℤ)
    (h : ∀ c : ℂˣ, aeval (fun i => (↑(c ^ v i) : ℂ) • Ideal.Quotient.mk I (X i)) f =
      (↑(c ^ k) : ℂ) • Ideal.Quotient.mk I f) :
    Ideal.Quotient.mk I (weightedHomogeneousComponent v k f) = Ideal.Quotient.mk I f := by
  have he := InfMap.aeval_weight_component v (Ideal.Quotient.mkₐ ℂ I ∘ X) f k
    (Ideal.Quotient.mk I f) (by
      intro c
      simp only [← Algebra.smul_def]
      exact h c)
  rw [← aeval_unique] at he
  exact he

/-- Reading one coordinate of a monomial's plane weight is the same
as computing its weight from that coordinate of every variable. -/
private theorem weight_axis (w : σ → PlaneDegree) (b : TBasis) (d : σ →₀ ℕ) :
    Finsupp.weight (fun i => w i b) d = Finsupp.weight w d b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.nsmul_apply]

variable [Fintype σ] [DecidableEq σ]

/-- Projection onto a single horizontal weight preserves the ideal
because the horizontal grading is a coarsening of the full grading. -/
private theorem horizontal_component_mem {w : σ → PlaneDegree}
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I)
    {f : MvPolynomial σ ℂ} (hf : f ∈ I) (k : ℤ) :
    weightedHomogeneousComponent (fun i => w i .e1) k f ∈ I := by
  let ρ : PlaneDegree →+ PlaneDegree :=
    (Finsupp.singleAddHom TBasis.e1).comp (Finsupp.applyAddHom TBasis.e1)
  have he : weightedHomogeneousComponent (fun i => w i .e1) k f =
      weightedHomogeneousComponent (fun i => ρ (w i)) (Finsupp.single .e1 k) f := by
    ext d
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent,
      StairTC.weight_comp, weight_axis]
    simp [ρ, (Finsupp.single_injective TBasis.e1).eq_iff]
  rw [he]
  exact StairTC.isHomogeneousIdeal_comp w ρ I hI f hf _

/-- Let `I` be homogeneous for weights in which every variable has dilation degree one. Suppose
the class of a linear form `f` has weight `k` under horizontal scaling and weight `l` under
vertical scaling, as expressed by `hv` and `hu`. Then the class is represented by a polynomial
that is homogeneous of weight `(k, l, 1)`. -/
theorem homogeneous_representative (w : σ → PlaneDegree) (hw : ∀ i, w i .deg = 1)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I)
    (f : MvPolynomial σ ℂ) (hf : f.IsHomogeneous 1) (k l : ℤ)
    (hv : ∀ c : ℂˣ, aeval (fun i => (↑(c ^ w i .e1) : ℂ) • Ideal.Quotient.mk I (X i)) f =
      (↑(c ^ k) : ℂ) • Ideal.Quotient.mk I f)
    (hu : ∀ c : ℂˣ, aeval (fun i => (↑(c ^ w i .e2) : ℂ) • Ideal.Quotient.mk I (X i)) f =
      (↑(c ^ l) : ℂ) • Ideal.Quotient.mk I f) :
    ∃ g : MvPolynomial σ ℂ, g.IsWeightedHomogeneous w (wt2 k l + Finsupp.single .deg 1) ∧
      Ideal.Quotient.mk I g = Ideal.Quotient.mk I f := by
  let v := fun i => w i .e1
  let u := fun i => w i .e2
  refine ⟨weightedHomogeneousComponent v k (weightedHomogeneousComponent u l f), ?_, ?_⟩
  · intro d hd
    have hm := mem_support_iff.mpr hd
    rw [support_weightedHomogeneousComponent, Finset.mem_filter,
      support_weightedHomogeneousComponent, Finset.mem_filter] at hm
    have h₁ : Finsupp.weight w d .e1 = k := (weight_axis w .e1 d).symm.trans hm.2
    have h₂ : Finsupp.weight w d .e2 = l := (weight_axis w .e2 d).symm.trans hm.1.2
    have hd₁ := StairTC.degree_eq_of_isHomogeneous hf (mem_support_iff.mp hm.1.1)
    ext b
    cases b <;> simp [wt2, h₁, h₂, degree_weight hw, hd₁]
  · have hu' := Ideal.Quotient.eq.mp (mk_weight_component u I f l hu)
    have he := horizontal_component_mem hI hu' k
    rw [map_sub] at he
    exact (Ideal.Quotient.eq.mpr he).trans (mk_weight_component v I f k hv)

end UnionCorr.KTT
