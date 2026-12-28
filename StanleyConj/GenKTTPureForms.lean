import StanleyConj.GenKTTAxisSeparation
import StanleyConj.GenKTTAmbientHorizontal
import StanleyConj.GenKTTBasisPartition

/-!
# A basis of simultaneous weight vectors respecting the two children

This file constructs a basis of the linear forms on the cone of the parent in which each member is
a weight vector and corresponds to a weight vector of one child. The proof shifts the vertical
weights of the second child as in `GenKTTAxisSeparation` and applies the conjugacy of
`GenKTTHorizontalWeights` to the shifted grading. Each resulting linear form involves one child
only. The shift is then undone. The linear equations of the cone in the ambient space are added
later, in `GenKTTJoinBasis`.
-/

noncomputable section
namespace UnionCorr.KTT
open MvPolynomial Geo

variable {σ τ υ : Type} {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}

/-- The element `x` of the first ring is a weight vector that corresponds to a weight vector of
one child. The map `ι` includes the variables of that child, with weights `w`, in the variables
of the second ring. The element `x` is represented by a polynomial of weight `(r, s, 1)`. Its
image `e x` is represented by a polynomial of weight `(r, t, 1)` in the variables of the child
alone. The horizontal weights agree. -/
def PureForm (v : σ → PlaneDegree) (w : υ → PlaneDegree)
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)) (ι : υ → τ)
    (x : MvPolynomial σ ℂ ⧸ I) : Prop :=
  ∃ (r s t : ℤ) (p : MvPolynomial υ ℂ),
    (∃ f : MvPolynomial σ ℂ, f.IsWeightedHomogeneous v (linearWeight r s) ∧
      Ideal.Quotient.mk I f = x) ∧ p.IsWeightedHomogeneous w (linearWeight r t) ∧
      e x = Ideal.Quotient.mk J (rename ι p)

/-- A quotient isomorphism is linear if it sends a family spanning the linear forms to linear
forms. -/
theorem linear_of_span {e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)}
    (x : υ → MvPolynomial σ ℂ ⧸ I) (hx : Submodule.span ℂ (Set.range x) = linearForms I)
    (hy : ∀ i, e (x i) ∈ linearForms J) : IsLinearIso e := by
  have h : linearForms I ≤ (linearForms J).comap e.toLinearEquiv.toLinearMap := by
    rw [← hx,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hy i
  intro i
  have hi : e (Ideal.Quotient.mk I (X i)) ∈ linearForms J := h (Submodule.subset_span ⟨i,rfl⟩)
  obtain ⟨f,hf,he⟩ := mem_linearForms_iff.mp hi
  exact ⟨f,hf,he.symm⟩

variable {T A B : Triple}

/-- Let the rows of `T` be the rows of `A` and `B` together. Suppose `A` and `B` have matching
sizes and monomial points on their union correspondences, and that the tangent dimension of `T`
is the sum of those of `A` and `B`. For any ambient coordinates of the three triples there are
a linear isomorphism `e` from the cone ring of `T` to the ring of the product of the cones of
`A` and `B` and a basis of the linear forms of the first ring, made up of two finite families
`a` and `b`. Each `a i` corresponds under `e` to a weight vector in the variables of `A`, and
each `b j` to one in the variables of `B`, in the sense of `PureForm`. -/
theorem RowUnion.pureForms (h : RowUnion T [A,B]) (ha : A.onUnionOfSize)
    (hb : B.onUnionOfSize) (ht : T.tangentDim = A.tangentDim + B.tangentDim)
    (P : Ambient T) (Q : Ambient A) (R : Ambient B) :
    ∃ (e : (MvPolynomial P.Coord ℂ ⧸ P.coneIdeal) ≃ₐ[ℂ]
      (MvPolynomial (Q.Coord ⊕ R.Coord) ℂ ⧸ prodIdeal Q.coneIdeal R.coneIdeal))
      (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
      (a : ι → MvPolynomial P.Coord ℂ ⧸ P.coneIdeal)
      (b : κ → MvPolynomial P.Coord ℂ ⧸ P.coneIdeal),
      IsLinearIso e ∧ (∀ i, PureForm P.weight Q.weight e Sum.inl (a i)) ∧
        (∀ j, PureForm P.weight R.weight e Sum.inr (b j)) ∧
        LinearIndependent ℂ (Sum.elim a b) ∧
        Submodule.span ℂ (Set.range (Sum.elim a b)) = linearForms P.coneIdeal := by
  obtain ⟨f,hf⟩ := h.ambientProduct ha hb ht P Q R
  obtain ⟨d,hd⟩ := exists_separating_shift Q.weight R.weight R.degree
  let w := Sum.elim Q.weight (fun j => verticalShift d (R.weight j))
  have hw : ∀ i, w i .deg = 1 := by
    rintro (i|j)
    · exact Q.degree i
    · simp [w,verticalShift,R.degree]
  have hJ : IsHomogeneousIdeal w (prodIdeal Q.coneIdeal R.coneIdeal) :=
    isHomogeneousIdeal_prodIdeal _ _ _ _ Q.homogeneous
      (StairTC.isHomogeneousIdeal_comp _ (verticalShift d) _ R.homogeneous)
  have hhor : (fun i => w i .e1) =
      Sum.elim (fun i => Q.weight i .e1) (fun j => R.weight j .e1) := by
    funext i
    cases i <;> simp [w,verticalShift]
  rw [← hhor] at hf
  obtain ⟨e,n,x,r,s,t,hx,hy⟩ := hf.jointWeights P.homogeneous hJ hw
  have hp (i : Fin n) : PureForm P.weight Q.weight e Sum.inl (x i) ∨
      PureForm P.weight R.weight e Sum.inr (x i) := by
    obtain ⟨hz,hr,hs,hr',ht'⟩ := hy i
    have hm : x i ∈ linearForms P.coneIdeal := hx.le (Submodule.subset_span ⟨i,rfl⟩)
    have hu : ∃ g : MvPolynomial P.Coord ℂ, g.IsWeightedHomogeneous P.weight
        (linearWeight (r i) (s i)) ∧ Ideal.Quotient.mk P.coneIdeal g = x i := by
      obtain ⟨g,hg,he⟩ := mem_linearForms_iff.mp hm
      rw [← he] at hr hs ⊢
      exact homogeneous_representative_of_quotientScale P.degree P.homogeneous hg hr hs
    obtain ⟨g,hg,he⟩ := mem_linearForms_iff.mp hz
    rw [← he] at hr' ht'
    obtain ⟨u,hu',he'⟩ := homogeneous_representative_of_quotientScale hw hJ hg hr' ht'
    rcases linearWeight_pure Q.degree R.degree hd hu' with ⟨p,hp,h⟩ | ⟨q,hq,h⟩
    · exact Or.inl ⟨_,_,_,p,hu,hp,by rw [← h,he',he]⟩
    · exact Or.inr ⟨_,_,_,q,hu,hq,by rw [← h,he',he]⟩
  obtain ⟨ι,κ,i₁,i₂,a,b,ha',hb',hl,hs⟩ := partition_basis x _ _ hp
  exact ⟨e,ι,κ,i₁,i₂,a,b,linear_of_span x hx (fun i => (hy i).1),ha',hb',hl,hs.trans hx⟩

end UnionCorr.KTT
