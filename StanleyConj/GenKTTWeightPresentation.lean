import StanleyConj.GenKTTQuotientScale
import StanleyConj.GenKTTLinearForms
import StanleyConj.GenKTTCommonPresentation

/-!
# Twisted equivariance from joint weights on linear forms

This file proves the conclusion of R. Mickler's Statement 1.2(c) in `ktt_tangent_cones_note.tex`
(unpublished, 8 December 2026) from a family of linear forms with joint weights, as constructed in
`GenKTTHorizontalWeights`. Evaluation at the family presents the cone ring of the parent as a
quotient of a polynomial ring with one variable for each member. The weights of the parent and of
the product give two gradings of this quotient, as in `notes/geometric_ktt/gktt_weights.md`, §1,
(1). The members of the family may satisfy linear relations.
-/

open MvPolynomial Geo

namespace UnionCorr.KTT

/-- A linear form of joint character `(k, l)` has a representative of that
plane weight and dilation degree one, with equality oriented for `IsEquivariant`. -/
private theorem linearForm_of_jointWeights {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → PlaneDegree} {I : Ideal (MvPolynomial ι ℂ)}
    (hv : ∀ i, v i .deg = 1) (hI : IsHomogeneousIdeal v I)
    {z : MvPolynomial ι ℂ ⧸ I} (hz : z ∈ linearForms I) {k l : ℤ}
    (h₁ : ∀ c : ℂˣ, quotientScale hI .e1 c z = (↑(c ^ k) : ℂ) • z)
    (h₂ : ∀ c : ℂˣ, quotientScale hI .e2 c z = (↑(c ^ l) : ℂ) • z) :
    ∃ g : MvPolynomial ι ℂ, g.IsWeightedHomogeneous v (wt2 k l + Finsupp.single .deg 1) ∧
      z = Ideal.Quotient.mk I g := by
  obtain ⟨f, hf, rfl⟩ := mem_linearForms_iff.mp hz
  obtain ⟨g, hg, he⟩ := homogeneous_representative_of_quotientScale hv hI hf h₁ h₂
  exact ⟨g, hg, he.symm⟩

/-- Let `e` be an isomorphism from the cone ring of `T` to the ring of the product of the cones
of `A` and `B`. Suppose a finite family `x i` spans the linear forms of the cone ring of `T`,
where `x i` has horizontal weight `r i` and vertical weight `s i`, and `e (x i)` is a linear
form of horizontal weight `r i` and vertical weight `t i`. Then `TwistedStableIso T A B` holds,
which is the conclusion of Statement 1.2(c). The twist has the weights `s i - t i`. -/
theorem twistedStableIso_of_jointWeights {T A B : Triple} {n : ℕ}
    (hI : IsHomogeneousIdeal T.graded T.tc)
    (hJ : IsHomogeneousIdeal (Sum.elim A.graded B.graded) (prodIdeal A.tc B.tc))
    (e : (MvPolynomial T.V ℂ ⧸ T.tc) ≃ₐ[ℂ]
      (MvPolynomial (A.V ⊕ B.V) ℂ ⧸ prodIdeal A.tc B.tc))
    (x : Fin n → MvPolynomial T.V ℂ ⧸ T.tc) (r s t : Fin n → ℤ)
    (hx : Submodule.span ℂ (Set.range x) = linearForms T.tc)
    (hw : ∀ i, e (x i) ∈ linearForms (prodIdeal A.tc B.tc) ∧
      (∀ c : ℂˣ, quotientScale hI .e1 c (x i) = (↑(c ^ r i) : ℂ) • x i) ∧
      (∀ c : ℂˣ, quotientScale hI .e2 c (x i) = (↑(c ^ s i) : ℂ) • x i) ∧
      (∀ c : ℂˣ, quotientScale hJ .e1 c (e (x i)) = (↑(c ^ r i) : ℂ) • e (x i)) ∧
      (∀ c : ℂˣ, quotientScale hJ .e2 c (e (x i)) = (↑(c ^ t i) : ℂ) • e (x i))) :
    TwistedStableIso T A B := by
  classical
  have hs := aeval_surjective_of_linearForms_le x hx.ge
  let φ := Ideal.quotientKerAlgEquivOfSurjective hs
  have hφ (i : Fin n) : φ (Ideal.Quotient.mk _ (X i)) = x i := by
    exact (Ideal.quotientKerAlgEquivOfSurjective_mk hs (X i)).trans (aeval_X x i)
  let weight (u : Fin n → ℤ) (i : Fin n) := wt2 (r i) (u i) + Finsupp.single .deg 1
  have hdeg (u : Fin n → ℤ) (i : Fin n) : weight u i .deg = 1 := by
    simp [weight, wt2]
  refine twistedStableIso_of_commonPresentation (e := φ) (f := φ.trans e)
    (hdeg s) (hdeg t) (fun i => by simp [weight, wt2]) ?_ ?_
  · intro i
    rw [hφ]
    have hi : x i ∈ linearForms T.tc := hx.le (Submodule.subset_span (Set.mem_range_self i))
    obtain ⟨_, h₁, h₂, _, _⟩ := hw i
    exact linearForm_of_jointWeights T.graded_degree hI hi h₁ h₂
  · intro i
    rw [AlgEquiv.trans_apply, hφ]
    obtain ⟨hi, _, _, h₁, h₂⟩ := hw i
    exact linearForm_of_jointWeights (Sum.rec A.graded_degree B.graded_degree) hJ hi h₁ h₂

end UnionCorr.KTT
