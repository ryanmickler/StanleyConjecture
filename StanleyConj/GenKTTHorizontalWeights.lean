import StanleyConj.GenKTTJointAlgebra
import StanleyConj.GenKTTQuotientScale
import StanleyConj.GenKTTLinearForms

/-!
# Common coordinates for horizontally isomorphic graded cone rings

Let a horizontal isomorphism identify two graded cone rings. In the application these are the cone
ring of the parent and that of the product of its children. Each ring has its own vertical
scaling. This file changes the isomorphism so that both vertical scalings are diagonal in one
family of linear forms. The horizontal weights then agree on this family, and the two vertical
weights of each member may differ.

The proof transports the second vertical scaling to the first ring and applies
`Tori.joint_algebra`. It depends on the two cited theorems of Bruns and Gubeladze in `GenKTTTori`.
-/

noncomputable section
namespace UnionCorr.KTT
open MvPolynomial Geo

variable {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq τ]
  {v : σ → PlaneDegree} {w : τ → PlaneDegree}
  {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
  {e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)}

/-- Let `e` be a horizontal isomorphism from the quotient by `I` to the quotient by `J`, where
both ideals are homogeneous for plane weights and every variable of the second ring has
dilation degree one. Then there are an isomorphism `f` between the same rings and a finite
family `x i` spanning the linear forms of the first ring such that

* `x i` has horizontal weight `r i` and vertical weight `s i`;
* `f (x i)` is a linear form of horizontal weight `r i` and vertical weight `t i`.

In the proof, `f` is `e` preceded by an automorphism of the first ring. The hypothesis on
dilation degree ensures that `e` maps the space of linear forms onto the space of linear forms. -/
theorem HorizontalIso.jointWeights
    (he : HorizontalIso (fun i => v i .e1) (fun j => w j .e1) e)
    (hI : IsHomogeneousIdeal v I) (hJ : IsHomogeneousIdeal w J)
    (hw : ∀ j, w j .deg = 1) :
    ∃ (f : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J))
      (n : ℕ) (x : Fin n → MvPolynomial σ ℂ ⧸ I) (r s t : Fin n → ℤ),
      Submodule.span ℂ (Set.range x) = linearForms I ∧
      ∀ i, f (x i) ∈ linearForms J ∧
        (∀ c : ℂˣ, quotientScale hI .e1 c (x i) = (↑(c ^ r i) : ℂ) • x i) ∧
        (∀ c : ℂˣ, quotientScale hI .e2 c (x i) = (↑(c ^ s i) : ℂ) • x i) ∧
        (∀ c : ℂˣ, quotientScale hJ .e1 c (f (x i)) = (↑(c ^ r i) : ℂ) • f (x i)) ∧
        (∀ c : ℂˣ, quotientScale hJ .e2 c (f (x i)) = (↑(c ^ t i) : ℂ) • f (x i)) := by
  let p := fun i : σ => Ideal.Quotient.mk I (X i)
  let q := fun j : τ => Ideal.Quotient.mk J (X j)
  let B := fun c : ℂˣ => (e.trans (quotientScale hJ .e2 c)).trans e.symm
  have hm := he.linear.map_linearForms hJ hw
  have hq : Submodule.span ℂ (Set.range (e.symm ∘ q)) = linearForms I := by
    have h := (Submodule.map_symm_eq_iff e.toLinearEquiv).mpr hm
    unfold linearForms at h
    rw [Submodule.map_span,← Set.range_comp] at h
    exact h
  let _ : FiniteDimensional ℂ (linearForms I) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range p)
  have hq' (j : τ) : ∃ r t : ℤ,
      (∀ c : ℂˣ, quotientScale hI .e1 c (e.symm (q j)) = (↑(c ^ r) : ℂ) • e.symm (q j)) ∧
      (∀ c : ℂˣ, B c (e.symm (q j)) = (↑(c ^ t) : ℂ) • e.symm (q j)) := by
    refine ⟨w j .e1,w j .e2,fun c => e.injective ?_,fun c => ?_⟩
    · rw [he.map_quotientScale hI hJ,map_smul,e.apply_symm_apply]
      exact quotientScale_X hJ _ _ _
    · change e.symm (quotientScale hJ .e2 c (e (e.symm (q j)))) = _
      rw [e.apply_symm_apply,← map_smul]
      exact congrArg e.symm (quotientScale_X hJ _ _ _)
  obtain ⟨a,n,x,r,s,t,hx,hy⟩ := Tori.joint_algebra (linearForms I)
    (quotientScale hI .e1) (quotientScale hI .e2) B p (e.symm ∘ q) rfl hq
    (fun i => ⟨v i .e1,v i .e2,fun c => quotientScale_X hI _ c i,
      fun c => quotientScale_X hI _ c i⟩) hq'
  refine ⟨a.trans e,n,x,r,s,t,hx,fun i => ?_⟩
  obtain ⟨ha,hr,hs,hr',ht⟩ := hy i
  refine ⟨?_,hr,hs,fun c => ?_,fun c => ?_⟩
  · rw [← hm]
    exact ⟨a (x i),ha,rfl⟩
  · rw [AlgEquiv.trans_apply,← he.map_quotientScale hI hJ,hr',map_smul]
  · have h := congrArg e (ht c)
    change e (e.symm _) = _ at h
    rw [e.apply_symm_apply,map_smul] at h
    exact h

end UnionCorr.KTT
