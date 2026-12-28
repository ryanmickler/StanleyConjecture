import StanleyConj.GenKTTDilation

/-!
# Linear forms in polynomial quotient rings

The space of linear forms of a quotient `ℂ[σ]/I` is the span of the classes of the variables
(`linearForms`). The variables may satisfy linear equations. This file proves that a linear
quotient isomorphism identifies these spaces when the target ideal is homogeneous for total
degree, and that a family spanning the linear forms generates the quotient as an algebra. Both
facts are used to construct the simultaneous coordinates of (1) in
`notes/geometric_ktt/gktt_weights.md`, §1.
-/

noncomputable section

namespace UnionCorr

open MvPolynomial Geo

variable {σ τ : Type*} {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
  {e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)}

namespace KTT

/-- The space of linear forms of the quotient: the span over ℂ of the classes of the variables.
These classes are linearly dependent if `I` contains nonzero linear forms. -/
def linearForms (I : Ideal (MvPolynomial σ ℂ)) : Submodule ℂ (MvPolynomial σ ℂ ⧸ I) :=
  Submodule.span ℂ (Set.range fun i => Ideal.Quotient.mk I (X i))

/-- A quotient class is a linear form exactly when it has a representative
homogeneous of degree one. Neither finiteness nor homogeneity of `I` is needed. -/
theorem mem_linearForms_iff {x : MvPolynomial σ ℂ ⧸ I} :
    x ∈ linearForms I ↔
      ∃ f : MvPolynomial σ ℂ, f.IsHomogeneous 1 ∧ Ideal.Quotient.mk I f = x := by
  have he : linearForms I =
      (homogeneousSubmodule σ ℂ 1).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [he, Submodule.mem_map]
  rfl

/-- The linear forms generate the polynomial quotient as a complex algebra
because they contain all the coordinate classes. -/
theorem adjoin_linearForms (I : Ideal (MvPolynomial σ ℂ)) :
    Algebra.adjoin ℂ (linearForms I : Set (MvPolynomial σ ℂ ⧸ I)) = ⊤ := by
  have he := (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective ℂ I)
  rw [aeval_unique (Ideal.Quotient.mkₐ ℂ I), aeval_range] at he
  rw [linearForms, Algebra.adjoin_span]
  exact he

/-- If the span of a family `y` contains the linear forms, then evaluation at `y` is
surjective, so `y` generates the quotient as an algebra. The elements `y i` need not be linear
forms. -/
theorem aeval_surjective_of_linearForms_le {ι : Type*} (y : ι → MvPolynomial σ ℂ ⧸ I)
    (h : linearForms I ≤ Submodule.span ℂ (Set.range y)) :
    Function.Surjective (aeval (R := ℂ) y) := by
  rw [← AlgHom.range_eq_top, aeval_range]
  apply top_unique
  rw [← adjoin_linearForms I]
  exact Algebra.adjoin_le fun _ hx => Algebra.span_le_adjoin ℂ _ (h hx)

end KTT

open KTT

/-- A linear quotient isomorphism maps linear forms to linear forms. No assumption on the two
ideals is needed. -/
theorem IsLinearIso.map_linearForms_le (he : IsLinearIso e) :
    (linearForms I).map e.toLinearEquiv.toLinearMap ≤ linearForms J := by
  rw [Submodule.map_le_iff_le_comap, linearForms, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨g, hg, hi⟩ := he i
  exact mem_linearForms_iff.mpr ⟨g, hg, hi.symm⟩

/-- A substitution by linear forms commutes with taking a fixed total-degree
component, since it maps every monomial to a form of the same degree. -/
private theorem homogeneousComponent_aeval_linear (g : σ → MvPolynomial τ ℂ)
    (hg : ∀ i, (g i).IsHomogeneous 1) (n : ℕ) (f : MvPolynomial σ ℂ) :
    homogeneousComponent n (aeval g f) = aeval g (homogeneousComponent n f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    have hm := isHomogeneous_monomial r (rfl : d.degree = d.degree)
    have he : (aeval g (monomial d r)).IsHomogeneous d.degree :=
      isWeightedHomogeneous_aeval (w := (1 : σ → ℕ)) (w' := (1 : τ → ℕ)) hm g hg
    rw [homogeneousComponent_of_mem he, homogeneousComponent_of_mem hm]
    split <;> simp
  | add f f' hf hf' => rw [map_add, map_add, hf, hf', map_add, map_add]

/-- If the target ideal is homogeneous for total degree, the inverse of a linear quotient
isomorphism is linear. The proof takes the degree-one part of a preimage of each variable. -/
theorem IsLinearIso.symm_of_cone (he : IsLinearIso e) (hJ : Window.IsConeIdeal J) :
    IsLinearIso e.symm := by
  choose g hg hcoord using he
  intro j
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk J (X j)))
  have hu := e.eq_symm_apply.mp hf
  rw [algEquiv_mk_eq_aeval e g hcoord, Ideal.Quotient.eq] at hu
  have hc := hJ _ hu 1
  rw [map_sub, homogeneousComponent_aeval_linear g hg,
    homogeneousComponent_of_mem (isHomogeneous_X ℂ j), ite_eq_left rfl] at hc
  refine ⟨_, homogeneousComponent_isHomogeneous 1 f, ?_⟩
  rw [AlgEquiv.symm_apply_eq, algEquiv_mk_eq_aeval e g hcoord]
  exact (Ideal.Quotient.eq.mpr hc).symm

/-- A linear isomorphism onto the quotient by an ideal homogeneous for total degree maps the
space of linear forms onto the space of linear forms. The source ideal needs no separate
homogeneity hypothesis. -/
theorem IsLinearIso.map_linearForms_of_cone (he : IsLinearIso e) (hJ : Window.IsConeIdeal J) :
    (linearForms I).map e.toLinearEquiv.toLinearMap = linearForms J := by
  refine le_antisymm he.map_linearForms_le ?_
  rw [Submodule.map_equiv_eq_comap_symm, ← Submodule.map_le_iff_le_comap]
  exact (he.symm_of_cone hJ).map_linearForms_le

/-- Let the target ideal be homogeneous for plane weights in which every variable has dilation
degree one. Then a linear isomorphism maps the space of linear forms onto the space of linear
forms. -/
theorem IsLinearIso.map_linearForms {τ : Type} [Fintype τ] [DecidableEq τ]
    {J : Ideal (MvPolynomial τ ℂ)} {w : τ → PlaneDegree}
    {e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)}
    (he : IsLinearIso e) (hJ : IsHomogeneousIdeal w J) (hw : ∀ i, w i .deg = 1) :
    (linearForms I).map e.toLinearEquiv.toLinearMap = linearForms J :=
  he.map_linearForms_of_cone (cone_of_degree hJ hw)

end UnionCorr
