import StanleyConj.GenKTTGrading
import StanleyConj.GenTangentConeClass
import StanleyConj.WGAAssembly

/-!
# Linearity and the dilation degree in Geometric KTT

`KTTStatement` uses the two plane weights of the chart coordinates and requires separately that
its isomorphisms be linear. The gradings of `GenKTTGrading` have the dilation degree as a third
component. This file relates the two conventions. An isomorphism equivariant for weights of
dilation degree one is linear, and forgetting the dilation degree gives the weights of
`KTTStatement`.
-/

open MvPolynomial Geo

noncomputable section
namespace UnionCorr.KTT

variable {σ τ : Type} {v : σ → PlaneDegree} {w : τ → PlaneDegree}
    {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
    {e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)}

/-- Applying one additive map to the weights on both sides preserves equivariance. -/
theorem equivariant_restrict (he : IsEquivariant v w e) (p : PlaneDegree →+ PlaneDegree) :
    IsEquivariant (fun i => p (v i)) (fun i => p (w i)) e := by
  intro i
  obtain ⟨f, hf, h⟩ := he i
  refine ⟨f, fun d hd => ?_, h⟩
  rw [StairTC.weight_comp, hf hd]

/-- An isomorphism that is equivariant for weights in which every variable has dilation degree
one is linear. The ideals may contain linear forms. -/
theorem linear_of_degree (he : IsEquivariant v w e)
    (hv : ∀ i, v i .deg = 1) (hw : ∀ i, w i .deg = 1) : IsLinearIso e := by
  intro i
  obtain ⟨f, hf, h⟩ := he i
  refine ⟨f, fun d hd => ?_, h⟩
  have hdeg := degree_weight hw d
  rw [hf hd, hv] at hdeg
  change Finsupp.weight (fun _ : τ => (1 : ℕ)) d = 1
  rw [StairTC.weight_one_eq_degree]
  exact_mod_cast hdeg.symm

/-- The projection of a weight to its dilation component. -/
def dilation : PlaneDegree →+ PlaneDegree :=
  (Finsupp.singleAddHom TBasis.deg).comp (Finsupp.applyAddHom TBasis.deg)

/-- If every variable has dilation degree one, an ideal that is homogeneous for the weights is
homogeneous for total degree. It is then a cone ideal in the sense of `Window.IsConeIdeal`. -/
theorem cone_of_degree [Fintype σ] [DecidableEq σ] (hi : IsHomogeneousIdeal v I)
    (hv : ∀ i, v i .deg = 1) : Window.IsConeIdeal I := by
  classical
  intro f hf k
  have he : homogeneousComponent k f =
      weightedHomogeneousComponent (fun i => dilation (v i)) (Finsupp.single .deg (k : ℤ)) f := by
    ext d
    rw [coeff_homogeneousComponent, coeff_weightedHomogeneousComponent, StairTC.weight_comp]
    change (if d.degree = k then _ else _) =
      if Finsupp.single TBasis.deg (Finsupp.weight v d TBasis.deg) =
        Finsupp.single .deg (k : ℤ) then _ else _
    rw [degree_weight hv]
    apply if_congr _ rfl rfl
    constructor
    · intro h
      rw [h]
    · intro h
      have := DFunLike.congr_fun h TBasis.deg
      simpa using this
  rw [he]
  exact StairTC.isHomogeneousIdeal_comp v dilation _ hi f hf _

/-- The plane weights of the chart coordinates of `T`, with dilation degree one added. -/
abbrev Triple.graded (T : Triple) : T.V → PlaneDegree :=
  wT' T.1 T.2.1 T.2.2

/-- Each chart coordinate has dilation degree one. -/
theorem Triple.graded_degree (T : Triple) (i : T.V) : T.graded i .deg = 1 :=
  refineW_deg _ (wT_deg _ _ _) i

/-- Forgetting the dilation degree gives the chart weights `T.w` used in Statement 1.2. -/
theorem Triple.drop_graded (T : Triple) : (fun i => dropDeg (T.graded i)) = T.w :=
  dropDeg_refineW T.w (wT_deg _ _ _)

end UnionCorr.KTT
