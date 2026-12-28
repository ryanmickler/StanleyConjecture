import StanleyConj.GenKTTEigen
import StanleyConj.GenKTTProductLinear
import StanleyConj.UnionOrderedChartTorus

/-!
# Scaling one coordinate of the plane grading on a quotient

A homogeneous ideal is preserved by the torus of its grading, so the torus acts on the quotient
ring. This file restricts the action to one coordinate: the scaling with parameter `c` multiplies
the class of a polynomial of weight `k` in that coordinate by `c^k`. For the first coordinate this
is horizontal scaling, and it commutes with every horizontal isomorphism of quotient rings. These
are the actions compared in (1) of `notes/geometric_ktt/gktt_weights.md`, §1.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial Geo Window.AidealAux

variable {σ τ : Type*} {w : σ → PlaneDegree} {w' : τ → PlaneDegree}
  {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}

/-- The automorphism of the quotient by a homogeneous ideal given by scaling one coordinate `b`
of the grading with parameter `c`. It multiplies the class of the variable `i` by
`c ^ (w i b)`. The quotient may be nonreduced. -/
def quotientScale (hI : IsHomogeneousIdeal w I) (b : TBasis) (c : ℂˣ) :
    (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial σ ℂ ⧸ I) :=
  let φ := chartQuotientTorus w hI
  let t := Pi.mulSingle b c
  AlgEquiv.ofAlgHom (φ t) (φ t⁻¹)
    (show φ t * φ t⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    (show φ t⁻¹ * φ t = 1 by rw [← map_mul, inv_mul_cancel, map_one])

/-- If a polynomial is homogeneous of weight `k` in the coordinate `b`, the scaling multiplies
its class by `c ^ k`. Nothing is assumed about its weights in the other coordinates. -/
theorem quotientScale_homogeneous (hI : IsHomogeneousIdeal w I) (b : TBasis) (c : ℂˣ)
    {f : MvPolynomial σ ℂ} {k : ℤ} (hf : f.IsWeightedHomogeneous (fun i => w i b) k) :
    quotientScale hI b c (Ideal.Quotient.mk I f) =
      (↑(c ^ k) : ℂ) • Ideal.Quotient.mk I f := by
  let v := fun i => Finsupp.singleAddHom b (w i b)
  have hv : f.IsWeightedHomogeneous v (Finsupp.singleAddHom b k) := by
    intro d hd
    rw [← hf hd, Finsupp.weight_apply, Finsupp.weight_apply, map_finsuppSum]
    simp only [v, map_nsmul]
  have hs : chartWeightScale w (Pi.mulSingle b c) = chartWeightScale v (Pi.mulSingle b c) := by
    simp [chartWeightScale, chiU_mulSingle, v]
  change Ideal.Quotient.mkₐ ℂ I (chartWeightScale w (Pi.mulSingle b c) f) = _
  rw [hs, chartWeightScale_homogeneous _ _ hv, chiU_mulSingle, Finsupp.singleAddHom_apply,
    Finsupp.single_eq_same, map_smul]
  rfl

/-- The scaling multiplies the class of the variable `i` by `c ^ (w i b)`. -/
theorem quotientScale_X (hI : IsHomogeneousIdeal w I) (b : TBasis) (c : ℂˣ) (i : σ) :
    quotientScale hI b c (Ideal.Quotient.mk I (X i)) =
      (↑(c ^ w i b) : ℂ) • Ideal.Quotient.mk I (X i) :=
  quotientScale_homogeneous hI b c (isWeightedHomogeneous_X ℂ _ i)

/-- On the class of a polynomial `f`, the scaling is the evaluation of `f` at the scaled
classes of the variables. This is the form of the hypotheses in `homogeneous_representative`. -/
theorem quotientScale_mk (hI : IsHomogeneousIdeal w I) (b : TBasis) (c : ℂˣ)
    (f : MvPolynomial σ ℂ) :
    quotientScale hI b c (Ideal.Quotient.mk I f) =
      aeval (fun i => (↑(c ^ w i b) : ℂ) • Ideal.Quotient.mk I (X i)) f := by
  have h : (quotientScale hI b c).toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I) =
      aeval (fun i => (↑(c ^ w i b) : ℂ) • Ideal.Quotient.mk I (X i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    exact quotientScale_X hI b c i
  exact AlgHom.congr_fun h f

/-- A horizontal isomorphism between quotients by homogeneous ideals commutes with horizontal
scaling. -/
theorem HorizontalIso.map_quotientScale
    {e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)}
    (he : HorizontalIso (fun i => w i .e1) (fun j => w' j .e1) e)
    (hI : IsHomogeneousIdeal w I) (hJ : IsHomogeneousIdeal w' J)
    (c : ℂˣ) (z : MvPolynomial σ ℂ ⧸ I) :
    e (quotientScale hI .e1 c z) = quotientScale hJ .e1 c (e z) := by
  have h : e.toAlgHom.comp (quotientScale hI .e1 c).toAlgHom =
      (quotientScale hJ .e1 c).toAlgHom.comp e.toAlgHom := by
    apply Ideal.Quotient.algHom_ext ℂ
    apply MvPolynomial.algHom_ext
    intro i
    obtain ⟨g, _, hg, hi⟩ := he i
    change e (quotientScale hI .e1 c (Ideal.Quotient.mk I (X i))) =
      quotientScale hJ .e1 c (e (Ideal.Quotient.mk I (X i)))
    rw [quotientScale_X, map_smul, hi, quotientScale_homogeneous hJ .e1 c hg]
  exact AlgHom.congr_fun h z

/-- Let `K` be a homogeneous ideal in finitely many variables of dilation degree one. If
the class of a linear form has weight `k` for horizontal scaling and `l` for vertical scaling,
it is represented by a polynomial that is homogeneous of weight `(k, l, 1)`. -/
theorem homogeneous_representative_of_quotientScale {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → PlaneDegree} {K : Ideal (MvPolynomial ι ℂ)}
    (hv : ∀ i, v i .deg = 1) (hK : IsHomogeneousIdeal v K)
    {f : MvPolynomial ι ℂ} (hf : f.IsHomogeneous 1) {k l : ℤ}
    (hx : ∀ c : ℂˣ, quotientScale hK .e1 c (Ideal.Quotient.mk K f) =
      (↑(c ^ k) : ℂ) • Ideal.Quotient.mk K f)
    (hy : ∀ c : ℂˣ, quotientScale hK .e2 c (Ideal.Quotient.mk K f) =
      (↑(c ^ l) : ℂ) • Ideal.Quotient.mk K f) :
    ∃ g : MvPolynomial ι ℂ, g.IsWeightedHomogeneous v (wt2 k l + Finsupp.single .deg 1) ∧
      Ideal.Quotient.mk K g = Ideal.Quotient.mk K f := by
  apply homogeneous_representative v hv K hK f hf k l
  · simpa only [quotientScale_mk] using hx
  · simpa only [quotientScale_mk] using hy

end UnionCorr.KTT
