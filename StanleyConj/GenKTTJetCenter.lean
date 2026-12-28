import StanleyConj.UnionFilteredPresentation
import StanleyConj.WGAChartTC
import StanleyConj.GenTCCharts

/-!
# Centering polynomial jets

The jet algebra of order `n` at a chart point `p` is the polynomial ring modulo the `n`-th power of
the ideal of `p`. Substituting `X + p` identifies it with the polynomial ring modulo all terms of
total degree at least `n`. We use these centered coordinates to compare the jets at the two ends of
the collision path and to take the linear parts of the maps between them ("Transport of the scheme
cone" in `notes/geometric_ktt/geometric_ktt.md`).
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial

variable {σ : Type*} (p : σ → ℂ) (n : ℕ)

/-- The substitution of `X + p` takes the `n`-th power of the ideal of `p` onto `degGe n`, the ideal
of polynomials with all terms of total degree at least `n`. The set of variables can be infinite. -/
theorem map_transl_ptIdeal_pow :
    (WGA.ptIdeal p ^ n).map (Window.transl p) = degGe n := by
  have h : (WGA.ptIdeal p).map (Window.transl p) = WGA.ptIdeal 0 := by
    ext f
    rw [WGA.ChartNum.mem_map_transl_iff, WGA.mem_ptIdeal, WGA.mem_ptIdeal,
      ← constantCoeff_transl p, transl_transl_neg, eval_zero]
  rw [Ideal.map_pow, h, FilteredTrace.degGe_eq_origin_power]

/-- The isomorphism from the jet algebra of order `n` at `p` to the polynomials modulo terms of
total degree at least `n`. It substitutes `X + p`, and its inverse substitutes `X - p`. For `n = 0`
both algebras are zero. -/
def jetCenter :
    (MvPolynomial σ ℂ ⧸ WGA.ptIdeal p ^ n) ≃ₐ[ℂ] (MvPolynomial σ ℂ ⧸ degGe n) :=
  Ideal.quotientEquivAlg _ _
    (AlgEquiv.ofAlgHom (Window.transl p) (Window.transl (-p))
      (AlgHom.ext (transl_transl_neg p)) (AlgHom.ext (WGA.ChartNum.transl_neg_transl p)))
    (map_transl_ptIdeal_pow p n).symm

/-- The centered class of `f` is represented by `f(X + p)`. -/
@[simp] theorem jetCenter_mk (f : MvPolynomial σ ℂ) :
    jetCenter p n (Ideal.Quotient.mk (WGA.ptIdeal p ^ n) f) =
      Ideal.Quotient.mk (degGe n) (Window.transl p f) := rfl

/-- A centered representative `f` gives the class of `f(X - p)` at `p`. -/
@[simp] theorem jetCenter_symm_mk (f : MvPolynomial σ ℂ) :
    (jetCenter p n).symm (Ideal.Quotient.mk (degGe n) f) =
      Ideal.Quotient.mk (WGA.ptIdeal p ^ n) (Window.transl (-p) f) := rfl

end UnionCorr.KTT
