import StanleyConj.GenKTTTranslation
import StanleyConj.SmoothHornEtale

/-!
# Translating one child away from the origin

Section 2, equation (2) of `notes/geometric_ktt/horn_separation.md` translates the first of two
triples in the positive ordinate direction. `Move.move P` subtracts P from the support, so this
translation is `Move.move (-P)`. We prove that a common vertical translation of the three charts
preserves the equations of the reduced union, and that it takes the monomial point and a tangent
vector there to a point of the union and a tangent vector at that point. `GenKTTDisjointPoint` uses
this for the translated triple at the point where the two supports are disjoint.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn.Move

open MvPolynomial WGA Isospectral

variable {μ ν lam ρ : YoungDiagram} {P : Fin 2 → ℂ}

/-- Translating the monomial point of a chart vertically and then translating
back gives the monomial point. The diagram may be empty. -/
theorem move_neg_zero (hP : P 0 = 0) :
    move P (move (-P) (0 : ChartVar ρ → ℂ)) = 0 := by
  have h0 : IsChartPoint ρ (0 : ChartVar ρ → ℂ) := mat0_comm ρ
  have hn : (-P) 0 = 0 := by simp [hP]
  apply move_zero hP (isChartPoint_move hn h0)
  rw [pointIdeal_move hn h0, Ideal.map_map]
  have he : (planeTranslation P).toRingEquiv.toRingHom.comp
      (planeTranslation (-P)).toRingEquiv.toRingHom = RingHom.id _ :=
    RingHom.ext fun f => inv P f
  rw [he, Ideal.map_id]

/-- Translating the monomial triple vertically and then translating back gives
the monomial triple. -/
theorem triple_neg_zero (hP : P 0 = 0) :
    triple P (triple (-P) (0 : TVar μ ν lam → ℂ)) = 0 :=
  Etale.triple_ext (move_neg_zero hP) (move_neg_zero hP) (move_neg_zero hP)

/-- The pullback of a polynomial on the three charts along the common
translation by P. Each coordinate is replaced by the affine linear polynomial
that gives this coordinate of the translated point. Its constant term is the
coordinate of the translated monomial triple. -/
def translatePoly (μ ν lam : YoungDiagram) (P : Fin 2 → ℂ) :
    MvPolynomial (TVar μ ν lam) ℂ →ₐ[ℂ] MvPolynomial (TVar μ ν lam) ℂ :=
  aeval fun i => C (triple P (0 : TVar μ ν lam → ℂ) i) +
    linPoly 0 ((LinearMap.proj i).comp (linearT μ ν lam P))

/-- The value of the pullback at z is the value of the polynomial at the
translate of z. -/
theorem eval_translatePoly (P : Fin 2 → ℂ) (z : TVar μ ν lam → ℂ)
    (f : MvPolynomial (TVar μ ν lam) ℂ) :
    eval z (translatePoly μ ν lam P f) = eval (triple P z) f := by
  have h : (aeval z).comp (translatePoly μ ν lam P) = aeval (triple P z) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, translatePoly, aeval_X, aeval_X,
      aeval_eq_eval, map_add, eval_C, eval_linPoly, LinearMap.comp_apply, ← triple_sub]
    simp
  exact DFunLike.congr_fun h f

/-- The pullback of an equation of the reduced union along a common vertical
translation is an equation of the reduced union, because the translation maps
the disjoint graph to itself. -/
theorem translatePoly_mem (hP : P 0 = 0)
    {f : MvPolynomial (TVar μ ν lam) ℂ} (hf : f ∈ unionIdeal μ ν lam) :
    translatePoly μ ν lam P f ∈ unionIdeal μ ν lam := by
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  rw [aeval_eq_eval, eval_translatePoly]
  exact mem_vanishingIdeal_iff.mp hf _ (triple_mem_unionSet hP hz)

/-- Chain rule at the monomial triple: the derivative of the pullback of f
along v is the derivative of f at the translated triple along the image of v
under `linearT`, the linear part of the translation. -/
theorem derivAt_translatePoly (P : Fin 2 → ℂ) (v : TVar μ ν lam → ℂ)
    (f : MvPolynomial (TVar μ ν lam) ℂ) :
    derivAt 0 (translatePoly μ ν lam P f) v = derivAt (triple P 0) f (linearT μ ν lam P v) := by
  have hx (i : TVar μ ν lam) : derivAt 0 (translatePoly μ ν lam P (X i)) v =
      derivAt (triple P 0) (X i) (linearT μ ν lam P v) := by
    rw [translatePoly, aeval_X, map_add, LinearMap.add_apply, derivAt_linPoly]
    have ht : derivAt 0 (C (triple P (0 : TVar μ ν lam → ℂ) i)) v = 0 := by
      simp [derivAt_apply]
    rw [ht, zero_add]
    have ht' : derivAt (triple P (0 : TVar μ ν lam → ℂ)) (C (triple P 0 i))
        (linearT μ ν lam P v) = 0 := by simp [derivAt_apply]
    simpa [ht'] using (derivAt_X_sub_C (triple P 0) i (linearT μ ν lam P v)).symm
  induction f using MvPolynomial.induction_on with
  | C a => simp [translatePoly, derivAt_apply]
  | add f g hf hg => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, derivAt_mul, derivAt_mul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      eval_translatePoly, eval_translatePoly, hx, hf]

/-- Suppose that the monomial triple lies on the reduced union and that v is
tangent to the union there. Then the vertical translate of the triple lies on
the union, and the image of v is tangent to the union at the translate. -/
theorem translate_jet (hP : P 0 = 0) {v : TVar μ ν lam → ℂ}
    (hz : (0 : TVar μ ν lam → ℂ) ∈ zeroLocus ℂ (unionIdeal μ ν lam))
    (hv : v ∈ tanAt (unionIdeal μ ν lam) 0) :
    triple P (0 : TVar μ ν lam → ℂ) ∈ zeroLocus ℂ (unionIdeal μ ν lam) ∧
    linearT μ ν lam P v ∈ tanAt (unionIdeal μ ν lam) (triple P 0) := by
  constructor
  · intro f hf
    rw [aeval_eq_eval, ← eval_translatePoly]
    exact mem_zeroLocus_iff.mp hz _ (translatePoly_mem hP hf)
  · apply mem_tanAt.mpr
    intro f hf
    rw [← derivAt_translatePoly]
    exact mem_tanAt.mp hv _ (translatePoly_mem hP hf)

end UnionCorr.StanleySmooth.Horn.Move
