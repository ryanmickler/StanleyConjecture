import StanleyConj.HookRibbonNodalEtale
import StanleyConj.HookRibbonNodalEquivariant
import StanleyConj.UnionEtaleReduction

/-!
# The étale open of the hook chart

We prove the étaleness in Codex, `bdd_hook_germ.md` at `52e4bc7`, §2
after (7), for every hook, and give the corresponding statement with
extra matrix variables for the pullback in §3. The principal open can be
smaller than the determinant open.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open MvPolynomial UnionCorr UnionCorr.WGA UnionCorr.Window UnionCorr.StairTC

variable (a b : ℕ)

/-- Each chart numerator agrees with the differential through degree one. -/
theorem chartNum_linear (i : ChartVar (hookShape a b)) :
    chartNum a b i - (hookLinear a b).L (X i) ∈ degGe 2 := by
  rw [hookLinear_X]
  exact sub_homogeneousComponent_mem (mem_degGe_one (by
    rw [← eval_zero]
    exact congrFun (chartNum_zero a b) i))

/-- The orbit fractions kill the chart ideal in the localization, with
no further reduction of either ring. -/
theorem chart_equations (g : Pol (ChartVar (hookShape a b))) (hg : g ∈ chartIdeal (hookShape a b)) :
    fractions (chartNum a b) (chartDen a b) g = 0 := by
  let ρ := algebraMap (Pol (Param a b)) (Localization.Away (chartDen a b))
  have hu : IsUnit (ρ (chartDen a b)) := IsLocalization.Away.algebraMap_isUnit _
  exact (chartIdeal_le_ker_aeval _).mpr (chartFractions_isChartPoint a b ρ hu) hg

/-- Coordinate ring map of the plane parametrization on the orbit open. -/
def planeMap : ChartRing (hookShape a b) →ₐ[ℂ] Localization.Away (chartDen a b) :=
  chartPull _ _ _ (chart_equations a b)

/-- The denominator has constant coefficient one in the polynomial
parameter ring. -/
theorem chartDen_constant : constantCoeff (chartDen a b) = 1 := by
  rw [← eval_zero, chartDen_zero]

/-- The scheme map from the orbit open to the Hilbert chart of the
hook is étale at the parameter origin, for all arm and leg lengths. -/
theorem planeMap_isEtaleAt :
    letI := (planeMap a b).toRingHom.toAlgebra
    Algebra.IsEtaleAt (ChartRing (hookShape a b))
      (RingHom.ker (originEval (chartDen a b) (chartDen_constant a b))) :=
  (hookLinear a b).fractions_isEtaleAt _ _ (chartDen_constant a b)
    (chartNum_linear a b) (chart_equations a b)

/-- There is a principal neighbourhood of the origin on which the
plane parametrization is étale over the entire Hilbert chart. -/
theorem planeMap_etale_open :
    letI := (planeMap a b).toRingHom.toAlgebra
    ∃ t : Localization.Away (chartDen a b),
      originEval _ (chartDen_constant a b) t ≠ 0 ∧
      Algebra.Etale (ChartRing (hookShape a b)) (Localization.Away t) :=
  (hookLinear a b).fractions_etale_open _ _ (chartDen_constant a b)
    (chartNum_linear a b) (chart_equations a b)

variable (α : Type)

/-- The Hilbert chart with `α` indexing additional independent variables. -/
abbrev blockChart :=
  Pol (α ⊕ ChartVar (hookShape a b)) ⧸ (chartIdeal (hookShape a b)).map (rename Sum.inr)

/-- The localized chart map leaving the first block fixed. -/
def blockMap : blockChart a b α →ₐ[ℂ] Localization.Away (blockDen α a b) :=
  chartPull _ _ _ (blockNum_chart α a b)

/-- The corresponding étale open with an arbitrary finite block of
extra coordinates, as needed for the annihilator graph. -/
theorem blockMap_etale_open [Fintype α] [DecidableEq α] :
    letI := (blockMap a b α).toRingHom.toAlgebra
    ∃ t : Localization.Away (blockDen α a b),
      originEval _ (blockDen_zero α a b) t ≠ 0 ∧
      Algebra.Etale (blockChart a b α) (Localization.Away t) :=
  ((hookLinear a b).withFreeVars α).fractions_etale_open _ _ (blockDen_zero α a b)
    (blockNum_linear α a b) (blockNum_chart α a b)

end SymFun.HookRibbon.Nodal
