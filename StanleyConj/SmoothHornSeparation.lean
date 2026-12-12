import StanleyConj.SmoothHornField
import StanleyConj.SmoothHornScale
import StanleyConj.GenLinearCone

/-!
# A fixed point with separated ordinates

This is the algebraic separation step in §3, Lemma 4 of
`notes/smoothness_horn_resolvent.md` (11 December 2026). We only seek a point
on the same chart. The nonzero relative trace will exclude a single
support ordinate. Nonisotropy is retained by transporting a pair of
tangent vectors along the polynomial Hamiltonian field.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn
open MvPolynomial WGA Flow Window.AidealAux
variable {μ ν lam ρ : YoungDiagram}

/-- Scaling the abscissa by a unit acts with the first component of
the chart weight on each coordinate. -/
def xScale (μ ν lam : YoungDiagram) (a : ℂˣ) (i : TVar μ ν lam) : ℂˣ :=
  a ^ (wT μ ν lam i .e1)

/-- The disjoint union graph is stable under abscissa scaling. -/
theorem mapsTo_xScale (μ ν lam : YoungDiagram) (a : ℂˣ) :
    Set.MapsTo (scale (xScale μ ν lam a)) (unionSet μ ν lam) (unionSet μ ν lam) := by
  intro p hp
  have he : scale (xScale μ ν lam a) p = torusAct (wT μ ν lam) (Pi.mulSingle .e1 a) p := by
    funext i
    simp only [scale, xScale, torusAct, chiU_mulSingle]
  rw [he]
  exact LinCone.unionSet_torusAct _ hp

/-- Scaling by two suffices to detect every nonzero integral weight.
The corresponding complex scalar is a positive real number. -/
def two : ℂˣ := Units.mk0 2 (by norm_num)

/-- A coordinate is moved by doubling exactly when its first weight
is nonzero. -/
theorem two_ne_one (n : ℤ) : two ^ n ≠ 1 ↔ n ≠ 0 := by
  refine not_congr ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  have he : (2 : ℂ) ^ n = 1 := by
    simpa only [Units.val_zpow_eq_zpow_val, two, Units.val_mk0, Units.val_one] using
      congrArg Units.val h
  have hr : (2 : ℝ) ^ n = 1 := by
    apply Complex.ofReal_injective
    simpa using he
  exact (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).mp hr

/-- The ordinate trace changes linearly with the border coordinates.
The monomial matrices have zero diagonal. -/
def traceForm (μ ν lam : YoungDiagram) : Module.Dual ℂ (TVar μ ν lam → ℂ) where
  toFun := relativeTrace μ ν lam
  map_add' z w := by
    change relativeTrace μ ν lam (z+w) = _
    unfold relativeTrace
    have h1 : comp1 (z+w) = comp1 z + comp1 w := rfl
    have h2 : comp2 (z+w) = comp2 z + comp2 w := rfl
    rw [h1,h2,map_add,map_add,Matrix.trace_add,Matrix.trace_add]
    ring
  map_smul' a z := by
    change relativeTrace μ ν lam (a • z) = a • relativeTrace μ ν lam z
    unfold relativeTrace
    have h1 : comp1 (a • z) = a • comp1 z := rfl
    have h2 : comp2 (a • z) = a • comp2 z := rfl
    rw [h1,h2,map_smul,map_smul,Matrix.trace_smul,Matrix.trace_smul]
    simp only [smul_eq_mul]
    ring

/-- Every diagonal entry of the ordinate matrix has zero abscissa
weight, so its trace is invariant. -/
theorem trace_scale (a : ℂˣ) (z : ChartVar ρ → ℂ) :
    (tanMat ρ .y (scale (fun i => a ^ (chartWt ρ i .e1)) z)).trace =
      (tanMat ρ .y z).trace := by
  rw [Matrix.trace, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, WGA.tanMat_apply]
  split <;> simp [scale, chartWt, dirWt, cellWt]

/-- Relative trace is invariant under abscissa scaling. -/
theorem traceForm_scale (a : ℂˣ) (z : TVar μ ν lam → ℂ) :
    traceForm μ ν lam (scale (xScale μ ν lam a) z) = traceForm μ ν lam z := by
  have he : ∀ (ρ : YoungDiagram) (x : ChartVar ρ → ℂ),
      (tanMat ρ .y (scale (fun i => a ^ (chartWt ρ i .e1)) x)).trace =
        (tanMat ρ .y x).trace := fun _ x => trace_scale a x
  exact congrArg₂ (· - ·) (congrArg ((ν.size : ℂ) * ·) (he μ (comp1 z)))
    (congrArg ((μ.size : ℂ) * ·) (he ν (comp2 z)))

/-- A linear polynomial based at zero evaluates to the original linear
form at every point. -/
theorem eval_lin {σ : Type} [Fintype σ] [DecidableEq σ]
    (L : Module.Dual ℂ (σ → ℂ)) (p : σ → ℂ) : eval p (linPoly 0 L) = L p := by
  let b := Pi.basisFun ℂ σ
  conv_rhs => rw [← b.sum_repr p]
  simp [linPoly, b, Pi.basisFun_repr, Pi.basisFun_apply, mul_comm]

/-- Lemma 4, in the form needed for the induction. A nonisotropic pair
at the monomial point, together with the Horn obstruction, gives a
nonisotropic pair at an abscissa-fixed point with nonzero relative trace.
This asserts existence on the affine chart, without a proximity condition. -/
theorem separated_of_nonisotropic (hs : lam.size = μ.size + ν.size)
    (hon : OnUnion μ ν lam)
    (hne : relativeX μ ν lam μ.size ν.size ∉ tanAt (unionIdeal μ ν lam) 0)
    {v w : TVar μ ν lam → ℂ} (hv : v ∈ tanAt (unionIdeal μ ν lam) 0)
    (hw : w ∈ tanAt (unionIdeal μ ν lam) 0) (hb : sympT μ ν lam v w ≠ 0) :
    ∃ p ∈ zeroLocus ℂ (unionIdeal μ ν lam),
      (∀ i, wT μ ν lam i .e1 ≠ 0 → p i = 0) ∧ relativeTrace μ ν lam p ≠ 0 ∧
      ∃ x ∈ tanAt (unionIdeal μ ν lam) p, ∃ y ∈ tanAt (unionIdeal μ ν lam) p,
        sympT μ ν lam x y ≠ 0 := by
  obtain ⟨H,hH,hd⟩ := exists_hamiltonian hs hne
  have hJ : Stable H (vanishingIdeal ℂ (unionSet μ ν lam)) := by
    intro f hf
    rw [mem_vanishingIdeal_iff]
    intro p hp
    rw [aeval_eq_eval, eval_along]
    exact mem_tanAt.mp (hH p hp) _ hf
  let c := xScale μ ν lam two
  have hback : Set.MapsTo (scale c⁻¹) (unionSet μ ν lam) (unionSet μ ν lam) := by
    have he : c⁻¹ = xScale μ ν lam two⁻¹ := by
      funext i
      simp [c, xScale]
    rw [he]
    exact mapsTo_xScale _ _ _ _
  let L := traceForm μ ν lam
  obtain ⟨G,hg,hd',hk⟩ := restrict_field (mapsTo_xScale _ _ _ two) hback L
    (traceForm_scale two) hJ hd
  have hp : (0 : TVar μ ν lam → ℂ) ∈ zeroLocus ℂ (unionIdeal μ ν lam) := by
    rw [mem_zeroLocus_iff]
    intro f hf
    rw [aeval_eq_eval, eval_zero]
    exact hon f hf
  let K := vanishingIdeal ℂ (fixed (fun i => c i ≠ 1))
  have hp' : (0 : TVar μ ν lam → ℂ) ∈ zeroLocus ℂ K :=
    mem_zeroLocus_iff.mpr fun _ hf => mem_vanishingIdeal_iff.mp hf 0 (fun _ _ => rfl)
  have hd'' : eval 0 (along G (linPoly 0 L)) ≠ 0 := by
    rw [eval_along, derivAt_linPoly]
    exact hd'
  obtain ⟨p,hp,hfix,htr,hw'⟩ := separate (sympL μ ν lam) hg hk hp hp' hv hw hb
    (mem_ptIdeal.mp (linPoly_mem 0 L)) hd''
  rw [eval_lin] at htr
  refine ⟨p,hp,?_,htr,hw'⟩
  intro i hi
  have hci : c i ≠ 1 := (two_ne_one _).mpr hi
  have he : X i ∈ K := mem_vanishingIdeal_iff.mpr fun z hz => by
    rw [aeval_X]
    exact hz i hci
  simpa using mem_zeroLocus_iff.mp hfix _ he

end UnionCorr.StanleySmooth.Horn
