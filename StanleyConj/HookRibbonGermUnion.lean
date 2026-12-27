import StanleyConj.HookRibbonGermCoefficient
import StanleyConj.HookRibbonStabilized
import StanleyConj.HookRibbonSchurMultiplicity
import StanleyConj.SmoothHornSupport
import StanleyConj.WGAAssembly

/-!
# A torus on the union tangent cone for a hook of multiplicity greater than one

The hook is the second input. Its residual ranks are its arm and leg
lengths minus the horizontal and vertical edge counts of the skew shape.
We use the hook support criterion to obtain the two endpoint orders
and the nodal comparison to produce the stabilized graded isomorphism.
For positive residual ranks the change of coordinates in `HookRibbonGermSplit`
constructs a torus on the actual union cone. This step makes no assumption
about initial ideals, shellings or the sign of the coefficient.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial UnionCorr.Window Circular Nodal

variable {μ lam : YoungDiagram} {r l a b : ℕ}

/-- Each occurrence of a normal weight is a separate index. The
multiset counts the equations outside the residual matrix cone and
includes the scalar degree. -/
abbrev NormalIndex (μ lam : YoungDiagram) (r l : ℕ) : Type :=
  ↥((hookNormalWts r l μ lam).map addDeg)

/-- The plane weights and ordinary degrees attached to the normal
indices, including their original multiplicities. -/
def normalList (μ lam : YoungDiagram) (r l : ℕ) :
    NormalIndex μ lam r l → TBasis →₀ ℤ :=
  fun i => (i : TBasis →₀ ℤ)

/-- The stabilized window and nodal comparisons furnish all the data
needed to cancel affine factors, including the actual normal weights.
The proof works for every choice of the two orders. -/
theorem stabilizedGerm_of_orders (A : TangentCoordinates μ (hookShape r l) lam)
    (hW : WGA.WindowGermTCwAt μ (hookShape r l) lam)
    (hle : μ ≤ lam) (hs : lam.size = μ.size + (hookShape r l).size)
    (hh : r = a + skewHEdges μ lam) (hv : l = b + skewVEdges μ lam)
    (hsq : NoSquare μ lam) (src : Fin (a+b+1) ≃ SourceEnd μ lam)
    (tgt : Fin (a+b+1) ≃ TargetEnd μ lam) :
    StabilizedGerm A a b (refineW TBasis.deg (rankBlockData hh hv hsq src tgt).residual)
      (normalList μ lam r l) := by
  let R := rankBlockData hh hv hsq src tgt
  obtain ⟨H, instH, f, hf, hcard, hbalance, e, he⟩ :=
    union_stabilized A hW hle hs hh hv hsq src tgt
  refine ⟨refineW_deg _ R.residual_deg, R.homogeneous, Skew μ lam × Skew μ lam, H,
    inferInstance, instH, refineW TBasis.deg (glWt μ lam), f, refineW_deg _ (glWt_deg μ lam),
    hf, hcard, ?_, e, he⟩
  have en : Finset.univ.val.map (normalList μ lam r l) = (hookNormalWts r l μ lam).map addDeg :=
    Multiset.map_univ_coe _
  rw [en]
  exact hbalance

/-- **Stabilized geometry from Schur support.** The edge counts
determine nonnegative residual ranks. The source and target sets
automatically have the required cardinality. The comparison uses the
library window theorem, including its cited nested-chart input. -/
theorem stabilizedGerm_of_supported (A : TangentCoordinates μ (hookShape r l) lam)
    (hc : 0 < _root_.lrCoeff μ (hookShape r l) lam)
    (ha : a = r - skewHEdges μ lam) (hb : b = l - skewVEdges μ lam) :
    ∃ v : YCoord (a+b+1) → TBasis →₀ ℤ, StabilizedGerm A a b v (normalList μ lam r l) := by
  obtain ⟨hle, hd, hsq, hH, hV⟩ := schurSupported_hook_iff.mp hc
  have hs : lam.size = μ.size + (hookShape r l).size := by rw [size_hookShape]; omega
  have hh : r = a + skewHEdges μ lam := by omega
  have hv : l = b + skewVEdges μ lam := by omega
  obtain ⟨⟨src⟩, ⟨tgt⟩⟩ := endpoint_orders hle hs hh hv hsq
  exact ⟨_, stabilizedGerm_of_orders A (WGA.windowGermTCw _ _ _ hle hs)
    hle hs hh hv hsq src tgt⟩

/-- A supported hook with multiplicity different from one has two
positive residual ranks, by the binomial formula for the multiplicity. -/
theorem positive_ranks_of_nontrivial (hc : 0 < _root_.lrCoeff μ (hookShape r l) lam)
    (hne : _root_.lrCoeff μ (hookShape r l) lam ≠ 1)
    (ha : a = r - skewHEdges μ lam) (hb : b = l - skewVEdges μ lam) :
    0 < a ∧ 0 < b := by
  obtain ⟨hle, hd, hsq, hH, hV⟩ := schurSupported_hook_iff.mp hc
  have hh : r = a + skewHEdges μ lam := by omega
  have hv : l = b + skewVEdges μ lam := by omega
  rw [lrCoeff_hook_of_edges hle hsq hd hh hv] at hne
  constructor
  · by_contra! h
    simp [show a = 0 by omega] at hne
  · by_contra! h
    simp [show b = 0 by omega] at hne

/-- **Refined geometric character for every hook of multiplicity greater
than one.** A single choice of tangent coordinates realizes the independent
matrix and normal characters. The scalar degree and physical weights are
recovered by projection. The K-polynomial identity is for the scheme
tangent cone before any restriction to a chamber. -/
theorem hook_germ_grading (hc : 1 < _root_.lrCoeff μ (hookShape r l) lam)
    (ha : a = r - skewHEdges μ lam) (hb : b = l - skewVEdges μ lam) :
    ∃ (A B : TangentCoordinates μ (hookShape r l) lam)
      (v : YCoord (a+b+1) → TBasis →₀ ℤ)
      (D : ConeGrading B (GermBasis (a+b+1) (NormalIndex μ lam r l))),
      StabilizedGerm A a b v (normalList μ lam r l) ∧
      GermGrading a b v (normalList μ lam r l) D := by
  have hpos := lt_trans zero_lt_one hc
  obtain ⟨ha', hb'⟩ := positive_ranks_of_nontrivial hpos hc.ne' ha hb
  obtain ⟨A⟩ := TangentCoordinates.nonempty μ (hookShape r l) lam
  obtain ⟨v, hg⟩ := stabilizedGerm_of_supported A hpos ha hb
  obtain ⟨B, D, h⟩ := hg.grading ha' hb'
  exact ⟨A, B, v, D, hg, h⟩

/-- A hook outside Schur support gives zero in all torus characters.
When sizes match, this uses the Horn inequalities on the union.
When sizes differ, zero is built into the definition. -/
theorem hook_torusCoefficient_zero {σ L : Type} [Fintype σ]
    {A : TangentCoordinates μ (hookShape r l) lam} (D : ConeGrading A L)
    (φ : QQt →+* Rat σ) (u : (L →₀ ℤ) →+ (σ → ℤ))
    (hc : ¬ 0 < _root_.lrCoeff μ (hookShape r l) lam) :
    torusCoefficient D φ u = 0 := by
  by_cases hs : lam.size = μ.size + (hookShape r l).size
  · exact torusCoefficient_off_union D φ u (fun hon => hc (StanleySmooth.Horn.positive_of_onUnion hs hon))
  rw [torusCoefficient_eq]
  simp [restrictedCoefficient, hs]

end SymFun.HookRibbon.Characters
