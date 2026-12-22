import StanleyConj.GenGrMaps
import StanleyConj.Hook21MacKChain
import StanleyConj.UnionMacEquivariantCone
import StanleyConj.ZetaCore
import StanleyConj.Hook21CoreObserver
import StanleyConj.Hook21Pieri

/-!
# The chain of tangent-cone isomorphisms at the core

At the core `T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`, `n = m + 3`, this file composes the chain of
tangent-cone isomorphisms at an L-shaped triple (`lShapedChain`, `ZetaClass.lean`) with the passage
from the chart to tangent coordinates (`TangentCoordinates.cone_equiv`). The result, `coreChain`, is
a pair of graded maps (`GrMaps`) between

* the ring of the tangent cone of the union correspondence at `T_n`, in tangent coordinates `A`,
  times the `n²` free coordinates of `𝔤𝔩_S`, and
* the ring of `TC_0 Y_n` times free coordinates,

for the plane weights refined by the total degree. The coordinates of `Y_n` have the weights
`StairTC.wYT n`, those of the torus of `Y_n` through `stairHom n` (`stripHom_core`). It also
records the balance of the weights, in which `extWeights` is `coreLinWts` (`extWeights_core`). The
free factors on the two sides are cancelled in `Hook21CoreGrading.lean`, which moves the torus of `Y_n`
to tangent coordinates (`coreEquivariantK`).
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

noncomputable section

open Classical StairTC MacK ClassAux

set_option linter.unusedSectionVars false

/-! ## The strip at the core -/

/-- The strip columns of `δ_{m+3}/δ_{m+2}` in the order of `KTT.stripCol`: the `i`-th is
`m + 2 - i`. -/
theorem stripCol_core (m : ℕ) (hn : (KTT.stripCols (stair (m + 2)) (stair (m + 3))).card = m + 3)
    (i : Fin (m + 3)) : KTT.stripCol (stair (m + 2)) (stair (m + 3)) hn i = m + 2 - i := by
  have h := Finset.orderEmbOfFin_unique hn (f := fun x : Fin (m + 3) => (x : ℕ))
    (fun x => by rw [Core.stripCols_stair]; exact Finset.mem_range.2 x.2) Fin.val_strictMono
  unfold KTT.stripCol
  rw [← congrFun h i.rev, Fin.val_rev]
  omega

/-- **At the core the strip characters are those of the staircase theorem**:
`KTT.stripHom (δ_{m+2}) (δ_{m+3}) = stairHom (m + 3)`. -/
theorem stripHom_core (m : ℕ) (hn : (KTT.stripCols (stair (m + 2)) (stair (m + 3))).card = m + 3) :
    KTT.stripHom (stair (m + 2)) (stair (m + 3)) hn = stairHom (m + 3) := by
  unfold KTT.stripHom KTT.gHom stairHom cornerHom
  congr 2
  funext b
  rcases b with i | j | _
  · simp only [stripCol_core, StairTC.WeightsAux.colLen_stair]
    have hi := i.2
    congr 2 <;> push_cast <;> omega
  · simp only [stripCol_core, StairTC.WeightsAux.colLen_stair]
    have hj := j.2
    congr 1 <;> push_cast <;> omega
  · rfl

/-- The plane weights of the linear equations of the tangent space of the core
`T_{m+3} = (δ_{m+2}, (2, 1^{m+1}); δ_{m+3})`: `ε₁`, `ε₂` and `(i + 1) ε₂` for `i = 1, …, m`. -/
def coreLinWts (m : ℕ) : Multiset (TBasis →₀ ℤ) :=
  {wt2 1 0, wt2 0 1} + (Finset.Icc 1 m).val.map fun i : ℕ => wt2 0 ((i : ℤ) + 1)

/-- **The exterior weights at the core** (`extWeights`, zeta report Theorem 5.1): at
`T_{m+3}` there are no exterior boxes (`Core.sdiff_coreMu_stair`, `Core.sdiff_coreLam_stair`,
`Core.nuExt_stair`), and the observer `b_i = (m + 1 - i, 0)` of `ν = (2, 1^{m+1})` has arm `0`
and leg `i`, so `-L_{b_i} = (i + 1) ε₂`. -/
theorem extWeights_core (m : ℕ)
    (hn : (KTT.stripCols (stair (m + 2)) (stair (m + 3))).card = m + 3) :
    extWeights (stair (m + 2)) (stair (m + 3)) hn (m + 1) = coreLinWts m := by
  have h1 : (stair (m + 2)).cells \ coreMu (stair (m + 2)) (stair (m + 3)) hn = ∅ :=
    Core.sdiff_coreMu_stair (m := m + 2) hn
  have h2 : (stair (m + 3)).cells \ coreLam (stair (m + 2)) (stair (m + 3)) hn = ∅ :=
    Core.sdiff_coreLam_stair (m := m + 2) hn
  have h3 : nuExt (stair (m + 2)) (stair (m + 3)) hn (m + 1) = ∅ :=
    Core.nuExt_stair (m := m + 2) hn
  have hv : v0 (stair (m + 2)) (stair (m + 3)) hn = 1 := Core.v0_stair (m := m + 2) hn
  unfold extWeights
  rw [h1, h2, h3, coreLinWts]
  simp only [Finset.empty_val, Multiset.map_zero, zero_add]
  congr 1
  rw [show m + 3 - 3 = m by omega]
  refine Multiset.map_congr rfl fun i hi => ?_
  rw [Finset.mem_val, Finset.mem_Icc] at hi
  have hrow : nuBRow (stair (m + 2)) (stair (m + 3)) hn (m + 1) i = m + 1 - i := by
    unfold nuBRow; rw [hv]; omega
  have harm : (hook21 (m + 1)).arm (m + 1 - i, 0) = 0 := by
    simp only [YoungDiagram.arm, hook21_rowLen_of_pos (k := m + 1) (i := m + 1 - i) (by omega)
      (by omega)]
  have hleg : ((hook21 (m + 1)).leg (m + 1 - i, 0) : ℤ) = i := by
    unfold YoungDiagram.leg
    rw [hook21_colLen_zero]
    omega
  rw [hrow, lW, harm, hleg]
  simp

/-! ## The chain -/

/-- **The chain at the core** (`n = m + 3`). For tangent coordinates `A` of
`T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`, there are free coordinates `F` with weights of total degree
`1` and graded maps between the ring of the tangent cone of the union correspondence at `T_n`, in
the coordinates of `A`, times the free coordinates of `𝔤𝔩_S`, and the ring of `TC_0 Y_n` times the
free coordinates `F`. The coordinates of `Y_n` have the weights `StairTC.wYT n` (the torus of
`Y_n` through `stairHom n`, refined by the total degree). The weights balance: the weights
`vtWts` of the tangent space and those of `𝔤𝔩_S` are the weights of `Y_n`, of `F` and of the
linear equations `coreLinWts m` (`extWeights_core`), all refined by the total degree.

The proof composes `TangentCoordinates.cone_equiv` with `lShapedChain` at `T_n`, for
`WGA.windowGermTCw`, `KTT.hookModel`, `schurTCw` and `Balance.charBalance`. -/
theorem coreChain (m : ℕ)
    (A : TangentCoordinates (stair (m + 2)) (hook21 (m + 1)) (stair (m + 3))) :
    ∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F) (wF : F → TBasis →₀ ℤ),
      (∀ f, wF f TBasis.deg = 1) ∧
      (vtWts (stair (m + 2)) (hook21 (m + 1)) (stair (m + 3))).map addDeg +
          Finset.univ.val.map
            (refineW TBasis.deg (Window.glWt (stair (m + 2)) (stair (m + 3)))) =
        Finset.univ.val.map (wYT (m + 3)) + Finset.univ.val.map wF + (coreLinWts m).map addDeg ∧
      Nonempty (GrMaps
        (Sum.elim A.weight (refineW TBasis.deg (Window.glWt (stair (m + 2)) (stair (m + 3)))))
        (Sum.elim (wYT (m + 3)) wF)
        (A.coneIdeal.map (rename (Sum.inl : A.Coord → A.Coord ⊕
          (Window.Skew (stair (m + 2)) (stair (m + 3)) ×
            Window.Skew (stair (m + 2)) (stair (m + 3))))))
        ((tangentConeIdeal (Yideal (m + 3))).map
          (rename (Sum.inl : YCoord (m + 3) → YCoord (m + 3) ⊕ F)))) := by
  have hL : LShaped (stair (m + 2)) (stair (m + 3)) (m + 1) := Core.lShaped_stair (m := m + 2)
    (by omega)
  have hn : (KTT.stripCols (stair (m + 2)) (stair (m + 3))).card = m + 3 := by
    rw [Core.stripCols_stair, Finset.card_range]
  have hYT : refineW TBasis.deg
      (fun y => KTT.stripHom (stair (m + 2)) (stair (m + 3)) hn (wY y)) = wYT (m + 3) := by
    rw [stripHom_core]; rfl
  obtain ⟨F, i1, i2, wF, hF, hbal, ⟨P⟩⟩ := lShapedChain WGA.windowGermTCw KTT.hookModel schurTCw
    Balance.charBalance _ _ (m + 1) (m + 3) hn hL
  obtain ⟨e0, he0⟩ := A.cone_equiv
  have hA0 : ∀ i, A.weight i ≠ 0 := fun i => LinCone.ne_zero_of_deg (A.degree i)
  let P0 := (GrMaps.nonempty_of_equiv (refineW_ne_zero' (wT_deg _ _ _)) hA0 A.homogeneous e0
    he0).some
  rw [hYT, extWeights_core] at hbal
  exact ⟨F, i1, i2, wF, hF, hbal, ⟨((P0.symm.sumFree _).trans P).castW rfl (by rw [hYT])⟩⟩

end

end Zeta

end UnionCorr
