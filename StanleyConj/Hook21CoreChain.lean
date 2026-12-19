import StanleyConj.GenGrMaps
import StanleyConj.Hook21MacKChain
import StanleyConj.UnionMacEquivariantCone
import StanleyConj.ZetaCore
import StanleyConj.Hook21CoreObserver
import StanleyConj.Hook21Pieri

/-!
# The chain of tangent-cone isomorphisms at the core

At the core `T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`, `n = m + 3`, this file composes the window germ
theorem (`WGA.windowGermTCw`), Lemma 2.1 (`KTT.hookModel`) and Lemma 2.2 (`schurTCw`) of
`ktt_tangent_cones_note.tex` (ours, unpublished, version of 8 December 2026) with the passage from
the chart to tangent coordinates (`TangentCoordinates.cone_equiv`). The result, `coreChain`, is a
pair of graded maps (`GrMaps`) between

* the ring of the tangent cone of the union correspondence at `T_n`, in tangent coordinates `A`,
  times the `n²` free coordinates of `𝔤𝔩_S`, and
* the ring of `TC_0 Y_n` times free coordinates,

for the plane weights refined by the total degree. The coordinates of `Y_n` have the weights
`StairTC.wYT n`, those of the torus of `Y_n` through `stairHom n` (`stripHom_core`). The proof
follows the proof of `kClassStrip` (`Hook21MacKChain.lean`), with graded maps in place of
`K`-polynomials. It also records the balance of the weights from the same proof. The free
factors on the two sides are cancelled in `Hook21CoreGrading.lean`, which moves the torus of `Y_n`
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

/-- Weights with no total-degree part refine to nonzero weights. -/
theorem refineW_ne_zero' {σ : Type*} {w : σ → TBasis →₀ ℤ} (h : ∀ v, w v TBasis.deg = 0) :
    ∀ v, refineW TBasis.deg w v ≠ 0 :=
  Window.refineW_ne_zero w h

/-- Refining weights by the total degree is composing with `addDeg`. -/
theorem addDeg_comp {σ : Type*} (w : σ → TBasis →₀ ℤ) : addDeg ∘ w = refineW TBasis.deg w := rfl

/-- The refinement of `Sum.elim` is the `Sum.elim` of the refinements. -/
theorem refineW_sumElim {α β : Type*} (wa : α → TBasis →₀ ℤ) (wb : β → TBasis →₀ ℤ) :
    refineW TBasis.deg (Sum.elim wa wb) =
      Sum.elim (refineW TBasis.deg wa) (refineW TBasis.deg wb) := by
  funext v; rcases v with v | v <;> rfl

/-- **The chain at the core** (`n = m + 3`). For tangent coordinates `A` of
`T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`, there are free coordinates `F` with weights of total degree
`1` and graded maps between the ring of the tangent cone of the union correspondence at `T_n`, in
the coordinates of `A`, times the free coordinates of `𝔤𝔩_S`, and the ring of `TC_0 Y_n` times the
free coordinates `F`. The coordinates of `Y_n` have the weights `StairTC.wYT n` (the torus of
`Y_n` through `stairHom n`, refined by the total degree). The weights balance: the weights
`vtWts` of the tangent space and those of `𝔤𝔩_S` are the weights of `Y_n`, of `F` and of the
linear equations `coreLinWts m` (`extWeights_core`), all refined by the total degree.

The proof composes `TangentCoordinates.cone_equiv`, `WGA.windowGermTCw`, `KTT.hookModel` and
`schurTCw` at `T_n`, as in the proof of `kClassStrip`, and takes the balance from the same
proof (`Balance.charBalance`, `extWeightsTable`). -/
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
  obtain ⟨hs, hsize, -⟩ := Core.lShaped_stair (m := m + 2) (by omega)
  replace hsize : (stair (m + 3)).size = (stair (m + 2)).size + (m + 1 + 2) := hsize
  let μ := stair (m + 2)
  let ν := hook21 (m + 1)
  let lam := stair (m + 3)
  have hsizeν : lam.size = μ.size + ν.size := by rw [Hook21.hook21_size_eq]; exact hsize
  have hcard : Fintype.card (Window.Skew μ lam) = m + 1 + 2 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hs.1)]
    show (stair (m + 3)).size - (stair (m + 2)).size = m + 1 + 2
    omega
  let ι : Window.Skew μ lam ≃ Fin (m + 1 + 2) := Fintype.equivFinOfCardEq hcard
  have hn : (KTT.stripCols μ lam).card = m + 3 := by
    rw [Core.stripCols_stair, Finset.card_range]
  -- the passage to tangent coordinates
  obtain ⟨e0, he0⟩ := A.cone_equiv
  have hA0 : ∀ i, A.weight i ≠ 0 := fun i h => by
    have := A.degree i
    rw [h] at this
    simp at this
  let P0 := (GrMaps.nonempty_of_equiv (refineW_ne_zero' (wT_deg μ ν lam)) hA0 A.homogeneous e0
    he0).some
  let P := ((P0.symm.sumFree (κ := Window.Skew μ lam × Window.Skew μ lam)
      (refineW TBasis.deg (Window.glWt μ lam))).trans
    (GrMaps.ofEq (tangentConeIdeal_map_rename_inl _).symm)).castW rfl
      (refineW_sumElim (wT μ ν lam) (Window.glWt μ lam)).symm
  -- the window germ theorem
  obtain ⟨LW, eW, hLW0, hLWch, heW⟩ := WGA.windowGermTCw μ ν lam hs.1 hsizeν
  have hT0 : ∀ v, Sum.elim (wT μ ν lam) (Window.glWt μ lam) v TBasis.deg = 0 := by
    rintro (v | p)
    · exact wT_deg _ _ _ v
    · exact Window.glWt_deg μ lam p
  have hW0 : ∀ v, Sum.elim (Window.wA μ ν lam) LW v TBasis.deg = 0 := by
    rintro (v | v)
    · exact Window.wA_deg μ ν lam v
    · exact hLW0 v
  have hJW : IsHomogeneousIdeal (refineW TBasis.deg (Sum.elim (Window.wA μ ν lam) LW))
      (tangentConeIdeal ((Window.Aideal μ ν lam).map (rename Sum.inl))) := by
    rw [tangentConeIdeal_map_rename_inl, refineW_sumElim]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ (Window.TCA_homogeneous μ ν lam)
  let W := (((GrMaps.nonempty_of_equiv (refineW_ne_zero' hT0) (refineW_ne_zero' hW0) hJW eW
    heW).some).trans (GrMaps.ofEq (tangentConeIdeal_map_rename_inl _))).castW rfl
      (refineW_sumElim _ _)
  -- Lemma 2.2 at `ϱ = 0`
  obtain ⟨LS, eS, hlS, hLSch, heS⟩ := schurTCw μ lam (m + 1) (m + 3) hn (by omega) hs hsize ι
  have hstrip0 : ∀ y : YCoord (m + 3), KTT.stripHom μ lam hn (wY y) TBasis.deg = 0 :=
    fun y => stripHom_deg μ lam hn _
  have hhook0 : ∀ y : YCoord (m + 1 + 2), KTT.hookHom μ lam ι (wY y) TBasis.deg = 0 :=
    fun y => hookHom_deg μ lam ι _
  have hLS0 : ∀ j, LS j TBasis.deg = 0 :=
    deg_of_char LS _ hLSch ((deg0_ex (wt2_deg 0 1)).mul
      (((deg0_qChar _).mul (deg0_conj (deg0_qChar _))).sub
        ((deg0_qChar _).mul (deg0_conj (deg0_qChar _)))))
  have hYS : IsHomogeneousIdeal (refineW TBasis.deg (fun y => KTT.stripHom μ lam hn (wY y)))
      (tangentConeIdeal (Yideal (m + 3))) :=
    isHomogeneousIdeal_tangentConeIdeal _ _ hstrip0 _
      (isHomogeneousIdeal_comp wY (KTT.stripHom μ lam hn) (Yideal (m + 3)) (Yideal_homogeneous _))
  have hSd0 : ∀ v, wYL (KTT.stripHom μ lam hn) LS v TBasis.deg = 0 := by
    rintro (v | v)
    exacts [hstrip0 v, hLS0 v]
  have hJSr : IsHomogeneousIdeal (refineW TBasis.deg (wYL (KTT.stripHom μ lam hn) LS))
      (tangentConeIdeal (YLideal (m + 3) _)) := by
    rw [YLideal, tangentConeIdeal_map_rename_inl, wYL, refineW_sumElim]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ hYS
  have heS' := isEquivariant_refine _ _ (isHomogeneousIdeal_of_refine _ hSd0 _ hJSr) eS hlS heS
  have hIS := (StairTC.exists_maps_of_equiv _ _ (refineW_ne_zero' hhook0)
    (refineW_ne_zero' hSd0) _ _ hJSr eS heS').1
  have hYT : refineW TBasis.deg (fun y => KTT.stripHom μ lam hn (wY y)) = wYT (m + 3) := by
    rw [stripHom_core]; rfl
  let S := (((GrMaps.nonempty_of_equiv (refineW_ne_zero' hhook0) (refineW_ne_zero' hSd0) hJSr eS
    heS').some).trans (GrMaps.ofEq (by rw [YLideal, tangentConeIdeal_map_rename_inl]))).castW rfl
      (by rw [wYL, refineW_sumElim, hYT])
  -- Lemma 2.1
  obtain ⟨eM, hlM, heM⟩ := KTT.hookModel μ lam (m + 1) hs.1 hsize ι
  have hMd0 : ∀ v, wYL (KTT.hookHom μ lam ι) (stairL (m + 1 + 2)) v TBasis.deg = 0 := by
    rintro (v | v)
    exacts [hhook0 v, stairL_deg _ v]
  have htc : tcAt (YLideal (m + 1 + 2) (m + 1 + 2 - 1)) (KTT.yPt μ lam ι) =
      (tcAt (Yideal (m + 1 + 2)) (KTT.yPtY μ lam ι)).map (rename Sum.inl) := by
    rw [KTT.yPt, tcAt_YLideal, tangentConeIdeal_map_rename_inl]
    rfl
  have hJMr : IsHomogeneousIdeal (refineW TBasis.deg (wYL (KTT.hookHom μ lam ι) (stairL _)))
      (tcAt (YLideal (m + 1 + 2) (m + 1 + 2 - 1)) (KTT.yPt μ lam ι)) := by
    rw [htc, wYL, refineW_sumElim]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ hIS
  have heM' := isEquivariant_refine _ _ (isHomogeneousIdeal_of_refine _ hMd0 _ hJMr) eM hlM heM
  let M := ((((GrMaps.nonempty_of_equiv (refineW_ne_zero' (Window.wA_deg μ ν lam))
    (refineW_ne_zero' hMd0) hJMr eM heM').some).trans (GrMaps.ofEq htc)).castW rfl
      (by rw [wYL, refineW_sumElim])).sumFree (κ := Fin (2 * μ.size + ν.size))
        (refineW TBasis.deg LW) |>.assocFree
  -- the composite
  refine ⟨_, inferInstance, inferInstance,
    Sum.elim (refineW TBasis.deg LS) (Sum.elim (refineW TBasis.deg (stairL (m + 1 + 2)))
      (refineW TBasis.deg LW)), ?_, ?_, ⟨(P.trans (W.trans (M.trans (S.sumFree _).assocFree)))⟩⟩
  · rintro (j | j | j)
    · exact refineW_deg _ hLS0 j
    · exact refineW_deg _ (stairL_deg _) j
    · exact refineW_deg _ hLW0 j
  -- the balance of the weights, as in the proof of `kClassStrip`
  have hbalM : vtWts μ ν lam +
        (Finset.univ : Finset (Window.Skew μ lam × Window.Skew μ lam)).val.map (Window.glWt μ lam) =
      (Finset.univ : Finset (Fin (2 * μ.size + ν.size))).val.map LW +
        (Finset.univ : Finset (Fin (m + 1 + 2 - 1))).val.map (stairL (m + 1 + 2)) +
        (Finset.univ : Finset (YCoord (m + 3))).val.map
          (fun y => KTT.stripHom μ lam hn (wY y)) +
        (Finset.univ : Finset (Fin ((m + 1 + 2 - (m + 3)) ^ 2 + 2 * (m + 1 + 2 - (m + 3)) *
          (m + 3)))).val.map LS +
        extWeights μ lam hn (m + 1) := by
    apply multiset_eq_of_char
    simp only [Multiset.map_add, Multiset.sum_add, ← sum_ex_eq]
    rw [Balance.charBalance μ lam (m + 1) (m + 3) hn hL, hLWch, hLSch,
      extWeightsTable μ lam (m + 1) (m + 3) hn hL]
  have hext : extWeights μ lam hn (m + 1) = coreLinWts m := extWeights_core m hn
  rw [hext] at hbalM
  have h := congrArg (Multiset.map addDeg) hbalM
  simp only [Multiset.map_add, Multiset.map_map, addDeg_comp] at h
  rw [← hYT, TSProof.univ_val_map_sumElim, TSProof.univ_val_map_sumElim]
  refine h.trans ?_
  abel
end

end Zeta

end UnionCorr
