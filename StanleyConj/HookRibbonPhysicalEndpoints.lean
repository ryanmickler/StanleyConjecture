import StanleyConj.HookRibbonNodes
import StanleyConj.HookRibbonNodalChamber

/-!
# The physical order of the source and target endpoints

We compare the source and target of the residual matrix in `HookRibbonModel` with
the component numbering in `HookRibbonNodes`. In French notation the source is the
rightmost skew cell of a bottom row. The target is the leftmost skew cell of a top
row. The matrix orders the components from right to left, reversing the node numbering.
This gives the diagonal and gap inequalities of
`Nodal.torusCoefficient_positive_plane`. Only the last step uses the rank counts.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open YoungDiagram Finset UnionCorr UnionCorr.Window

variable {μ lam : YoungDiagram} {r l a b : ℕ}

/-- In a fixed row the skew cells form the half-open interval of columns from the
inner row length to the outer row length. -/
private theorem skew_row {i j : ℕ} :
    (i, j) ∈ skewCells μ lam ↔ μ.rowLen i ≤ j ∧ j < lam.rowLen i := by
  simp [skewCells, mem_iff_lt_rowLen, and_comm]

/-- The source at the bottom of a component has neither a right neighbour nor
a skew neighbour below it. -/
def sourceAt (i : Fin (tops μ lam).card) : SourceEnd μ lam := by
  let e := botAt μ lam i
  have hb := mem_bots.mp (botAt_mem i)
  change μ.rowLen e < lam.rowLen e ∧ (e = 0 ∨ lam.rowLen e ≤ μ.rowLen (e - 1)) at hb
  refine ⟨⟨(e, lam.rowLen e - 1), skew_row.mpr (by omega)⟩, ?_, ?_⟩
  · intro h
    change (e, lam.rowLen e - 1 + 1) ∈ skewCells μ lam at h
    have := (skew_row.mp h).2
    omega
  · rintro ⟨⟨u,v⟩,hu⟩ he
    change (u + 1, v) = (e, lam.rowLen e - 1) at he
    obtain ⟨huv,rfl⟩ := Prod.mk.inj he
    have := (skew_row.mp hu).1
    rw [show u = e - 1 by omega] at this
    omega

/-- The target at the top of a component has neither an upper neighbour nor
a skew neighbour to its left. -/
def targetAt (i : Fin (tops μ lam).card) : TargetEnd μ lam := by
  let e := topAt μ lam i
  have ht := mem_tops.mp (topAt_mem i)
  change μ.rowLen e < lam.rowLen e ∧ lam.rowLen (e + 1) ≤ μ.rowLen e at ht
  refine ⟨⟨(e, μ.rowLen e), skew_row.mpr ⟨le_rfl, ht.1⟩⟩, ?_, ?_⟩
  · exact fun h => ht.2.not_gt (skew_row.mp h).2
  · rintro ⟨⟨u,v⟩,hu⟩ he
    change (u, v + 1) = (e, μ.rowLen e) at he
    obtain ⟨rfl,hh⟩ := Prod.mk.inj he
    have := (skew_row.mp hu).1
    omega

/-- The source endpoints are indexed without repetition by the ordered bottom rows. -/
theorem sourceAt_bijective (μ lam : YoungDiagram) :
    Function.Bijective (sourceAt (μ := μ) (lam := lam)) := by
  constructor
  · exact fun _ _ h => (botAt μ lam).injective
      (congrArg (fun x : SourceEnd μ lam => x.val.val.1) h)
  rintro ⟨⟨⟨u,v⟩,hu⟩,hr,hb⟩
  obtain ⟨hv,hl⟩ := skew_row.mp hu
  have he : v = lam.rowLen u - 1 := by
    by_contra h
    exact hr ((skew_row (i := u) (j := v + 1)).mpr (by omega))
  have he' : u ∈ bots μ lam := by
    refine mem_bots.mpr ⟨by omega, or_iff_not_imp_left.mpr fun h => ?_⟩
    by_contra! hn
    have := lam.rowLen_anti (u - 1) u (by omega)
    exact hb ⟨(u - 1, v), skew_row.mpr (by omega)⟩
      (Prod.ext (show u - 1 + 1 = u by omega) rfl)
  rw [← map_botAt] at he'
  obtain ⟨i, _, hi⟩ := mem_map.mp he'
  refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩
  change (botAt μ lam i, lam.rowLen (botAt μ lam i) - 1) = (u,v)
  rw [hi, he]

/-- The target endpoints are indexed without repetition by the ordered top rows. -/
theorem targetAt_bijective (μ lam : YoungDiagram) :
    Function.Bijective (targetAt (μ := μ) (lam := lam)) := by
  constructor
  · exact fun _ _ h => (topAt μ lam).injective
      (congrArg (fun x : TargetEnd μ lam => x.val.val.1) h)
  rintro ⟨⟨⟨u,v⟩,hu⟩,ht,hl⟩
  obtain ⟨hv,hw⟩ := skew_row.mp hu
  have he : v = μ.rowLen u := by
    by_contra h
    exact hl ⟨(u, v - 1), skew_row.mpr (by omega)⟩
      (Prod.ext rfl (show v - 1 + 1 = v by omega))
  have he' : u ∈ tops μ lam := by
    refine mem_tops.mpr ⟨by omega, ?_⟩
    by_contra! hn
    have := μ.rowLen_anti u (u + 1) (by omega)
    exact ht ((skew_row (i := u + 1) (j := v)).mpr (by omega))
  rw [← map_topAt] at he'
  obtain ⟨i, _, hi⟩ := mem_map.mp he'
  refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩
  change (topAt μ lam i, μ.rowLen (topAt μ lam i)) = (u,v)
  rw [hi, he]

/-- For the residual ranks of a supported hook the endpoints admit a simultaneous
order. Each target lies weakly to the left of and weakly above its own source.
For a later component its source lies strictly to the left of and strictly above
the earlier target. These are the diagonal and gap bounds for the plane chamber. -/
theorem physical_endpoint_orders (hle : μ ≤ lam)
    (hs : lam.size = μ.size + (hookShape r l).size)
    (hh : r = a + skewHEdges μ lam) (hv : l = b + skewVEdges μ lam)
    (hsq : NoSquare μ lam) :
    ∃ (src : Fin (a+b+1) ≃ SourceEnd μ lam) (tgt : Fin (a+b+1) ≃ TargetEnd μ lam),
      (∀ i, (tgt i).val.val.2 ≤ (src i).val.val.2 ∧ (src i).val.val.1 ≤ (tgt i).val.val.1) ∧
      ∀ i j, i < j → (src j).val.val.2 + 1 ≤ (tgt i).val.val.2 ∧
        (tgt i).val.val.1 + 1 ≤ (src j).val.val.1 := by
  let s := Equiv.ofBijective _ (sourceAt_bijective μ lam)
  let t := Equiv.ofBijective _ (targetAt_bijective μ lam)
  obtain ⟨⟨e⟩, _⟩ := endpoint_orders hle hs hh hv hsq
  have hc : a + b + 1 = (tops μ lam).card := by
    simpa using Fintype.card_congr (e.trans s.symm)
  let f := (finCongr hc).trans Fin.revPerm
  refine ⟨f.trans s, f.trans t, ?_, ?_⟩
  · intro i
    change μ.rowLen (topAt μ lam (f i)) ≤ lam.rowLen (botAt μ lam (f i)) - 1 ∧
      botAt μ lam (f i) ≤ topAt μ lam (f i)
    have h := (botAt_le_topAt_iff (f i) (f i)).mpr le_rfl
    have := out_lt (topAt_mem (f i)) h
    exact ⟨by omega, h⟩
  · intro i j hij
    change lam.rowLen (botAt μ lam (f j)) - 1 + 1 ≤ μ.rowLen (topAt μ lam (f i)) ∧
      topAt μ lam (f i) + 1 ≤ botAt μ lam (f j)
    have h : topAt μ lam (f i) < botAt μ lam (f j) := by
      rw [← not_le, botAt_le_topAt_iff, not_le]
      change (Fin.rev ((finCongr hc) j)) < Fin.rev ((finCongr hc) i)
      simpa using hij
    have := in_le (topAt_mem (f i)) h
    have := (mem_bots.mp (botAt_mem (f j))).1
    exact ⟨by omega, h⟩

end SymFun.HookRibbon.Nodal
