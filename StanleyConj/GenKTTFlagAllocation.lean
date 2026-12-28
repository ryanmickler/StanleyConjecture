import StanleyConj.GenKTTSchubert
import StanleyConj.GenKTTSectionBound
import StanleyConj.GenKTTJumpInterleave
import StanleyConj.GenKTTTransverseColumns
import StanleyConj.GenKTTAssembly

/-!
# Prescribed allocation from the global incidence plane

This module derives `FlagAllocation` from the index calculation for the complementary rows,
following `notes/geometric_ktt/horn_separation.md`, §§4–5. The closed incidence condition
`ColumnIncidence` follows from a cited theorem of Fulton in `GenKTTSchubert`. It is used twice.

* At row flags which are transverse to some column flag, it gives the planes needed for the
  restriction maps (`ColumnIncidence.planes`). Equal rows may be interleaved in an order different
  from that of the jumps.
* At the row flags chosen for the terminal decomposition, it bounds the selected inputs from below
  and the selected output from above in every column. These opposite bounds force the prescribed
  rows on all three diagrams (`ColumnIncidence.allocate`).

The upper bound for the determinant spaces is `flagSpanUpper_holds`, which uses a cited theorem of
Belkale. `GenKTTTangentSplit` proves the index calculation and concludes `flagAllocation_holds`.
-/

noncomputable section
namespace UnionCorr.KTT
open Module Finset StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flags

variable {T X Y : Triple} {a b w : ℕ}

/-- Let `T` be the row union of `Y` and `X`, with `T` and `Y` supported and fitting in rectangles
of width `w`. Then `ColumnIncidence T Y a b` implies `IncidencePlanes T X Y a b w`. If a row flag
is transverse to some column flag, inequality (7) turns the column bounds into equalities. The
rows selected by the plane are then exactly those of `Y`, although their positions among equal
rows may differ from those in a fixed interleaving. -/
theorem ColumnIncidence.planes (h : ColumnIncidence T Y a b)
    (ht : SupportedBox T (b+a) w) (hy : SupportedBox Y b w) (hu : RowUnion T [Y,X]) :
    IncidencePlanes T X Y a b w := by
  rintro F ⟨G,hG⟩
  obtain ⟨W,hd,hm,hn,hl⟩ := h F.val F.property
  have he : selectedTriple T F.val W = Y := ht.fac1_eq_of_transverse Y
    (lrCoeff_ne_zero_size hy.positive.ne').symm F.property G.property hG
    (flagSelection_jumpRows _ _ F.property) hm hn hl
  obtain ⟨D,hD⟩ := hu.exists_flagSplit_of_selectedTriple w F.property hd he
  exact ⟨D,W,hd,hD⟩

/-- **Allocation of the terminal pieces.** Let `T` be the row union of `X` and `Y`, all three
supported and fitting in rectangles of width `w > 0`, and assume `ColumnIncidence T Y a b`. For
every decomposition `l` of `T` into triples with proportional selections there are lists `x` and
`y` with row unions `X` and `Y` and an `Allocation T X Y l x y`. The allocation includes the
restriction maps for the common summands. The proof uses neither tangent dimensions nor the
factorization `c_T = c_X c_Y`. -/
theorem ColumnIncidence.allocate (h : ColumnIncidence T Y a b)
    (hw : 0 < w) (ht : SupportedBox T (b+a) w) (hx : SupportedBox X a w)
    (hy : SupportedBox Y b w) (hu : RowUnion T [X,Y])
    {l : List Triple} (hl : RowUnion T l) (hp : ∀ U ∈ l, Triple.proportionalSelections U) :
    ∃ x y, Allocation T X Y l x y ∧ RowUnion X x ∧ RowUnion Y y := by
  have hu' : RowUnion T [Y,X] := by simpa [RowUnion,add_comm] using hu
  obtain ⟨F,hF,hc⟩ := hl.simultaneousFlags ht hp
  obtain ⟨W,_,hm,hn,ho⟩ := h F hF
  obtain ⟨c,rfl,hs⟩ := hc W
  have hs' (p : FlagCut) (hpc : p ∈ c) : 0 < p.U.multiplicity :=
    (hp p.U (List.mem_map_of_mem hpc)).positive
  exact FlagCut.allocate_of_dominance hs' hl hu
    (fun j => (hm j).trans (hs j).1) (fun j => (hn j).trans (hs j).2.1)
    (fun j => (hs j).2.2.trans (ho j)) flagSpanUpper_holds hw ht hx hy (h.planes ht hy hu')

/-- If no rows are selected, every piece of `l` is assigned to the triple of complementary rows,
and no plane is needed. -/
theorem allocate_no_rows (T : Triple) {l : List Triple} (hl : RowUnion T l) :
    ∃ x y, Allocation T (fac1 T.1 T.2.1 T.2.2 ∅ ∅ ∅)
      (fac2 T.1 T.2.1 T.2.2 ∅ ∅ ∅) l x y ∧ RowUnion (fac1 T.1 T.2.1 T.2.2 ∅ ∅ ∅) x ∧
      RowUnion (fac2 T.1 T.2.1 T.2.2 ∅ ∅ ∅) y := by
  have he (ρ : YoungDiagram) (j : ℕ) : (subRowsCompl ρ ∅).colLen j = ρ.colLen j := by
    simpa [colLen_subRows] using colLen_subRows_add ρ ∅ j
  refine ⟨[],l,?_,by simp [RowUnion,fac1,colLen_subRows],?_⟩
  · clear hl
    induction l with
    | nil => exact .nil
    | cons _ _ ih => exact .right ih
  simpa only [fac2,RowUnion,he] using hl

/-- `FlagAllocation` follows from the hypothesis `positions`: for every set `I` of `a` labels less
than `b + a`, the complementary labels are the Schubert positions of the transposed Horn partition
of `I`. This is proved by `schubertPositions_complement` in `GenKTTTangentSplit`. The proof takes
`b` large enough that all labels in `I`, `J` and `K` are less than `b + a` and the complementary
diagrams have at most `b` rows. Some of the selected labels may belong to rows of length zero. -/
theorem flagAllocation_of_positions
    (positions : ∀ {a b : ℕ} (I : Finset ℕ), I.card = a → I ⊆ range (b+a) →
      SchubertPositions a b (range (b+a) \ I) (hornPart I).transpose) :
    FlagAllocation := by
  intro μ ν lam I J K hs _ hH hon hx hy l hl hp
  obtain ⟨hij,hjk,hpos⟩ := hH
  by_cases ha : 0 < I.card
  · let a := I.card
    let U := I ∪ J ∪ K
    let b := U.sup id + lam.length + 1
    let w := lam.rowLen 0 + 1
    have hub : U ⊆ range (b+a) := by
      intro i hi
      have h : i ≤ U.sup id := le_sup (f := id) hi
      exact mem_range.mpr (by dsimp [b]; omega)
    have hi : I ⊆ range (b+a) :=
      fun _ h => hub (mem_union_left _ (mem_union_left _ h))
    have hj : J ⊆ range (b+a) :=
      fun _ h => hub (mem_union_left _ (mem_union_right _ h))
    have hk : K ⊆ range (b+a) :=
      fun _ h => hub (mem_union_right _ h)
    have ht : SupportedBox (μ,ν,lam) (b+a) w :=
      ⟨Horn.positive_of_onUnion hs hon,by change lam.length ≤ b+a; dsimp [b]; omega,
        Nat.le_succ _⟩
    have hX : SupportedBox (fac1 μ ν lam I J K) a w := by
      refine ⟨hx,?_,(rowLen_zero_subRows_le lam K).trans (Nat.le_succ _)⟩
      change (subRows lam K).colLen 0 ≤ I.card
      rw [colLen_subRows, hij, hjk]
      exact card_le_card inter_subset_right
    have hY : SupportedBox (fac2 μ ν lam I J K) b w := by
      refine ⟨hy,?_,(rowLen_zero_subRows_le lam _).trans (Nat.le_succ _)⟩
      change (subRowsCompl lam K).colLen 0 ≤ b
      have h : (subRows lam K).colLen 0 + (subRowsCompl lam K).colLen 0 = lam.length :=
        colLen_subRows_add lam K 0
      dsimp [b]
      omega
    have hc := columnIncidence_of_positions ht ha (Nat.succ_pos _)
      (positions I rfl hi) (positions J hij.symm hj) (positions K (hij.trans hjk).symm hk)
      (by rwa [SchurFacts.lrCoeff_transpose])
    exact hc.allocate (Nat.succ_pos _) ht hX hY (rowUnion_factors _ _ _ _ _ _) hl hp
  have ei : I = ∅ := card_eq_zero.mp (by omega)
  have ej : J = ∅ := card_eq_zero.mp (by omega)
  have ek : K = ∅ := card_eq_zero.mp (by omega)
  subst I J K
  exact allocate_no_rows _ hl

end UnionCorr.KTT
