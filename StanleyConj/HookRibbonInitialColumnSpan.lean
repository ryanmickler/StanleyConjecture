import StanleyConj.HookRibbonInitialRectangleRanks

/-!
# Interval kernel columns

Codex, `bdd_circular_facets.md` §4 following (4), commit 52e4bc7
(unpublished). A normalized relation beginning at i and ending at or
before u exists precisely when discarding column i leaves the interval
rank unchanged.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix Module

variable {p : ℕ} {S : Finset (LSite p)} {pos t : Bool} {x : NCoord p → ℂ}
  {A : Matrix (Fin p) (Fin p) ℂ} {i : Fin p} {u : ℕ}

/-- The columns with indices in the inclusive interval from l to u. -/
def colInterval (p l u : ℕ) : Finset (Fin p) :=
  univ.filter fun j => l ≤ j.val ∧ j.val ≤ u

/-- Column space of an interval of the full square. -/
def colSpan (A : Matrix (Fin p) (Fin p) ℂ) (l u : ℕ) : Submodule ℂ (Fin p → ℂ) :=
  Submodule.span ℂ (A.col '' (colInterval p l u : Set (Fin p)))

/-- Padding adds only zero columns to the interval span. -/
theorem colSpan_finrank (A : Matrix (Fin p) (Fin p) ℂ) (l u : ℕ) :
    finrank ℂ (colSpan A l u) = (rectPad A false l u).rank := by
  rw [Matrix.rank_eq_finrank_span_cols]
  suffices colSpan A l u = Submodule.span ℂ (Set.range (rectPad A false l u).col) by rw [this]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply Submodule.subset_span
    refine ⟨i,?_⟩
    have hh := (mem_filter.mp hi).2
    funext j
    simp [Matrix.col,rectPad,hh]
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : l ≤ i.val ∧ i.val ≤ u
    · have he : (rectPad A false l u).col i = A.col i := by
        funext j
        simp [Matrix.col,rectPad,h]
      rw [he]
      exact Submodule.subset_span ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · have he : (rectPad A false l u).col i = 0 := by
        funext j
        simp [Matrix.col,rectPad,h]
      rw [he]
      exact zero_mem _

/-- The rank equality for adjacent column intervals is equivalent
to the initial column being spanned by the later columns. -/
theorem colSpan_drop_iff (A : Matrix (Fin p) (Fin p) ℂ) (i : Fin p) (hu : i.val ≤ u) :
    finrank ℂ (colSpan A i.val u) = finrank ℂ (colSpan A (i.val+1) u) ↔
      A.col i ∈ colSpan A (i.val+1) u := by
  have hle : colSpan A (i.val+1) u ≤ colSpan A i.val u := by
    apply Submodule.span_mono
    apply Set.image_mono
    intro j hj
    have hh := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  constructor
  · intro he
    rw [Submodule.eq_of_le_of_finrank_eq hle he.symm]
    exact Submodule.subset_span ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl,hu⟩,rfl⟩
  · intro he
    have hge : colSpan A i.val u ≤ colSpan A (i.val+1) u := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      by_cases h : j = i
      · rwa [h]
      have hh := (mem_filter.mp hj).2
      exact Submodule.subset_span ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩
    rw [le_antisymm hge hle]

/-- A normalized linear relation supported in the interval [i,u].
The right endpoint is allowed to be an upper bound. -/
structure KernelColumn (A : Matrix (Fin p) (Fin p) ℂ) (i : Fin p) (u : ℕ)
    (v : Fin p → ℂ) : Prop where
  /-- The first entry is normalized to one. -/
  first : v i = 1
  /-- The support lies in the specified interval. -/
  bounds : ∀ j, v j ≠ 0 → i ≤ j ∧ j.val ≤ u
  /-- The column combination vanishes. -/
  relation : ∑ j, v j • A.col j = 0

/-- Column dependence gives a relation with the correct support,
and conversely. -/
theorem kernelColumn_iff_mem (A : Matrix (Fin p) (Fin p) ℂ) (i : Fin p) (hu : i.val ≤ u) :
    (∃ v, KernelColumn A i u v) ↔ A.col i ∈ colSpan A (i.val+1) u := by
  let J := colInterval p (i.val+1) u
  have hn : i ∉ J := by simp [J,colInterval]
  have hs (v : Fin p → ℂ) (hv : ∀ j, v j ≠ 0 → i ≤ j ∧ j.val ≤ u) :
      ∑ j, v j • A.col j = v i • A.col i + ∑ j ∈ J, v j • A.col j := by
    rw [← sum_insert hn (f := fun j => v j • A.col j)]
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    have h0 : v j = 0 := by
      by_contra he
      have := hv j he
      apply hj
      simp only [mem_insert,J,colInterval,mem_filter,mem_univ,true_and]
      omega
    rw [h0,zero_smul]
  rw [colSpan,Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun j => -v j,?_⟩
    have he := hv.relation
    rw [hs v hv.bounds,hv.first,one_smul] at he
    simp only [neg_smul,sum_neg_distrib]
    exact (eq_neg_of_add_eq_zero_left he).symm
  · rintro ⟨c,hc⟩
    let v (j : Fin p) := if j = i then (1 : ℂ) else if j ∈ J then -c j else 0
    have hb (j : Fin p) (hj : v j ≠ 0) : i ≤ j ∧ j.val ≤ u := by
      by_cases h : j = i
      · subst j; exact ⟨le_rfl,hu⟩
      have he : j ∈ J := by by_contra hn; exact hj (by simp [v,h,hn])
      have := (mem_filter.mp he).2
      omega
    refine ⟨v,by simp [v],hb,?_⟩
    have hsum : ∑ j ∈ J, v j • A.col j = ∑ j ∈ J, -c j • A.col j := by
      refine sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun he => hn (he ▸ hj)
      simp [v,hne,hj]
    rw [hs v hb,hsum]
    simp only [neg_smul,sum_neg_distrib]
    change (∑ j ∈ J, c j • A.col j) = A.col i at hc
    rw [show v i = 1 by simp [v],one_smul,hc,add_neg_cancel]

/-- The interval condition on a point of V° depends only on the two
chain lengths, so all such points admit the same upper endpoints. -/
theorem lineExact_kernelColumn_iff (hx : x ∈ lineExact pos S) (t : Bool) (i : Fin p)
    (hu : i.val ≤ u) :
    (∃ v, KernelColumn (localBlocks pos x t) i u v) ↔
      rectLength S t false i.val u = rectLength S t false (i.val+1) u := by
  rw [kernelColumn_iff_mem _ _ hu,← colSpan_drop_iff _ _ hu,colSpan_finrank,colSpan_finrank,
    lineExact_rank hx,lineExact_rank hx]

end SymFun.HookRibbon.Circular
