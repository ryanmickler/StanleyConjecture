import StanleyConj.HookRibbonInitialRankWindow

/-!
# The maximal diagonals of the two full squares

Codex, `bdd_circular_facets.md` §2, Lemma 3 at 52e4bc7 (unpublished). A
diagonal is indexed by row minus column. Its entries have increasing row
and column indices. The normal cells of a window are counted on each of
these diagonals separately.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix

variable {p : ℕ}

/-- Row minus column in a full square. -/
def diagIndex (e : Fin p × Fin p) := (e.1.val : ℤ) - e.2.val

/-- Diagonal indices present in the full square. -/
def diagIndices (p : ℕ) := univ.image (diagIndex (p := p))

/-- An increasing enumeration of a full diagonal. -/
structure DiagList (p : ℕ) (d : ℤ) where
  /-- Number of entries. -/
  n : ℕ
  /-- Row list. -/
  row : Fin n → Fin p
  /-- Column list. -/
  col : Fin n → Fin p
  /-- Rows strictly increase. -/
  hr : StrictMono row
  /-- Columns strictly increase. -/
  hc : StrictMono col
  /-- All entries have the given index. -/
  diag : ∀ j, (↑(row j).val : ℤ) - (col j).val = d
  /-- Every cell of the diagonal occurs. -/
  full : ∀ i j : Fin p, (i.val : ℤ) - j.val = d → ∃ k, row k = i ∧ col k = j

/-- Sort by row. The column follows from the diagonal index. -/
def diagList (p : ℕ) (d : ℤ) : DiagList p d := by
  classical
  let K := univ.filter fun i : Fin p => ∃ j : Fin p, (i.val : ℤ) - j.val = d
  let e := K.orderIsoOfFin rfl
  let row (i : Fin K.card) := (e i).val
  have ex (i : Fin K.card) : ∃ j : Fin p, ((row i).val : ℤ) - j.val = d :=
    (mem_filter.mp (e i).property).2
  choose col he using ex
  have hr : StrictMono row := fun _ _ h => e.strictMono h
  refine ⟨K.card,row,col,hr,?_,he,?_⟩
  · intro i j h
    have := hr h
    have := he i
    have := he j
    omega
  · intro i j h
    obtain ⟨k,hk⟩ := e.surjective ⟨i,mem_filter.mpr ⟨mem_univ _,j,h⟩⟩
    have hh : row k = i := congrArg Subtype.val hk
    exact ⟨k,hh,by have := he k; omega⟩

variable {d : ℤ}

/-- The list has no repeated cells. -/
theorem DiagList.injective (D : DiagList p d) :
    Function.Injective (fun j => (D.row j,D.col j)) :=
  fun _ _ h => D.hr.injective (congrArg Prod.fst h)

/-- Summing over a diagonal equals summing over its ordered list. -/
theorem DiagList.sum_eq {M : Type} [AddCommMonoid M] (D : DiagList p d)
    (f : Fin p × Fin p → M) :
    (∑ i, f (D.row i,D.col i)) = ∑ e : Fin p × Fin p with diagIndex e = d, f e := by
  apply sum_bij (fun i _ => (D.row i,D.col i))
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,D.diag i⟩
  · exact fun _ _ _ _ h => D.injective h
  · rintro ⟨i,j⟩ h
    obtain ⟨k,hk,hk'⟩ := D.full i j (mem_filter.mp h).2
    exact ⟨k,mem_univ _,Prod.ext hk hk'⟩
  · exact fun _ _ => rfl

namespace RankWindow

variable (W : RankWindow p) (D : DiagList p d)

/-- Normal cells on a single diagonal. -/
def normalSlice (d : ℤ) := W.normal.filter fun e => diagIndex e = d

/-- Each normal cell is counted once in the product of minors. -/
theorem normal_count : ∑ d ∈ diagIndices p, (W.normalSlice d).card = W.normal.card := by
  symm
  exact card_eq_sum_card_fiberwise (f := diagIndex) fun _ _ =>
    mem_image_of_mem diagIndex (mem_univ _)

/-- Positions in the diagonal list using a row of the window. -/
def rowHit := univ.filter fun j => (D.row j).val < W.rows

/-- Positions in the diagonal list using a column of the window. -/
def colHit := univ.filter fun j => W.l ≤ (D.col j).val ∧ (D.col j).val < W.cols

/-- The diagonal includes a segment of r extra cells before its
first normal cell, all within the window and outside its normal set. -/
theorem slice_extra (hn : (W.normalSlice d).Nonempty) :
    (W.normalSlice d).card + W.r ≤ (W.rowHit D ∩ W.colHit D).card := by
  obtain ⟨⟨i,j⟩,hij,hmin⟩ := (W.normalSlice d).exists_min_image (fun e => e.1.val) hn
  obtain ⟨hm,he⟩ := mem_filter.mp hij
  obtain ⟨⟨hi,hi'⟩,hj,hj'⟩ := (mem_filter.mp hm).2
  change (i.val : ℤ) - j.val = d at he
  change W.r ≤ i.val at hi
  change i.val < W.rows at hi'
  change W.l + W.r ≤ j.val at hj
  change j.val < W.cols at hj'
  let extra (a : Fin W.r) : Fin p × Fin p :=
    (⟨i.val-W.r+a.val,by omega⟩,⟨j.val-W.r+a.val,by omega⟩)
  let E := univ.image extra
  have hc : E.card = W.r := by
    have hf : Function.Injective extra := by
      intro a b h
      have hh := congrArg (fun x => x.1.val) h
      simp only [extra] at hh
      omega
    rw [show E = univ.image extra from rfl,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
  have hd : Disjoint (W.normalSlice d) E := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx'
    have := hmin _ hx
    simp only [extra] at this
    omega
  let f (k : Fin D.n) := (D.row k,D.col k)
  have sub : W.normalSlice d ∪ E ⊆ (W.rowHit D ∩ W.colHit D).image f := by
    rintro ⟨a,b⟩ hab
    have hv : a.val < W.rows ∧ W.l ≤ b.val ∧ b.val < W.cols ∧ (a.val : ℤ)-b.val = d := by
      rcases mem_union.mp hab with h|h
      · obtain ⟨hm,hx⟩ := mem_filter.mp h
        obtain ⟨⟨_,ha⟩,hb,hb'⟩ := (mem_filter.mp hm).2
        exact ⟨ha,le_trans (Nat.le_add_right _ _) hb,hb',hx⟩
      · obtain ⟨t,_,h⟩ := mem_image.mp h
        have h₁ := congrArg (fun x => x.1.val) h
        have h₂ := congrArg (fun x => x.2.val) h
        simp only [extra] at h₁ h₂
        omega
    obtain ⟨k,hk,hk'⟩ := D.full a b hv.2.2.2
    exact mem_image.mpr ⟨k,mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,by rw [hk]; exact hv.1⟩,
        mem_filter.mpr ⟨mem_univ _,by rw [hk']; exact ⟨hv.2.1,hv.2.2.1⟩⟩⟩,Prod.ext hk hk'⟩
  have h := (card_le_card sub).trans card_image_le
  rwa [card_union_of_disjoint hd,hc] at h

/-- Outside rows and outside columns are disjoint on a diagonal
meeting the normal cells. This uses the shape of the rectangle. -/
theorem slice_cover (hn : (W.normalSlice d).Nonempty) : W.rowHit D ∪ W.colHit D = univ := by
  obtain ⟨⟨i,j⟩,hij⟩ := hn
  obtain ⟨hm,he⟩ := mem_filter.mp hij
  obtain ⟨⟨_,hi⟩,hj,_⟩ := (mem_filter.mp hm).2
  change (i.val : ℤ) - j.val = d at he
  change i.val < W.rows at hi
  change W.l+W.r ≤ j.val at hj
  apply eq_univ_of_forall
  intro k
  have := D.diag k
  simp only [mem_union,rowHit,colHit,mem_filter,mem_univ,true_and]
  rcases W.shape with h|h <;> omega

/-- The minor on one maximal diagonal has order at least the
number of normal cells on it. -/
theorem slice_order {R : Type} [CommRing R] (A : Matrix (Fin p) (Fin p) R) :
    W.pivot A ^ D.n * (A.submatrix D.row D.col).det ∈ W.errors A ^ (W.normalSlice d).card := by
  by_cases hn : (W.normalSlice d).Nonempty
  · apply schurError_order _ _ _ _ _ _ (W.rowHit D) (W.colHit D)
    · exact fun _ hj _ hi => W.error_mem A (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have h := card_union_add_card_inter (W.rowHit D) (W.colHit D)
    rw [W.slice_cover D hn,card_univ,Fintype.card_fin] at h
    have := W.slice_extra D hn
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top

end RankWindow

end SymFun.HookRibbon.Circular
