import StanleyConj.HookRibbonInitialRectangleLimit
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Realizing rectangle ranks as chain lengths

Codex, `bdd_circular_facets.md` §§3–4, at 52e4bc7 (unpublished). The
exact locus was specified by increasing minors. Zero padding lets us use
square matrices and ordinary rank for both the column intervals and the
upper right corners in (2)–(3).
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {p k : ℕ} {S : Finset (LSite p)} {pos : Bool} {x : NCoord p → ℂ}

/-- Reordering an injective list of indices gives a strictly increasing list. -/
theorem sorted_indices {r : Fin k → Fin p} (hr : Function.Injective r) :
    StrictMono (r ∘ Tuple.sort r) :=
  fun _ _ hij => (Tuple.monotone_sort r hij.le).lt_of_ne
    ((hr.comp (Tuple.sort r).injective).ne hij.ne)

/-- Nonzero minors can be indexed by increasing row and column lists
without changing their size. -/
theorem sorted_minor_of_rank (A : Matrix (Fin p) (Fin p) ℂ) (hk : k ≤ A.rank) :
    ∃ r s : Fin k → Fin p, StrictMono r ∧ StrictMono s ∧ (A.submatrix r s).det ≠ 0 := by
  by_contra! hn
  apply hk.not_gt
  apply Pivot.rank_lt_of_minors
  intro r s hr hs
  let M := A.submatrix (r ∘ Tuple.sort r) (s ∘ Tuple.sort s)
  have he : M.det = 0 := hn _ _ (sorted_indices hr) (sorted_indices hs)
  have hh : A.submatrix r s =
      (M.submatrix (Tuple.sort r).symm id).submatrix id (Tuple.sort s).symm := by
    ext i j
    simp [M]
  rw [hh,Matrix.det_permute',Matrix.det_permute,he,mul_zero,mul_zero]

/-- Retain only the indicated column interval or upper right corner. -/
def rectPad (A : Matrix (Fin p) (Fin p) ℂ) (corner : Bool) (l u : ℕ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j => if l ≤ j.val ∧ (if corner then i.val else j.val) ≤ u
    then A i j else 0

/-- A diagonal in a rectangle places its entire square submatrix
inside the same rectangle. -/
theorem rectPad_submatrix (A : Matrix (Fin p) (Fin p) ℂ) (corner : Bool) (l u : ℕ)
    {s r : Fin k → Fin p} (hv : ∀ i, inLineRect corner l u (s i) (r i)) :
    (rectPad A corner l u).submatrix r s = A.submatrix r s := by
  ext i j
  have he : l ≤ (s j).val ∧ (if corner then (r i).val else (s j).val) ≤ u := by
    refine ⟨(hv j).1,?_⟩
    cases corner
    · exact (hv j).2
    · exact (hv i).2
  simp only [rectPad,Matrix.submatrix_apply,Matrix.of_apply,ite_eq_left he]

/-- Increasing minor tests recover the rank of the padded rectangle. -/
theorem rectMinor_iff_rank (pos : Bool) (x : NCoord p → ℂ) (t corner : Bool) (l u k : ℕ) :
    rectMinor pos x t corner l u k ↔ k ≤ (rectPad (localBlocks pos x t) corner l u).rank := by
  let A := localBlocks pos x t
  let M := rectPad A corner l u
  constructor
  · rintro ⟨s,r,_,_,hv,hd⟩
    rw [← rectPad_submatrix _ _ _ _ hv] at hd
    simpa only [Fintype.card_fin] using
      (rank_of_det_ne_zero hd).symm.le.trans (rank_submatrix_le M _ _)
  · intro hk
    obtain ⟨r,s,hr,hs,hd⟩ := sorted_minor_of_rank M hk
    have hv (i) : inLineRect corner l u (s i) (r i) := by
      constructor
      · by_contra hn
        apply hd
        apply det_eq_zero_of_column_eq_zero i
        intro j
        simp [M,rectPad,hn]
      · cases corner
        · by_contra hn
          apply hd
          apply det_eq_zero_of_column_eq_zero i
          intro j
          change ¬ (s i).val ≤ u at hn
          simp [M,rectPad,hn]
        · by_contra hn
          apply hd
          apply det_eq_zero_of_row_eq_zero i
          intro j
          change ¬ (r i).val ≤ u at hn
          simp [M,rectPad,hn]
    exact ⟨s,r,hs,hr,hv,by rwa [← rectPad_submatrix _ _ _ _ hv]⟩

/-- Maximum chain size in either type of rectangle. -/
def rectLength (S : Finset (LSite p)) (t corner : Bool) (l u : ℕ) :=
  chainLenFrom (S.filter fun e => (if corner then e.tgt.val else e.src.val) ≤ u) t l

/-- The maximum is attained, including when the rectangle is empty. -/
theorem rectChain_max (S : Finset (LSite p)) (t corner : Bool) (l u : ℕ) :
    rectChain S t corner l u (rectLength S t corner l u) := by
  obtain ⟨C,hc,ht,hl,he⟩ := Tours.longest
    (S.filter fun e => (if corner then e.tgt.val else e.src.val) ≤ u) t l
  exact ⟨C,hc.trans (filter_subset _ _),ht,he,fun e he =>
    ⟨hl e he,(mem_filter.mp (hc he)).2⟩⟩

/-- Every chain in the rectangle is bounded by its maximum. -/
theorem rectChain_le {t corner : Bool} {l u k : ℕ} (h : rectChain S t corner l u k) :
    k ≤ rectLength S t corner l u := by
  obtain ⟨C,hc,ht,rfl,hv⟩ := h
  exact Tours.le_longest (fun e he => mem_filter.mpr ⟨hc he,(hv e he).2⟩)
    ht (fun e he => (hv e he).1)

/-- At every point of V° the ranks of all padded rectangles are
exactly the two chain lengths of §4. -/
theorem lineExact_rank (hx : x ∈ lineExact pos S) (t corner : Bool) (l u : ℕ) :
    (rectPad (localBlocks pos x t) corner l u).rank = rectLength S t corner l u :=
  le_antisymm (rectChain_le (hx.1.2 t corner l u _ ((rectMinor_iff_rank _ _ _ _ _ _ _).mpr le_rfl)))
    ((rectMinor_iff_rank _ _ _ _ _ _ _).mp (hx.2 t corner l u _ (rectChain_max _ _ _ _ _)))

end SymFun.HookRibbon.Circular
