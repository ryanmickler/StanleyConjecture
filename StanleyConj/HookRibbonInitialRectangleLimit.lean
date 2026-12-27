import StanleyConj.HookRibbonInitialChainOpen

/-!
# Upper and exact rectangle ranks in the one-line diagonal limit

Codex, `bdd_circular_facets.md` §§2 and 4 at 52e4bc7 (unpublished). We
express each rank condition by the sizes of its nonzero minors. The two
types of rectangles use all rows on a column interval, or a suffix of
columns and a prefix of rows.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {p : ℕ} {S : Finset (LSite p)} {pos t : Bool} {x : NCoord p → ℂ}

/-- The rectangle from l through u in the indicated comparison.
When corner is true the upper bound is on the target index. -/
def inLineRect (corner : Bool) (l u : ℕ) (i j : Fin p) : Prop :=
  l ≤ i.val ∧ (if corner then j.val else i.val) ≤ u

/-- A chain of size k in the rectangle of the given colour. -/
def rectChain (S : Finset (LSite p)) (t corner : Bool) (l u k : ℕ) : Prop :=
  ∃ C ⊆ S, IsChain t C ∧ C.card = k ∧ ∀ e ∈ C, inLineRect corner l u e.src e.tgt

/-- A nonzero k-minor in the rectangle, with both lists increasing. -/
def rectMinor (pos : Bool) (x : NCoord p → ℂ) (t corner : Bool) (l u k : ℕ) : Prop :=
  ∃ s r : Fin k → Fin p, StrictMono s ∧ StrictMono r ∧
    (∀ i, inLineRect corner l u (s i) (r i)) ∧
    ((localBlocks pos x t).submatrix r s).det ≠ 0

/-- V in §4. A nonzero minor requires a chain of the same size. -/
def lineUpper (pos : Bool) (S : Finset (LSite p)) : Set (NCoord p → ℂ) :=
  {v | (∀ c, sitePos (coordSite c) ≠ pos → v c = 0) ∧
    ∀ t corner l u k, rectMinor pos v t corner l u k → rectChain S t corner l u k}

/-- V° in §4. Each rectangle also attains every size witnessed by
a chain. The size-zero condition allows empty rectangles. -/
def lineExact (pos : Bool) (S : Finset (LSite p)) : Set (NCoord p → ℂ) :=
  {v ∈ lineUpper pos S | ∀ t corner l u k,
    rectChain S t corner l u k → rectMinor pos v t corner l u k}

/-- An arbitrary chain yields a nonzero minor at each point of the
open subset where the chain witnesses are nonzero. -/
theorem chainOpen_subset_lineExact :
    chainOpen pos S (lineUpper pos S) ⊆ lineExact pos S := by
  rintro x ⟨hx,hw⟩
  refine ⟨hx,?_⟩
  rintro t corner l u k ⟨C,hc,ht,rfl,hrect⟩
  obtain ⟨e,hs,hr⟩ := ht.enumerate
  let s (i : Fin C.card) := (e i).val.src
  let r (i : Fin C.card) := (e i).val.tgt
  refine ⟨s,r,hs,hr,fun i => hrect _ (e i).property,?_⟩
  rw [← eval_lineMinor hx.1]
  apply hw
  refine ⟨_,t,s,r,hs,hr,?_,?_,rfl⟩
  · intro i
    rw [← ht.1 _ (e i).property]
    exact (e i).val.property
  · rw [entryExponent_support]
    intro c h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨_,hc (e i).property,?_⟩
    rw [← ht.1 _ (e i).property]
    exact (lineEntry_site pos _).symm

/-- **No rank-attainment assumption is needed in the diagonal test.**
The coordinate plane in the diagonal degeneration of V also belongs
to the diagonal degeneration of V°. -/
theorem lineExact_diagonal (h : sitePlane pos S ⊆ weightLimit diagonalCost (lineUpper pos S)) :
    sitePlane pos S ⊆ weightLimit diagonalCost (lineExact pos S) := by
  intro v hv f hf n hn
  exact sitePlane_chainOpen h hv f (mem_vanishingIdeal_iff.mpr fun _ hx =>
    mem_vanishingIdeal_iff.mp hf _ (chainOpen_subset_lineExact hx)) n hn

end SymFun.HookRibbon.Circular
