import StanleyConj.HookRibbonLargeLinkChangeTriangle
import StanleyConj.HookRibbonLargeLinkRestore
import StanleyConj.HookRibbonLargeLinkMinimum

/-!
# Four to six active chords on the variable grid

This proves the bound of GPT Astra 6.3, *Integral mixed differences for
every hook by a shelling of the circular complex*, `mixed_hook_tours.md`
at `6a9e64d`, Theorem 7, §6, "The crossing graph when the label varies",
from the actual minimum-length condition and grid hypotheses. It also
applies to *A Boolean interval partition of the residual circular
complex*, `residual_tour.md` at `559f43b`, §5 (unpublished). No assumption
of link connectivity or a separate varying-label hypothesis is needed.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b : ℕ} {s : Bool} {X : Finset (Finset (Site p))}
  {T : Finset (Site p)} {x y : Site p}

/-- A nonempty interior one-line link at distance two, on a grid
satisfying the pairwise shortestness test. Ranks are those on side `s`. -/
structure ShortGrid (X : Finset (Finset (Site p))) (T : Finset (Site p)) (s : Bool)
    (a b : ℕ) : Prop where
  short : NoCancellation T s
  line : ∀ x ∈ vertices X T, side x = s
  supp : ∀ F ∈ X, lineSupport F s ∈ supports p a b
  pure : ∀ F ∈ X, F.card = T.card + 2
  interior : Interior X T
  nonempty : (vertices X T).Nonempty

/-- Every change is witnessed by a used site outside the face. -/
theorem LabelChange.used (h : LabelChange X T s x) : x ∈ vertices X T ∧ x ∉ T := by
  obtain ⟨_,_,j,_⟩ := h
  exact ⟨j.vertex,j.2.1⟩

namespace ShortGrid

variable (H : ShortGrid X T s a b)
include H

/-- The earliest and latest used sites are distinct changes. -/
theorem changes : ∃ x y, x ≠ y ∧ LabelChange X T s x ∧ LabelChange X T s y :=
  (H.short.shortLine H.line).two_changes H.supp H.pure rfl H.interior H.nonempty

/-- Two different changes determine different transpositions in the
original grid. -/
theorem separate (h : LabelChange X T s x) (k : LabelChange X T s y) (ne : x ≠ y) :
    changeAt T x ≠ changeAt T y :=
  (H.short.shortLine H.line).distinct h.used.1 k.used.1 h.used.2 k.used.2 ne
    (h.triangle H.line H.supp).1 (k.triangle H.line H.supp).1

/-- Both names used at a change are on the extended line. -/
theorem inputs (h : LabelChange X T s x) (c : Bool) : onLine p a (entry T x c) := by
  obtain ⟨u,v,uv,hu,hv⟩ := H.changes
  obtain ⟨z,hz,ne⟩ : ∃ z, LabelChange X T s z ∧ x ≠ z := by
    by_cases e : x = u
    · exact ⟨v,hv,e.symm ▸ uv⟩
    · exact ⟨u,hu,e⟩
  exact inputs_on_line h.used.2 hz.used.2 (H.line _ h.used.1) (H.line _ hz.used.1)
    (h.triangle H.line H.supp).1 (hz.triangle H.line H.supp).1 (H.separate h hz ne) c

/-- Restoring a change recovers the ordered ends of the original
word and exchanges disjoint chords for interleaving ones. -/
theorem restore (h : LabelChange X T s x) :
    OrderedEnds p a (pos T s) ∧ (chordGraph T s a).Adj (entry T x false) (entry T x true) ∧
      ¬ (chordGraph (insert x T) s a).Adj (entry T x false) (entry T x true) :=
  H.short.restore h.used.2 (H.line _ h.used.1) (h.triangle H.line H.supp).1
    rfl rfl (H.inputs h false) (H.inputs h true)

/-- Original halves and fixed blanks are prescribed by the endpoints. -/
theorem ordered : OrderedEnds p a (pos T s) := by
  obtain ⟨_,_,_,h,_⟩ := H.changes
  exact (H.restore h).1


/-- Each change deletes an edge of the original graph leaving exactly
one edge or one triangle besides isolated vertices. -/
theorem deletion (h : LabelChange X T s x) :
    Change (chordGraph T s a) (active T s a) (pairAt T x)
      (active (insert x T) s a \ pairAt T x) := by
  obtain ⟨_,size,tri⟩ := h.triangle H.line H.supp
  obtain ⟨_,edge,nc⟩ := H.restore h
  have bound : 2 ≤ (active (insert x T) s a \ pairAt T x).card := by
    rw [card_sdiff,size]
    have small : (pairAt T x ∩ active (insert x T) s a).card < 2 := by
      by_contra! bad
      have e := eq_of_subset_of_card_le (inter_subset_left (s₁ := pairAt T x)
        (s₂ := active (insert x T) s a)) (by rw [card_pairAt]; exact bad)
      have sub : pairAt T x ⊆ active (insert x T) s a := by
        have w := inter_subset_right (s₁ := pairAt T x) (s₂ := active (insert x T) s a)
        rwa [e] at w
      exact nc (tri _ (sub (by simp [pairAt])) _ (sub (by simp [pairAt])) (entries_ne _ _))
    omega
  have adj {i j} (hi : i ∈ active (insert x T) s a \ pairAt T x)
      (hj : j ∈ active (insert x T) s a \ pairAt T x) (ne : i ≠ j) :
      (chordGraph T s a).Adj i j :=
    (away h.used.2 (H.line _ h.used.1) (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2).mp
      (tri _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1 ne)
  refine ⟨?_,card_pairAt _ _,?_,?_,bound,(card_le_card sdiff_subset).trans size.le,
    fun _ hi _ hj => adj hi hj,?_⟩
  · exact insert_subset (mem_active.mpr ⟨_,edge⟩) (singleton_subset_iff.mpr
      (mem_active.mpr ⟨_,edge.symm⟩))
  · intro i hi j hj ne
    simp only [pairAt,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      first | exact edge | exact edge.symm | exact (ne rfl).elim
  · intro i hi
    obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp bound
    refine mem_sdiff.mpr ⟨mem_active.mpr ?_,(mem_sdiff.mp hi).2⟩
    by_cases e : i = j
    · exact ⟨k,adj hi hk (e.symm ▸ ne)⟩
    · exact ⟨j,adj hi hj e⟩
  · intro i hi j hj e
    refine mem_sdiff.mpr ⟨mem_active.mpr ⟨j,?_⟩,(mem_sdiff.mp hi).2⟩
    exact (away h.used.2 (H.line _ h.used.1) (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2).mpr e

/-- **The active-chord bound on the original word.** Two distinct
changes give the two distinct edges required by the graph argument. -/
theorem bounds : 4 ≤ (active T s a).card ∧ (active T s a).card ≤ 6 := by
  obtain ⟨x,y,ne,h,k⟩ := H.changes
  exact active_card (active_neighbours H.ordered) (H.deletion h) (H.deletion k)
    (fun e => H.separate h k ne (changeAt_eq e))

end ShortGrid

/-- Actual paired grids on the minimum-length branch satisfy the
shortest-line hypotheses. Use `p = a+b+1` or `p = a+b` and exchange
the ranks on the second side. -/
theorem shortGrid_of_minimum {n d : ℕ} {R : Finset (Site (n+1))}
    (min : Connected.Shortest (lineSupport R s))
    (line : ∀ x ∈ vertices (pairedFacets (n+1) a b) R, side x = s)
    (pure : ∀ F ∈ pairedFacets (n+1) a b, F.card = d) (ht : R.card + 2 = d)
    (hi : Interior (pairedFacets (n+1) a b) R)
    (hv : (vertices (pairedFacets (n+1) a b) R).Nonempty) :
    ShortGrid (pairedFacets (n+1) a b) R s (if s then b else a) (if s then a else b) :=
  ⟨noCancellation_of_minimum min,line,fun _ h => paired_line h s,
    fun F h => (pure F h).trans ht.symm,hi,hv⟩

end SymFun.HookRibbon.Circular.Tours.LargeLink
