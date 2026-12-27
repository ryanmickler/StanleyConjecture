import StanleyConj.HookRibbonFiniteTransferPrefixOrder
import StanleyConj.HookRibbonShelling

/-!
# A shelling of the full prefix complex

Codex, `bdd_circular_heights.md` at `52e4bc7`, §4, (8)–(9) and the order
following (9). In the sorted list, the upper endpoint of a prefix face
is its first containing facet. Deleting one site then identifies the
shelling restriction with the actual prefix bottom.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Geo Finset Shelling

variable {a b : ℕ} {S : Finset (NCoord (a+b+1))}
  {i j : Fin (prefixFacets a b).card}

/-- Number the actual prefix facets by sorting any enumeration on
the two completed grid sums. -/
def prefixNumbering (a b : ℕ) :
    Fin (prefixFacets a b).card ≃ ↥(prefixFacets a b) :=
  let e := (prefixFacets a b).equivFin.symm
  (Tuple.sort (fun i => prefixKey a b (e i).val)).trans e

/-- The prefix facets in the resulting order, as sets of coordinates. -/
def prefixList (a b : ℕ) (i : Fin (prefixFacets a b).card) :=
  (prefixNumbering a b i).val

/-- The enumeration has no repetitions. -/
theorem prefixList_injective (a b : ℕ) : Function.Injective (prefixList a b) :=
  Subtype.val_injective.comp (prefixNumbering a b).injective

/-- The key is nondecreasing along the chosen enumeration. -/
theorem prefixList_mono (a b : ℕ) : Monotone (prefixKey a b ∘ prefixList a b) :=
  Tuple.monotone_sort (fun i => prefixKey a b ((prefixFacets a b).equivFin.symm i).val)

/-- Every listed facet is a prefix face fixed by completion. -/
theorem prefixList_spec (i : Fin (prefixFacets a b).card) :
    PrefixFace a b (prefixList a b i) ∧ prefixTop a b (prefixList a b i) = prefixList a b i :=
  mem_prefixFacets.mp (prefixNumbering a b i).property

/-- All the facets in the list have the common size, including zero
when both ranks vanish. -/
theorem prefixList_card (i : Fin (prefixFacets a b).card) :
    (prefixList a b i).card = (a+b+1)^2-1 :=
  (mem_prefixFacets_iff_card.mp (prefixNumbering a b i).property).2

/-- Each prefix face has its completed upper endpoint in the list. -/
theorem exists_prefixList (hs : PrefixFace a b S) :
    ∃ i, prefixTop a b S = prefixList a b i := by
  let t : prefixFacets a b := ⟨prefixTop a b S, mem_image.mpr ⟨S,mem_prefixFaces.mpr hs,rfl⟩⟩
  exact ⟨(prefixNumbering a b).symm t,
    congrArg Subtype.val ((prefixNumbering a b).apply_symm_apply t).symm⟩

/-- The list generates precisely the prefix family, with no support
outside the full-square prefix inequalities. -/
theorem faces_prefixList (a b : ℕ) : faces (prefixList a b) = prefixFaces a b := by
  ext S
  rw [mem_faces,mem_prefixFaces]
  constructor
  · rintro ⟨i,hi⟩
    exact prefixFace_of_subset (prefixList_spec i).1 hi
  · intro hs
    obtain ⟨i,hi⟩ := exists_prefixList hs
    exact ⟨i,hi ▸ (prefix_between a b S).2⟩

/-- Among all facets containing a prefix face, its upper endpoint
occurs first. Ties in the sorting key cannot change this assertion. -/
theorem prefixList_first (hs : PrefixFace a b S) (hi : prefixTop a b S = prefixList a b i)
    (hj : S ⊆ prefixList a b j) : i ≤ j := by
  by_contra! h
  have hk : prefixKey a b (prefixList a b j) ≤ prefixKey a b S := by
    rw [← prefixKey_top hs, hi]
    exact prefixList_mono a b h.le
  have he := prefixTop_eq_of_key hj hk
  rw [hi,(prefixList_spec j).2] at he
  exact h.ne ((prefixList_injective a b he).symm)

/-- A facet's prescribed lower endpoint lies in no earlier facet. -/
theorem prefixBottom_not_earlier (h : j < i) :
    ¬ prefixBottom a b (prefixList a b i) ⊆ prefixList a b j := by
  intro hj
  obtain ⟨hf,he⟩ := prefixList_spec i
  obtain ⟨hs,ht⟩ := hf.interval_iff.mp ⟨Subset.refl _,prefixBottom_subset_top a b _⟩
  exact h.not_ge (prefixList_first hs (ht.trans he) hj)

/-- The restriction set in this order is exactly the lower endpoint.
Deleting a required site changes the completed facet to an earlier one.
Deleting any other site leaves the lower endpoint in the remaining face. -/
theorem restriction_prefixList (i : Fin (prefixFacets a b).card) :
    restriction (prefixList a b) i = prefixBottom a b (prefixList a b i) := by
  ext x
  rw [restriction,mem_filter]
  constructor
  · rintro ⟨_,j,hj,he⟩
    by_contra hx
    apply prefixBottom_not_earlier hj
    intro y hy
    exact he (mem_erase.mpr ⟨fun h => hx (h ▸ hy),(prefix_between a b _).1 hy⟩)
  · intro hx
    obtain ⟨hf,he⟩ := prefixList_spec i
    have hs := prefixFace_of_subset hf (erase_subset x _)
    obtain ⟨j,hj⟩ := exists_prefixList hs
    have hji := prefixList_first hs hj (erase_subset x _)
    refine ⟨(prefix_between a b _).1 hx,j,lt_of_le_of_ne hji ?_,?_⟩
    · rintro rfl
      have lo := (hf.interval_iff.mpr ⟨hs,hj.trans he.symm⟩).1
      exact notMem_erase _ _ (lo hx)
    · rw [← hj]
      exact (prefix_between a b _).2

/-- **All-rank prefix shelling.** The restriction of each facet in
the completed height order is in no preceding facet. -/
theorem prefixList_shelling (a b : ℕ) : IsShelling (prefixList a b) := by
  intro i j hj
  rw [restriction_prefixList]
  exact prefixBottom_not_earlier hj

end SymFun.HookRibbon.Circular.FiniteTransfer
