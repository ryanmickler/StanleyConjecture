import StanleyConj.HookRibbonSmallTestCheck
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Function

/-!
# Exhaustive permutation lists and an orbit test independent of the root

For the rooted test in §6 of *Integral mixed differences for every hook
by a shelling of the circular complex* (unpublished `mixed_hook_tours.md`
at `6a9e64d`), a winning orbit traverses all n inputs from the specified
cut. We first exclude permutations with a shorter orbit of zero.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Small

open Finset

variable {n root : ℕ} {f g : ℕ → ℕ}

/-- The two conventions for listing the first n natural numbers agree. -/
theorem mem_names {i : ℕ} : i ∈ List.range n ↔ i ∈ range n := by
  rw [List.mem_range,mem_range]

/-- Every bijection of the first n names is represented in the list of
permutations. No constraints on values outside this set are needed. -/
theorem tabulate (hf : Set.BijOn f ↑(range n) ↑(range n)) :
    ∃ w ∈ (List.range n).permutations', ∀ i ∈ range n, read w i = f i := by
  refine ⟨(List.range n).map f, List.mem_permutations'.mpr ?_, ?_⟩
  · have nodup : ((List.range n).map f).Nodup := List.nodup_range.map_on
      (fun _ hi _ hj => hf.2.1 (mem_names.mp hi) (mem_names.mp hj))
    apply (List.perm_ext_iff_of_nodup nodup List.nodup_range).mpr
    intro a
    rw [List.mem_map]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact mem_names.mpr (hf.1 (mem_names.mp hb))
    intro ha
    obtain ⟨b,hb,eq⟩ := hf.2.2 (mem_names.mp ha)
    exact ⟨b,mem_names.mpr hb,eq⟩
  intro i hi
  rw [read,List.getElem?_map,List.getElem?_range (mem_range.mp hi)]
  rfl

/-- The recursive traversal starts with the zeroth iterate, including
when the requested segment has length one. -/
theorem walk_eq (f : ℕ → ℕ) (root n : ℕ) :
    walk f root n = (List.range n).map fun k => f^[k] root := by
  induction n generalizing root with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    rfl

/-- Every step in the traversal stays inside the domain where the two
versions of the map agree. -/
theorem walk_congr (hf : Set.MapsTo f ↑(range n) ↑(range n))
    (same : ∀ i ∈ range n, g i = f i) (hr : root ∈ range n) (k : ℕ) :
    walk g root k = walk f root k := by
  induction k generalizing root with
  | zero => rfl
  | succ k ih => rw [walk,walk,same root hr,ih (hf hr)]

/-- For a bijection whose first n iterates at the designated root visit
every name, the orbit of 0 cannot close in fewer than n steps. We pull
a hypothetical early return back along the path from the root to 0. -/
theorem no_early_return (hf : Set.BijOn f ↑(range n) ↑(range n))
    (hr : root ∈ range n) (hits : ∀ i ∈ range n, i ∈ walk f root n) :
    0 ∉ walk f (f 0) (n-1) := by
  have pos : 0 ∈ range n := mem_range.mpr (Nat.zero_lt_of_lt (mem_range.mp hr))
  simp only [walk_eq,List.mem_map, List.mem_range] at hits ⊢
  let path := fun k : ℕ => f^[k] root
  have sub : range n ⊆ (range n).image path := by
    intro i hi
    obtain ⟨k,hk,eq⟩ := hits i hi
    exact mem_image.mpr ⟨k,mem_range.mpr hk,eq⟩
  have inj := card_image_iff.mp ((card_image_le (f := path)).antisymm (card_le_card sub))
  obtain ⟨a,_,ha⟩ := hits 0 pos
  rintro ⟨b,hb,he⟩
  have fix : f^[b+1] 0 = 0 := he
  have rep : f^[b+1] root = root := by
    apply hf.2.1.iterate hf.1 a (hf.1.iterate _ hr) hr
    rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,ha,fix]
  have eq : b+1 = 0 := inj (mem_range.mpr (by omega)) pos rep
  omega

end SymFun.HookRibbon.Circular.Tours.LargeLink.Small
