import StanleyConj.HookRibbonRidgeCount
import StanleyConj.HookRibbonBooleanIntervals

/-!
# The first moment of an arbitrary circular Boolean partition

Count distinct ridges in the intervals of a pure complex. This gives the
first moment of the lower endpoint sizes without a shelling hypothesis. In
ordinary circular ranks apply the upper bound of Codex, *The ridge count
for circular complexes*, unpublished `bdd_circular_ridges.md` at `52e4bc7`,
§7. This is the combinatorial bound on the derivative at one in *Exact
prefix and circular counts*, unpublished `prefix_count.md` at `6ea539c`,
§7.
-/

namespace SymFun.HookRibbon.Shelling

open Finset

variable {E : Type*} [DecidableEq E] {m d : ℕ} {D F : Fin m → Finset E}

/-- Each upper endpoint belongs to its own interval. Uniqueness of
the interval containing it excludes repeated upper endpoints. -/
theorem BooleanIntervals.injective (hp : BooleanIntervals D F) : Function.Injective F := by
  intro i j eq
  have h := hp.2 (F i) (mem_faces.mpr ⟨i,Subset.rfl⟩)
  exact h.unique ⟨hp.1 i,Subset.rfl⟩ ⟨eq.symm ▸ hp.1 j,eq.subset⟩

/-- Deleting a site keeps a face in its original interval precisely
when that site is not required by the lower endpoint. -/
theorem BooleanIntervals.erase_iff (hp : BooleanIntervals D F) (i : Fin m) (x : E) :
    x ∈ F i \ D i ↔ x ∈ F i ∧ D i ⊆ (F i).erase x := by
  rw [mem_sdiff]
  exact and_congr_right fun _ =>
    ⟨fun hn _ hy => mem_erase.mpr ⟨fun e => hn (e ▸ hy),hp.1 i hy⟩,
      fun h hx => notMem_erase _ _ (h hx)⟩

/-- In a pure Boolean partition, each face one site short belongs to
a unique interval and omits one site outside its lower endpoint. Thus
its count plus the first moment of the lower sizes is `d*m`. At size
zero the ridge set and all lower endpoints are empty. -/
theorem BooleanIntervals.card_ridges_add (hp : BooleanIntervals D F)
    (pure : ∀ i, (F i).card = d) :
    ((faces F).filter fun S => S.card + 1 = d).card + ∑ i, (D i).card = d*m := by
  by_cases zero : d = 0
  · subst d
    have empty (i) : (D i).card = 0 := Nat.eq_zero_of_le_zero
      ((card_le_card (hp.1 i)).trans (pure i).le)
    simp [empty]
  let I : Finset (Σ _ : Fin m, E) := univ.sigma fun i => F i \ D i
  have count : I.card = ((faces F).filter fun S => S.card + 1 = d).card := by
    refine card_bij (fun u _ => (F u.1).erase u.2) ?_ ?_ ?_
    · rintro ⟨i,x⟩ h
      have hx := ((hp.erase_iff i x).mp (mem_sigma.mp h).2).1
      exact mem_filter.mpr ⟨mem_faces.mpr ⟨i,erase_subset _ _⟩,
        (card_erase_add_one hx).trans (pure i)⟩
    · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj e
      change (F i).erase x = (F j).erase y at e
      obtain ⟨hx,dx⟩ := (hp.erase_iff i x).mp (mem_sigma.mp hi).2
      obtain ⟨_,dy⟩ := (hp.erase_iff j y).mp (mem_sigma.mp hj).2
      have uniq := hp.2 ((F i).erase x) (mem_faces.mpr ⟨i,erase_subset _ _⟩)
      have eq : i = j := uniq.unique ⟨dx,erase_subset _ _⟩
        (by rw [e]; exact ⟨dy,erase_subset _ _⟩)
      subst j
      rw [(erase_inj _ hx).mp e]
    · intro S hs
      obtain ⟨face,size⟩ := mem_filter.mp hs
      obtain ⟨i,lo,up⟩ := (hp.2 S face).exists
      obtain ⟨x,hx,e⟩ := Circular.Tours.exists_erase_eq up (size.trans (pure i).symm)
      exact ⟨⟨i,x⟩,mem_sigma.mpr ⟨mem_univ _,(hp.erase_iff i x).mpr
        ⟨hx,by rw [e]; exact lo⟩⟩,e⟩
  rw [← count,show I.card = ∑ i, (F i \ D i).card from card_sigma _ _,← sum_add_distrib]
  calc
    _ = ∑ _ : Fin m, d := sum_congr rfl fun i _ =>
      (card_sdiff_add_card_eq_card (hp.1 i)).trans (pure i)
    _ = _ := by simp [mul_comm]

end SymFun.HookRibbon.Shelling

namespace SymFun.HookRibbon.Circular

open Finset Shelling

variable {a b m : ℕ} {F D : Fin m → Finset (Site (a+b+1))}

/-- An arbitrary Boolean partition enumerates each ordinary circular
facet exactly once. No separate injectivity condition is needed. -/
theorem circularFacets_card_of_intervals (hf : univ.image F = circularFacets a b)
    (hp : Shelling.BooleanIntervals D F) : (circularFacets a b).card = m := by
  rw [← hf,card_image_of_injective _ hp.injective,card_univ,Fintype.card_fin]

/-- The sum of all lower endpoint sizes is determined by the number
of distinct circular ridges, independently of the partition. -/
theorem circularRidges_card_add_of_intervals (hf : univ.image F = circularFacets a b)
    (hp : Shelling.BooleanIntervals D F) :
    (circularRidges a b).card + ∑ i, (D i).card = ((a+b+1)^2-1)*m := by
  rw [circularRidges,← faces_eq_circularFaces hf]
  exact hp.card_ridges_add fun i => card_facet (hf ▸ mem_image_of_mem F (mem_univ i))

/-- **First moment bound.** For every Boolean partition of the ordinary
circular complex the sum of its lower endpoint sizes is at most
`(2*a*b+a+b)*m/2`. This includes empty enumerations and size one. -/
theorem circular_first_moment (hf : univ.image F = circularFacets a b)
    (hp : Shelling.BooleanIntervals D F) :
    2 * (∑ i, (D i).card) ≤ (2*a*b+a+b)*m := by
  have h := circularRidges_inequality a b
  rw [circularFacets_card_of_intervals hf hp, mul_assoc 2,
    ← circularRidges_card_add_of_intervals hf hp,
    show 2*a*b+(a+b+1)-1 = 2*a*b+a+b by omega] at h
  omega

end SymFun.HookRibbon.Circular
