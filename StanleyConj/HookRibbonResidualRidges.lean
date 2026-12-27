import StanleyConj.HookRibbonResidualPartition
import StanleyConj.HookRibbonToursRidgeEntries

/-!
# Comparing the two repairs of a residual ridge

In the residual complex both repairs must lie on the same line.
When the corresponding comparisons of the ridge meet one entry
at opposite positions, their signs are opposite, by the two circuits
at a ridge. This is the implication from the common path assertion
in Lemma 3 to the sign assertion in Lemma 4 of `residual_tour.md`
at `3424741`, §3. The single-line comparison
supplies the common entry for both equal and unequal labels.
-/

namespace SymFun.HookRibbon.Circular.Tours.Residual

open Finset

variable {a b : ℕ} {F G R : Finset (Site (a+b))} {x y : Site (a+b)}

/-- Each of the lines in a residual facet is a largest support for
its two prescribed ranks. The ranks interchange on the second line. -/
theorem facet_line (hf : F ∈ residualFacets a b) (s : Bool) :
    lineSupport F s ∈ supports (a+b) (if s then b else a) (if s then a else b) := by
  obtain ⟨⟨L,R⟩,hm,rfl⟩ := mem_image.mp hf
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hm).1
  rw [lineSupport_disjSum]
  cases s
  · exact hl
  · exact hr

/-- Two repairs of the same ridge lie on the same line. Otherwise
the line of the first repair would strictly contain its counterpart
in the second facet, contrary to the prescribed cardinality. -/
theorem side_eq_of_shared (hf : F ∈ residualFacets a b) (hg : G ∈ residualFacets a b)
    (hx : x ∈ F) (hr : F.erase x = G.erase y) : side x = side y := by
  by_contra ne
  have eq : lineSupport G (side x) = lineSupport F (side x) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨hu,hm⟩ := mem_filter.mp hu
      have e : lineSite (side x) u ≠ y := by
        intro h
        apply ne
        rw [← h]
        cases side x <;> rfl
      have h := mem_erase.mpr ⟨e,hm⟩
      rw [← hr] at h
      exact mem_filter.mpr ⟨hu,(mem_erase.mp h).2⟩
    · rw [(mem_supports.mp (facet_line hf _)).1,(mem_supports.mp (facet_line hg _)).1]
  have e : lineSite (side x) (localSite x) = x := by cases x <;> rfl
  have hm : localSite x ∈ lineSupport G (side x) :=
    eq.symm ▸ mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩
  have hy : x ∈ G := e ▸ (mem_filter.mp hm).2
  have h : x ∈ G.erase y := mem_erase.mpr ⟨fun h => ne (congrArg side h),hy⟩
  rw [← hr] at h
  exact notMem_erase _ _ h

/-- The entering position obtained by inverting the grid permutation
leads to the prescribed comparison input. -/
theorem follow_entry (R : Finset (Site (a+b))) (x : Site (a+b)) (c : Bool) :
    ((residualGrid a b).step R)^[time (localSite x)] (startAt (side x, entry R x c)) =
      port x c := by
  rw [follow_grid _ _ (step_grid R) _ _ _ (time_lt _).le]
  simp [port, entry]

/-- Two comparisons of the same entry in increasing time order
lie on one path in the ridge. -/
theorem leadsTo_of_entry {c d : Bool} (hx : x ∉ R) (hs : side x = side y)
    (ht : time (localSite x) < time (localSite y)) (he : entry R x c = entry R y d) :
    (residualGrid a b).LeadsTo R x c y d := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
  have h := follow_entry R y d
  rw [hk, Nat.add_comm _ k, Function.iterate_add_apply, ← hs, ← he,
    Function.iterate_succ_apply', follow_entry] at h
  have step : (residualGrid a b).step R (port x c) = (residualGrid a b).exit x (!c) := by
    have w : (residualGrid a b).input (port x c) = some (x,c) := input_iff.mpr rfl
    simp [Machine.step, w, Machine.bit, hx]
  rw [step] at h
  exact ⟨k, input_iff.mpr h⟩

/-- **Opposite signs from opposite positions.** For residual facets
the line equality and the complete traversal are automatic. It suffices
to exhibit one shared entry occupying opposite positions at the repairs. -/
theorem opposite_signs_of_entry (ha : 0 < a) (hb : 0 < b)
    (hf : F ∈ residualFacets a b) (hg : G ∈ residualFacets a b) (hx : x ∈ F) (hy : y ∈ G)
    (hr : F.erase x = G.erase y) (hne : x ≠ y)
    (h : ∃ c, entry (F.erase x) x c = entry (F.erase x) y (!c)) :
    (residualGrid a b).Negative F x ↔ ¬ (residualGrid a b).Negative G y := by
  have hs := side_eq_of_shared hf hg hx hr
  apply Machine.opposite_signs (complete_of_facet ha hb hf) (complete_of_facet ha hb hg) hx hy hr
  obtain ⟨c,hc⟩ := h
  refine ⟨c, ?_⟩
  rcases lt_or_gt_of_ne (time_ne hne hs) with lt | gt
  · exact .inl (leadsTo_of_entry (notMem_erase _ _) hs lt hc)
  · exact .inr (leadsTo_of_entry (by rw [hr]; exact notMem_erase _ _) hs.symm gt hc.symm)

/-- **Signs for equal labels.** If the two repairs of a residual
ridge have the same label on the changed line, the equal-output
comparison gives a shared entry in opposite positions. Hence one
repair is positive and the other negative. -/
theorem opposite_signs_of_label (ha : 0 < a) (hb : 0 < b)
    (hf : F ∈ residualFacets a b) (hg : G ∈ residualFacets a b) (hx : x ∈ F) (hy : y ∈ G)
    (hr : F.erase x = G.erase y) (hne : x ≠ y)
    (hl : label (lineSupport F (side x)) = label (lineSupport G (side y))) :
    (residualGrid a b).Negative F x ↔ ¬ (residualGrid a b).Negative G y := by
  have hs := side_eq_of_shared hf hg hx hr
  have h : lineSupport G (side y) ∈
      supports (a+b) (if side x then b else a) (if side x then a else b) := by
    rw [hs]
    exact facet_line hg _
  exact opposite_signs_of_entry ha hb hf hg hx hy hr hne
    ⟨false,opposite_entries_of_label_general (facet_line hf _) h hx hy hne hr hs hl false⟩

/-- **Opposite signs for every shared residual ridge.** At both equal
and unequal labels the entry comparison on the changed line gives
the common path needed by the two-circuit argument. -/
theorem opposite_signs (ha : 0 < a) (hb : 0 < b)
    (hf : F ∈ residualFacets a b) (hg : G ∈ residualFacets a b) (hx : x ∈ F) (hy : y ∈ G)
    (hr : F.erase x = G.erase y) (hne : x ≠ y) :
    (residualGrid a b).Negative F x ↔ ¬ (residualGrid a b).Negative G y := by
  have hs := side_eq_of_shared hf hg hx hr
  apply opposite_signs_of_entry ha hb hf hg hx hy hr hne
  refine opposite_entries_general (facet_line hf (side x)) ?_ hx hy hne hr hs
  rw [hs]
  exact facet_line hg (side y)

/-- The sign condition of the interval criterion holds in all positive ranks. -/
theorem opposite_holds (ha : 0 < a) (hb : 0 < b) :
    (residualGrid a b).Opposite (residualFacets a b) :=
  fun _ hf _ hg _ hx _ hy hne hr => opposite_signs ha hb hf hg hx hy hr hne

/-- At any shared residual ridge, the second facet is unique. A third
facet would give three pairwise opposite signs. -/
theorem unique_other_facet (ha : 0 < a) (hb : 0 < b)
    (hf : F ∈ residualFacets a b) (hx : x ∈ F)
    (h : ∃ G ∈ residualFacets a b, G ≠ F ∧ F.erase x ⊆ G) :
    ∃! G, G ∈ residualFacets a b ∧ G ≠ F ∧ F.erase x ⊆ G := by
  obtain ⟨G, hg, ng, sg⟩ := h
  refine ⟨G, ⟨hg, ng, sg⟩, ?_⟩
  rintro H ⟨hh, nh, sh⟩
  exact Machine.third_eq (opposite_holds ha hb) (fun _ h => residual_card h)
    hf hh hg hx nh.symm ng.symm sh sg

/-- Of the two repairs of a shared ridge, the negative repair
is exactly the later one in tour order. -/
theorem negative_iff_later (ha : 0 < a) (hb : 0 < b)
    (hf : F ∈ residualFacets a b) (hg : G ∈ residualFacets a b) (hx : x ∈ F) (hy : y ∈ G)
    (hr : F.erase x = G.erase y) (hne : x ≠ y) :
    (residualGrid a b).Negative F x ↔ (residualGrid a b).key G < (residualGrid a b).key F := by
  have opp := opposite_signs ha hb hf hg hx hy hr hne
  constructor
  · intro hn
    rcases lt_trichotomy ((residualGrid a b).key F) ((residualGrid a b).key G) with lt | e | gt
    · exact ((opp.mp hn) (Machine.negative_of_later lt hr opp)).elim
    · obtain rfl := key_injOn ha hb hf hg e
      have h : x ∈ F.erase y := mem_erase.mpr ⟨hne,hx⟩
      rw [← hr] at h
      exact (notMem_erase _ _ h).elim
    · exact gt
  · intro lt
    exact Machine.negative_of_later lt hr.symm
      ⟨fun g f => opp.mp f g, fun f => by_contra fun g => f (opp.mpr g)⟩

/-- Every residual face has a unique first containing facet, before
any sign or link hypotheses. -/
theorem first_facet (ha : 0 < a) (hb : 0 < b) {S : Finset (Site (a+b))}
    (hs : ∃ H ∈ residualFacets a b, S ⊆ H) :
    ∃! F, F ∈ residualFacets a b ∧ S ⊆ F ∧ ∀ G ∈ residualFacets a b, S ⊆ G →
      (residualGrid a b).key F ≤ (residualGrid a b).key G := by
  classical
  let X := (residualFacets a b).filter (S ⊆ ·)
  obtain ⟨H,hH,hS⟩ := hs
  obtain ⟨F,hF,hmin⟩ := exists_min_image X (residualGrid a b).key
    ⟨H,mem_filter.mpr ⟨hH,hS⟩⟩
  obtain ⟨hf,sf⟩ := mem_filter.mp hF
  refine ⟨F,⟨hf,sf,fun G hg sg => hmin G (mem_filter.mpr ⟨hg,sg⟩)⟩,?_⟩
  rintro G ⟨hg,sg,h⟩
  exact key_injOn ha hb hg hf (le_antisymm (h F hf sf) (hmin G (mem_filter.mpr ⟨hg,sg⟩)))

/-- **Coverage without connectivity or links.** Suppose every negative
contact admits another repair. The first facet containing a face
then gives an interval containing it. Disjointness is a separate step. -/
theorem cover_of_negative_repairs (ha : 0 < a) (hb : 0 < b)
    (repair : ∀ F ∈ residualFacets a b, ∀ x ∈ F, (residualGrid a b).Negative F x →
      ∃ G ∈ residualFacets a b, ∃ y ∈ G, F.erase x = G.erase y ∧ x ≠ y)
    {S : Finset (Site (a+b))} (hs : ∃ H ∈ residualFacets a b, S ⊆ H) :
    ∃ F ∈ residualFacets a b, (residualGrid a b).negativeSites F ⊆ S ∧ S ⊆ F := by
  classical
  obtain ⟨F,⟨hf,sf,hmin⟩,_⟩ := first_facet ha hb hs
  refine ⟨F,hf,?_,sf⟩
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  by_contra ne
  obtain ⟨G,hg,y,hy,hr,hne⟩ := repair _ hf _ hx hn
  have sg : S ⊆ G := by
    intro z hz
    have h : z ∈ F.erase x := mem_erase.mpr ⟨fun e => ne (e ▸ hz),sf hz⟩
    rw [hr] at h
    exact (mem_erase.mp h).2
  exact (hmin G hg sg).not_gt ((negative_iff_later ha hb hf hg hx hy hr hne).mp hn)

end SymFun.HookRibbon.Circular.Tours.Residual
