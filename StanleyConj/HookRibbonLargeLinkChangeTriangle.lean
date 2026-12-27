import StanleyConj.HookRibbonLargeLinkChords
import StanleyConj.HookRibbonLargeLinkTriple

/-!
# Exactly one triangle at each change of label

This proves the one-omission assertion in GPT Astra 6.3, *Integral
mixed differences for every hook by a shelling of the circular
complex*, `mixed_hook_tours.md` at `6a9e64d`, §6, "The crossing graph
when the label varies", for the two rank conventions. See also
*A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `559f43b`, §3, Lemma 3 (unpublished).
The two available repairs cover all interleavings. An arc outside
the union of their two pairs would have two different neighbours
in the intersection of the pairs.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b : ℕ} {s : Bool} {R T : Finset (Site p)} {x y : Site p}
  {X : Finset (Finset (Site p))}

/-- A change of label viewed on just the varying line. -/
structure Different (R : Finset (Site p)) (s : Bool) (a b : ℕ) (x y : Site p) : Prop where
  nx : x ∉ R
  ny : y ∉ R
  sx : side x = s
  sy : side y = s
  first : lineSupport (insert x R) s ∈ supports p a b
  second : lineSupport (insert y R) s ∈ supports p a b
  diff : label (lineSupport (insert x R) s) ≠ label (lineSupport (insert y R) s)

namespace Different

variable (D : Different R s a b x y)
include D

/-- The two repairs have different transpositions on the ridge word. -/
theorem distinct : pairAt R x ≠ pairAt R y := fun eq =>
  distinct_changes D.first D.second (mem_insert_self _ _) (mem_insert_self _ _)
    (erase_insert D.nx) (erase_insert D.ny) D.sx D.sy D.diff (changeAt_eq eq)

/-- Their two pairs intersect in an input occurring on opposite sides
of the corresponding comparisons. -/
theorem opposite : ∃ c, entry R x c = entry R y (!c) := by
  have h := opposite_entries_of_diff D.first D.second (mem_insert_self _ _) (mem_insert_self _ _)
    (fun e => D.distinct (by rw [e])) (by rw [erase_insert D.nx,erase_insert D.ny]) D.sx D.sy D.diff
  rwa [erase_insert D.nx] at h

/-- No further repair with the first label is possible. It would
share an input in the same position with the other repair. -/
theorem no_repair : ¬ LineRepair a b (insert x R) x := by
  intro h
  have hf : lineSupport (insert x R) (side x) ∈ supports p a b := by rw [D.sx]; exact D.first
  obtain ⟨z,sz,nz,xz,hz,eq⟩ := site_of_repair D.nx hf h
  obtain ⟨c,hc⟩ := D.opposite
  have h := opposite_entries_of_label_general hf (by rw [sz]; exact hz)
    (mem_insert_self _ _) (mem_insert_self z R) xz (by rw [erase_insert D.nx,erase_insert nz])
    sz.symm (by rw [sz]; exact eq.symm) c
  rw [erase_insert D.nx,hc] at h
  rw [D.sx] at hz eq
  have yz : y ≠ z := by rintro rfl; exact D.diff eq.symm
  have sideZ := sz.trans D.sx
  obtain ⟨d,e⟩ := opposite_entries_of_diff D.second hz (mem_insert_self _ _) (mem_insert_self _ _)
    yz (by rw [erase_insert D.ny,erase_insert nz]) D.sy sideZ (fun k => D.diff (eq.symm.trans k.symm))
  rw [erase_insert D.ny] at e
  have := entries_ne R y
  have := entries_ne R z
  cases c <;> cases d <;> simp only [Bool.not_false,Bool.not_true] at h e <;> grind

/-- The ridge has the prescribed halves and fixed paths, and the
first repair switches a pair of interleaving arcs. -/
theorem ordered :
    OrderedEnds p a (pos R s) ∧ Interleaves R s (entry R x false) (entry R x true) := by
  have onl := entry_onLine D.first D.second (mem_insert_self _ _) (mem_insert_self _ _)
    (erase_insert D.nx) (erase_insert D.ny) D.sx D.sy D.diff
  exact ordered_deletion (by rw [D.sx]; exact D.first) (mem_insert_self _ _)
    (erase_insert D.nx) D.sx rfl rfl (onl false) (onl true) D.no_repair


/-- There are at most three active names. Indeed, every active input
outside the union of the two pairs would force the pairs to coincide. -/
theorem upper : (active R s a).card ≤ 3 := by
  have sub : active R s a ⊆ pairAt R x ∪ pairAt R y := by
    intro i hi
    by_contra bad
    rw [mem_union,not_or] at bad
    obtain ⟨j,_,k,_,jk,e,f⟩ := active_neighbours D.ordered.1 i hi
    have both {z : Site p} (hz : z ∉ R) (sz : side z = s)
        (hf : lineSupport (insert z R) s ∈ supports p a b) (ni : i ∉ pairAt R z) :
        ({j,k} : Finset ℕ) = pairAt R z := by
      apply eq_of_subset_of_card_le
      · exact insert_subset ((touches hf hz sz e).resolve_left ni)
          (singleton_subset_iff.mpr ((touches hf hz sz f).resolve_left ni))
      · simp [card_pairAt,jk]
    exact D.distinct ((both D.nx D.sx D.first bad.1).symm.trans (both D.ny D.sy D.second bad.2))
  obtain ⟨c,hc⟩ := D.opposite
  have hp : 0 < (pairAt R x ∩ pairAt R y).card := by
    refine card_pos.mpr ⟨entry R x c,mem_inter.mpr ⟨?_,?_⟩⟩
    · cases c <;> simp [pairAt]
    · rw [hc]; cases c <;> simp [pairAt]
  have h := card_union_add_card_inter (pairAt R x) (pairAt R y)
  rw [card_pairAt,card_pairAt] at h
  exact (card_le_card sub).trans (by omega)

/-- Every arc of the triangle is adjacent to both the other arcs.
The triangle is the entire active set. -/
theorem triangle : (active R s a).card = 3 ∧
    ∀ i ∈ active R s a, ∀ j ∈ active R s a, i ≠ j → (chordGraph R s a).Adj i j := by
  have all (i) (hi : i ∈ active R s a) :
      (active R s a).card = 3 ∧ ∀ j ∈ active R s a, i ≠ j → (chordGraph R s a).Adj i j := by
    obtain ⟨j,hj,k,hk,jk,e,f⟩ := active_neighbours D.ordered.1 i hi
    have n : ({i,j,k} : Finset ℕ).card = 3 := by simp [e.ne,f.ne,jk]
    have eq : ({i,j,k} : Finset ℕ) = active R s a := eq_of_subset_of_card_le
      (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))) (by rw [n]; exact D.upper)
    refine ⟨eq ▸ n,?_⟩
    intro l hl ne
    rw [← eq,mem_insert,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact e
    · exact f
  have onl := entry_onLine D.first D.second (mem_insert_self _ _) (mem_insert_self _ _)
    (erase_insert D.nx) (erase_insert D.ny) D.sx D.sy D.diff
  have e := chord_edge D.ordered.1 (onl false) (onl true) D.ordered.2
  exact ⟨(all _ (mem_active.mpr ⟨_,e⟩)).1,fun i hi => (all i hi).2⟩

end Different

/-- The single-omission grid above any change of label has prescribed
endpoints and exactly one triangle of interleaving chords. -/
theorem LabelChange.triangle (chg : LabelChange X T s x)
    (line : ∀ z ∈ vertices X T, side z = s)
    (supp : ∀ F ∈ X, lineSupport F s ∈ supports p a b) :
    OrderedEnds p a (pos (insert x T) s) ∧ (active (insert x T) s a).card = 3 ∧
    ∀ i ∈ active (insert x T) s a, ∀ j ∈ active (insert x T) s a, i ≠ j →
      (chordGraph (insert x T) s a).Adj i j := by
  obtain ⟨y,z,h,k,d⟩ := chg
  have D : Different (insert x T) s a b y z :=
    ⟨by simp [h.1.symm,h.2.2.1],by simp [k.1.symm,k.2.2.1],
     line _ h.symm.vertex,line _ k.symm.vertex,supp _ h.2.2.2,supp _ k.2.2.2,d⟩
  exact ⟨D.ordered.1,D.triangle⟩

end SymFun.HookRibbon.Circular.Tours.LargeLink
