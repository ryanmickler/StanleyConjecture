import StanleyConj.HookRibbonLargeLinkActive

/-!
# All omissions use active paths

For GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`,
§6, "Restricting to the interacting arcs", and *A Boolean interval
partition of the residual circular complex*, `residual_tour.md` at
`559f43b`, §5 (unpublished). To find a change adjacent to a given
label we take its earliest site, avoiding a connectivity assumption.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b i : ℕ} {s : Bool} {X : Finset (Finset (Site p))}
  {T F R : Finset (Site p)} {x y : Site p}

/-- A single transposition giving a planar support must exchange
two members of the ridge triangle. It must cover all three edges. -/
theorem pair_in_triangle (hy : y ∉ R) (sy : side y = s)
    (hf : lineSupport (insert y R) s ∈ supports p a b)
    (size : (active R s a).card = 3)
    (tri : ∀ i ∈ active R s a, ∀ j ∈ active R s a, i ≠ j → (chordGraph R s a).Adj i j) :
    pairAt R y ⊆ active R s a := by
  have small : (active R s a \ pairAt R y).card ≤ 1 := by
    by_contra! big
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp big
    obtain ⟨mi,ni⟩ := mem_sdiff.mp hi
    obtain ⟨mj,nj⟩ := mem_sdiff.mp hj
    exact nj ((touches hf hy sy (tri _ mi _ mj ne)).resolve_left ni)
  rw [card_sdiff,size] at small
  have e : pairAt R y ∩ active R s a = pairAt R y :=
    eq_of_subset_of_card_le inter_subset_left (by rw [card_pairAt]; omega)
  exact inter_eq_left.mp e

/-- Away from the two inputs the path of a stopped comparison is
unchanged throughout the word. -/
theorem insert_away (nx : x ∉ T) (sx : side x = s) (ni : i ∉ pairAt T x) (t : ℕ) :
    pos (insert x T) s t i = pos T s t i := by
  simp only [pairAt,mem_insert,mem_singleton,not_or] at ni
  exact pos_other (mem_insert_self _ _) (erase_insert nx) sx rfl rfl ni.1 ni.2 t

namespace ShortGrid

variable (H : ShortGrid X T s a b)
include H

/-- Every label has a completion at a change, by taking the earliest
site among occurrences of that label in the link. -/
theorem incident (h : Joins X T x y) :
    ∃ u v, Joins X T u v ∧ LabelChange X T s u ∧
      label (lineSupport (insert v (insert u T)) s) = label (lineSupport (insert y (insert x T)) s) := by
  classical
  let W := (H.short.shortLine H.line).word
  let L := label (lineSupport (insert y (insert x T)) s)
  let sites := (vertices X T).filter fun u =>
    ∃ v, Joins X T u v ∧ label (lineSupport (insert v (insert u T)) s) = L
  have mem (u v) (j : Joins X T u v)
      (e : label (lineSupport (insert v (insert u T)) s) = L) : u ∈ sites :=
    mem_filter.mpr ⟨j.vertex,v,j,e⟩
  obtain ⟨u,hu,lo⟩ := exists_min_image sites W.time ⟨x,mem x y h rfl⟩
  obtain ⟨v,j,lab⟩ := (mem_filter.mp hu).2
  obtain ⟨z,ne,k⟩ := j.alternative H.pure H.interior
  have later (w) (a : Joins X T u w) (e : label (lineSupport (insert w (insert u T)) s) = L) :
      W.time u < W.time w := by
    have m := mem w u a.symm (by rw [insert_comm]; exact e)
    exact lt_of_le_of_ne (lo _ m) fun eq => a.1 (W.ordered a.vertex a.symm.vertex eq)
  refine ⟨u,v,j,⟨v,z,j,k,fun eq => ?_⟩,lab⟩
  exact W.first_change u j.symm.vertex k.symm.vertex ne
    ((H.short.shortLine H.line).label_eq H.supp j k (later _ j lab) (later _ k (eq.symm.trans lab)) eq)

/-- Completion at a change fixes every inactive input. All three
names in its ridge triangle are active before the first omission. -/
theorem incident_fixed (h : Joins X T x y) (chg : LabelChange X T s x)
    (ni : i ∉ active T s a) (t : ℕ) :
    pos (insert y (insert x T)) s t i = pos T s t i := by
  obtain ⟨_,size,tri⟩ := chg.triangle H.line H.supp
  have ny : y ∉ insert x T := by simp [h.1.symm,h.2.2.1]
  have sy := H.line _ h.symm.vertex
  have sub := pair_in_triangle ny sy (H.supp _ h.2.2.2) size tri
  have change := H.deletion chg
  have left : i ∉ pairAt T x := fun e => ni (change.edge e)
  have right : i ∉ pairAt (insert x T) y :=
    fun e => ni (mem_sdiff.mp (change.rest (mem_sdiff.mpr ⟨sub e,left⟩))).1
  rw [insert_away ny sy right,insert_away h.2.1 (H.line _ h.vertex) left]

/-- The final assignment on inactive paths is the original one for
every completion, by equality of outputs at equal labels. -/
theorem fixed_exit (h : Joins X T x y) (ni : i ∉ active T s a) :
    pos (insert y (insert x T)) s (length p) i = pos T s (length p) i := by
  obtain ⟨u,v,j,c,e⟩ := H.incident h
  have eq := exitPos_eq_of_label_general (H.supp _ j.2.2.2) (H.supp _ h.2.2.2) e
  unfold exitPos at eq
  rw [← pos_support,← pos_support] at eq
  exact (DFunLike.congr_fun eq.symm i).trans (H.incident_fixed j c ni _)


/-- A completion has different output from the original word. Its
output is noncrossing while the original graph has an edge. -/
theorem different_exit (h : Joins X T x y) :
    pos (insert y (insert x T)) s (length p) ≠ pos T s (length p) := by
  intro eq
  obtain ⟨u,_,_,c,_⟩ := H.changes
  have e := (H.restore c).2.1
  have nc := extended_uncrossed (H.supp _ h.2.2.2) e.1 e.2.1 e.2.2.1
  apply e.2.2.2.1
  rw [← eq,pos_support]
  exact nc

/-- **Every used comparison is between active names of the original
grid.** An inactive name moved by one transposition would have to
be moved back by the other. The two transpositions would coincide,
making the final assignment unchanged. -/
theorem used (hx : x ∈ vertices X T) : pairAt T x ⊆ active T s a := by
  obtain ⟨y,h⟩ := partner H.pure rfl hx
  have ny : y ∉ insert x T := by simp [h.1.symm,h.2.2.1]
  have run (k) : pos (insert y (insert x T)) s (length p) k =
      pos T s (length p) (changeAt T x (changeAt (insert x T) y k)) := by
    rw [pos_insert ny (H.line _ h.symm.vertex),pos_insert h.2.1 (H.line _ hx)]
    simp only [renameAt,time_lt,↓reduceIte]
  intro i hi
  by_contra ni
  have fixed := H.fixed_exit h ni
  rw [run] at fixed
  have back : changeAt T x i = changeAt (insert x T) y i := by
    have e := congrArg (changeAt T x) ((pos T s (length p)).injective fixed)
    simpa [changeAt] using e.symm
  have moved : changeAt T x i ≠ i := by
    rw [changeAt,swap_apply_ne_self_iff]
    exact ⟨entries_ne _ _,by simpa [pairAt] using hi⟩
  have eq : changeAt T x = changeAt (insert x T) y := swap_unique back moved
  apply H.different_exit h
  ext z
  rw [run,← eq]
  simp [changeAt]

/-- Inactive names keep their original positions throughout every
completion. This includes intermediate positions in either square. -/
theorem fixed_path (hf : F ∈ X) (sub : T ⊆ F) (ni : i ∉ active T s a) (t : ℕ) :
    pos F s t i = pos T s t i := by
  obtain ⟨x,y,h,eq⟩ := pair_of_facet H.pure rfl hf sub
  have step {u v} (j : Joins X T u v) (lt : time (localSite u) < time (localSite v)) :
      pos (insert v (insert u T)) s t i = pos T s t i := by
    have fix (z) (hz : z ∈ vertices X T) : renameAt T z t i = i := by
      have miss : i ∉ pairAt T z := fun m => ni (H.used hz m)
      simp only [pairAt,mem_insert,mem_singleton,not_or] at miss
      unfold renameAt
      split
      · exact swap_apply_of_ne_of_ne miss.1 miss.2
      · rfl
    rw [pos_pair j (H.line _ j.vertex) (H.line _ j.symm.vertex) lt,fix u j.vertex,
      fix v j.symm.vertex]
  rw [eq]
  rcases lt_or_gt_of_ne (time_ne h.1 ((H.line _ h.vertex).trans (H.line _ h.symm.vertex).symm))
    with lt|lt
  · exact step h lt
  · rw [insert_comm]; exact step h.symm lt

end ShortGrid

end SymFun.HookRibbon.Circular.Tours.LargeLink
