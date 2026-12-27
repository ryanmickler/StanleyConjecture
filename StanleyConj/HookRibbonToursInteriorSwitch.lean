import StanleyConj.HookRibbonToursInteriorWords

/-!
# A second repair of a ridge by a crossing of the same inputs

We implement the same-label exchange in GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, unpublished `mixed_hook_tours.md`, §4, Theorem 3
at `6a9e64d`. The crossing is first located by a reversal of order
in the word of the ridge. Its time need not a priori be triangular.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Connected

variable {p a b i j u t : ℕ} {F G R : Finset (Site p)} {s : Bool} {x : Site p}

/-- Two inputs whose order reverses in one step are exactly the inputs
exchanged at that step. -/
theorem reversal_step (l : pos R s u i < pos R s u j)
    (r : pos R s (u+1) j < pos R s (u+1) i) :
    (swap i j).trans (pos R s (u+1)) = pos R s u := by
  have h : pos R s u i = lower p u ∧ pos R s u j = lower p u + 1 := by
    have b := pos_step_bounds R s u j
    have b' := pos_step_bounds R s u i
    have := step_right (show pos R s u i < pos R s (u+1) i by omega)
    omega
  have m : move R s u = swap (lower p u) (lower p u+1) := by
    rw [pos,trans_apply,trans_apply] at r
    rcases move_cases R s u with e | e
    · rw [e,refl_apply,refl_apply] at r; exact (l.asymm r).elim
    · exact e
  ext z
  rw [pos,trans_apply,trans_apply,(pos R s u).injective.map_swap,h.1,h.2,m]
  simp

/-- Insert a contact in the full square at a specified joined time. -/
def stopAt (R : Finset (Site p)) (s : Bool) (u : ℕ) : Decisions :=
  fun c t => if joinedTime p c t = u then true else contactAt (lineSupport R s) c t

/-- The position permutations before and after a stopped crossing.
All later permutations are precomposed with the same transposition. -/
def stopped (R : Finset (Site p)) (s : Bool) (u i j t : ℕ) : Perm ℕ :=
  if u < t then (swap i j).trans (pos R s t) else pos R s t

/-- The stopped permutations perform the new square decisions at all
times of the joined word. -/
theorem runs_stopped (e : (swap i j).trans (pos R s (u+1)) = pos R s u) :
    RunsJoined p (stopAt R s u) (stopped R s u i j) := by
  refine ⟨rfl,?_⟩
  intro c t ht
  dsimp only [stopAt,stopped]
  have step := (runs_pos R s).step c t ht
  dsimp only at step
  rcases lt_trichotomy (joinedTime p c t) u with lt | eq | gt
  · simp only [ite_eq_right lt.ne,ite_eq_right (by omega : ¬u < joinedTime p c t + 1),
      ite_eq_right lt.not_gt,step]
  · simp [eq,e]
  · simp only [ite_eq_left (by omega : u < joinedTime p c t+1),ite_eq_right gt.ne',ite_eq_left gt,step]
    split <;> rfl

/-- Reading a time in the square recovers its forward indices. -/
theorem time_cell (ht : t < length p) :
    cell p t < p*p ∧ joinedTime p (decide (p*p ≤ t)) (cell p t) = t := by
  unfold cell joinedTime
  simp only [decide_eq_true_eq]
  unfold length at *
  split_ifs <;> omega

/-- The joined time identifies the physical site uniquely on a line. -/
theorem local_time_inj : Function.Injective (time (p := p)) := by
  intro x y h
  exact (Sum.inl.inj (show (Sum.inl x : Site p) = Sum.inl y from
    by_contra fun e => time_ne e rfl h))

/-- Restricting a full ridge to the side of the deletion erases the
corresponding local site. -/
theorem line_erase (F : Finset (Site p)) (x : Site p) :
    lineSupport (F.erase x) (side x) = (lineSupport F (side x)).erase (localSite x) := by
  ext y
  cases x <;> simp [lineSupport,lineSite,side,localSite,eq_comm]

/-- A contact on the full facet is a contact of its own line. -/
theorem mem_line (hx : x ∈ F) : localSite x ∈ lineSupport F (side x) := by
  cases x <;> simpa [lineSupport,lineSite,side,localSite] using hx

/-- Any stopped decision matching a largest support gives an actual
contact at its time, including when this was initially a square time. -/
theorem stop_site (hf : lineSupport F s ∈ supports p a b) (hu : u < length p)
    (h : Matches (lineSupport F s) (stopAt R s u)) :
    ∃ z ∈ sites p (stopAt R s u), time z = u := by
  obtain ⟨ht,e⟩ := time_cell hu
  have hcon := h.contact_sites hf (decide (p*p ≤ u)) ht
  simp only [stopAt,e,ite_true,contactAt,decide_eq_true_eq] at hcon
  obtain ⟨z,hz,c,m⟩ := hcon
  exact ⟨z,hz,by rw [← e,← c,← m]; rfl⟩

/-- The two possible repairs differ just at the erased contact
and the new square time. -/
theorem stop_sites (F : Finset (Site p)) (x : Site p)
    {z : LSite p} (hz : time z = u) :
    sites p (stopAt (F.erase x) (side x) u) =
      insert z ((lineSupport F (side x)).erase (localSite x)) := by
  ext v
  rw [mem_sites,stopAt,line_erase,mem_insert]
  change (if time v = u then true else _) = true ↔ _
  by_cases eq : time v = u
  · rw [ite_eq_left eq]
    exact iff_of_true rfl (.inl (local_time_inj (eq.trans hz.symm)))
  · have h : v ≠ z := fun e => eq (e ▸ hz)
    rw [ite_eq_right eq,or_iff_right h,← mem_sites,sites_contactAt]

/-- A second extension of the deleted line with unchanged label. -/
def LineRepair (a b : ℕ) (F : Finset (Site p)) (x : Site p) : Prop :=
  ∃ T ∈ supports p a b, label T = label (lineSupport F (side x)) ∧
    lineSupport (F.erase x) (side x) ⊆ T ∧ localSite x ∉ T

/-- If the stopped word has the prescribed halves and partners, its
extra contact restores the size and is different from the deletion. -/
theorem repair_of_matches (hf : lineSupport F (side x) ∈ supports p a b)
    (hx : x ∈ F) (hu : u < length p) (ne : u ≠ time (localSite x))
    (cross : move (F.erase x) (side x) u ≠ Equiv.refl _)
    (h : Matches (lineSupport F (side x)) (stopAt (F.erase x) (side x) u)) :
    LineRepair a b F x := by
  obtain ⟨z,_,e⟩ := stop_site hf hu h
  have eq := stop_sites F x e
  have fresh : z ∉ (lineSupport F (side x)).erase (localSite x) := by
    intro he
    have hit : lineSite (side x) z ∈ F.erase x := by
      rw [← line_erase] at he
      exact (mem_filter.mp he).2
    have lookup : siteAt p (side x) u = some (lineSite (side x) z) := by
      rw [← e]
      cases x
      · exact siteAt_time (.inl z)
      · exact siteAt_time (.inr z)
    exact cross (by simp [move,lookup,hit])
  have size : (sites p (stopAt (F.erase x) (side x) u)).card = (lineSupport F (side x)).card := by
    rw [eq,card_insert_of_notMem fresh,card_erase_add_one (mem_line hx)]
  obtain ⟨mem,lab⟩ := h.support_label hf size
  refine ⟨_,mem,lab,?_,?_⟩
  · rw [eq,line_erase]; exact subset_insert _ _
  · have nz : localSite x ≠ z := fun h' => ne (by rw [h',e])
    simp [eq,nz]

end SymFun.HookRibbon.Circular.Tours
