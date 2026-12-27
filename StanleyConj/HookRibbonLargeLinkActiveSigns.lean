import StanleyConj.HookRibbonLargeLinkCut

/-!
# The signs of a shortest line after restriction to its active paths

For GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`,
§6, and *A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `559f43b`, §5 (unpublished). We use the priority
translation from `HookRibbonTourSign`. Projection preserves the strict
order of the two visits for each unprescribed contact.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv Connected

variable {p a b n : ℕ} {s : Bool} {d : Bool → ℕ → Bool × ℕ}

/-- Even in a completed word, both incoming names at any additional
contact are active in the original diagram. Otherwise the inactive
one stayed in its original position at the contact. -/
theorem ShortGrid.entry_active {X : Finset (Finset (Site p))} {F T : Finset (Site p)}
    (H : ShortGrid X T s a b) (hf : F ∈ X) (sub : T ⊆ F)
    {x : Site p} (hx : x ∈ F \ T) (c : Bool) : entry F x c ∈ active T s a := by
  have used := sdiff_subset_vertices hf sub hx
  by_contra miss
  have e := H.fixed_path hf sub miss (time (localSite x))
  rw [← H.line _ used,pos_entry] at e
  have eq := (pos T (side x) (time (localSite x))).injective (e.symm.trans (pos_entry T x c).symm)
  apply miss
  rw [eq]
  apply H.used used
  cases c <;> simp [pairAt]

namespace ActiveCut

variable {F T : Finset (Site (n+1))} {X : Finset (Finset (Site (n+1)))}
  {w : Slot (n+1)} {σ : Perm (Slot (n+1))} {M : Machine (Site (n+1)) State}
  (A : ActiveCut X T s a d w)

/-- Visit priorities restricted to active names are strictly increasing
in the compressed order. -/
theorem priority_lt (hf : F ∈ X) (sub : T ⊆ F) (read : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot (n+1))))
    {π : Fin (n+1+n+1) ↪ ℕ} (pr : VisitOrder σ w s π)
    {i j : Fin (n+1+n+1)} (hi : i.val ∈ active T s a) (hj : j.val ∈ active T s a)
    (lt : (A.order F).idxOf i.val < (A.order F).idxOf j.val) : π i < π j := by
  have hit : σ^[π j] w = selected w s j.val := by
    apply read_injective
    rw [selected,read_atPair _ _ (active_line hj).1]
    exact (pr j).1
  obtain ⟨k,hk,h⟩ := (A.orbit hf sub read).earlier (slot_transitive cy) hi hj lt hit
  apply lt_of_le_of_lt _ hk
  apply (pr i).2
  change readSlot (σ^[k] w) = _
  rw [h,selected,read_atPair _ _ (active_line hi).1]

/-- Order comparison in either direction for two distinct active
names. The cut may itself be a switch input. -/
theorem priority_iff (hf : F ∈ X) (sub : T ⊆ F) (read : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot (n+1))))
    {π : Fin (n+1+n+1) ↪ ℕ} (pr : VisitOrder σ w s π)
    {i j : Fin (n+1+n+1)} (hi : i.val ∈ active T s a) (hj : j.val ∈ active T s a) :
    π i < π j ↔ (A.order F).idxOf i.val < (A.order F).idxOf j.val := by
  refine ⟨fun h => ?_,A.priority_lt hf sub read cy pr hi hj⟩
  rcases lt_trichotomy ((A.order F).idxOf i.val) ((A.order F).idxOf j.val) with l|e|g
  · exact l
  · have eq := (List.idxOf_inj ((A.mem_order hf sub read cy).mpr hi)).mp e
    exact (h.ne (congrArg π (Fin.ext eq))).elim
  · exact (h.asymm (A.priority_lt hf sub read cy pr hj hi g)).elim


/-- **The actual contact sign equals the active comparison.** Read the
two incoming names of the completed grid in the common rooted tour. -/
theorem sign_iff (H : ShortGrid X T s a b) (m : SlotMachine M d w)
    (hf : F ∈ X) (sub : T ⊆ F) (read : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot (n+1)))) {x : Site (n+1)} (hx : x ∈ F \ T) :
    ¬ M.Negative F x ↔
      (A.order F).idxOf (entry F x false) < (A.order F).idxOf (entry F x true) := by
  obtain ⟨π,pr⟩ := exists_visitOrder cy w s
  have h : lineSite s (localSite x) = x := by
    rw [← H.line _ (sdiff_subset_vertices hf sub hx)]
    cases x <;> rfl
  have e (c) : (incoming (lineSupport F s) (localSite x) c).val = entry F x c := by
    rw [incoming_val,h]
  have active' (c) : (incoming (lineSupport F s) (localSite x) c).val ∈ active T s a := by
    rw [e]
    exact H.entry_active hf sub hx c
  have f := (pr.sign m read (localSite x)).trans
    (A.priority_iff hf sub read cy pr (active' false) (active' true))
  rwa [h,e,e] at f

/-- Joint positivity in the full tour is exactly the short list of
comparisons at the added contacts. -/
theorem positive_iff (H : ShortGrid X T s a b) (m : SlotMachine M d w)
    (hf : F ∈ X) (sub : T ⊆ F) (read : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot (n+1)))) :
    M.PositiveOver T F ↔ ∀ x ∈ F \ T,
      (A.order F).idxOf (entry F x false) < (A.order F).idxOf (entry F x true) := by
  constructor
  · intro pos x hx
    exact (A.sign_iff H m hf sub read cy hx).mp
      (pos.2 x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  · intro h
    refine ⟨sub,fun x hx nt => ?_⟩
    have q := mem_sdiff.mpr ⟨hx,nt⟩
    exact (A.sign_iff H m hf sub read cy q).mpr (h x q)

end ActiveCut

end SymFun.HookRibbon.Circular.Tours.LargeLink
