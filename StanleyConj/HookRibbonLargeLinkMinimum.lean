import StanleyConj.HookRibbonLargeLinkShortest
import StanleyConj.HookRibbonTourOneLine

/-!
# From the grid minimum to the pairwise shortestness test

In GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, unpublished `mixed_hook_tours.md` at
`6a9e64d`, §6, the word on the variable line has minimum length for its
own final permutation and first block. We use precisely the minimum test
of `HookRibbonTourGridCount`. The competing word obtained by stopping
two crossings need not define a support.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv Connected Words Words.TourHecke

variable {n p i j u : ℕ} {s : Bool} {T : Finset (Site (n+1))}
  {C : Decisions} {P : ℕ → Perm ℕ}

/-- A word with the same output and halves cannot keep more prescribed
contacts than the original minimum-length word. -/
theorem minimum_card_le (min : Connected.Shortest (lineSupport T s))
    {Q : Finset (LSite (n+1))} (keep : Keeps Q C) (run : RunsJoined (n+1) C P)
    (e : P (length (n+1)) = pos T s (length (n+1)))
    (block : ∀ i, P ((n+1)*(n+1)) i < n+1 ↔ pos T s ((n+1)*(n+1)) i < n+1) :
    Q.card ≤ (lineSupport T s).card := by
  let S := lineSupport T s
  have src := runs_pos T s
  have hk := keeps_of_subset (subset_refl S)
  have outEq : joinedOut (pair Q C).1 (pair Q C).2 =
      joinedOut (pair S (contactAt S)).1 (pair S (contactAt S)).2 := by
    apply joinedOut_iff.mpr
    ext x : 1
    apply (pair_partner_iff keep x _).mpr
    apply run.meet
    rw [e]
    exact src.partner (pos_lt _ _ le_rfl (by omega)) ((pair_partner_iff hk x _).mp rfl)
  have first : HasBlocks (n+1) (firstBlock (n+1) (out (pair S (contactAt S)).1))
      (out (pair Q C).1) := by
    apply (Connected.block_iff keep false _).mpr
    intro x
    have h := (Connected.block_iff hk false _).mp (hasFirstBlock (n+1) (out (pair S (contactAt S)).1)) x
    unfold finish at h ⊢
    rw [← run.first le_rfl,block]
    rw [src.first le_rfl]
    exact h
  have h := min (pair Q C).1 (backward (pair Q C).2)
  rw [one_mul,← crossings_joinedTrace (subset_refl (lineSupport T s))] at h
  simp only [crossings_out,joinedTrace,flags_backward,crossings_length] at h
  have bound := h first outEq
  have orig := pair_count (subset_refl S)
  have target := lineWords_length Q
  rw [lineWords_eq Q C,List.length_map,List.length_map,backward,List.length_map,
    List.length_reverse] at target
  have le (L : List (Fin (n+1+n) × Bool)) : flags L ≤ L.length := List.countP_le_length
  have := le (pair Q C).1
  have := le (pair Q C).2
  change flags (pair S (contactAt S)).1 + flags (pair S (contactAt S)).2 ≤
    flags (pair Q C).1 + flags (pair Q C).2 at bound
  change (pair Q C).1.length + (pair Q C).2.length + Q.card = 2*((n+1)*(n+1)) at target
  change Q.card ≤ S.card
  omega


/-- Stopping the repeated crossing in the already shortened word
gives the original output and original half assignment. -/
theorem cancel_pair {R : Finset (Site p)} {x : Site p}
    (hx : x ∉ R) (hs : side x = s) (hu : u < length p) (ne : u ≠ time (localSite x))
    (step : (changeAt R x).trans (pos R s (u+1)) = pos R s u)
    (ok : (u < p*p ↔ time (localSite x) < p*p) ∨
      SameHalf R s (entry R x false) (entry R x true)) :
    ∃ C P, Keeps (lineSupport (insert x R) s) C ∧ RunsJoined p C P ∧
      P (length p) = pos R s (length p) ∧
      ∀ i, P (p*p) i < p ↔ pos R s (p*p) i < p := by
  let F := insert x R
  let i := entry R x false
  let j := entry R x true
  have e : (swap i j).trans (pos F s (u+1)) = pos F s u := by
    ext k
    have h := fun z => DFunLike.congr_fun step z
    unfold F
    rw [trans_apply,pos_insert hx hs,pos_insert hx hs]
    rcases lt_or_gt_of_ne ne with lt|lt
    · simp only [renameAt,ite_eq_right lt.not_gt,ite_eq_right (show ¬ time (localSite x) < u+1 by omega),Perm.one_apply]
      exact h k
    · simp only [renameAt,ite_eq_left lt,ite_eq_left (lt.trans (Nat.lt_succ_self _))]
      exact h (swap i j k)
  refine ⟨stopAt F s u,stopped F s u i j,?_,runs_stopped e,?_,?_⟩
  · intro c t h
    unfold stopAt
    split
    · rfl
    · exact h
  · ext z
    rw [stopped,ite_eq_left hu,trans_apply,pos_insert hx hs,renameAt,ite_eq_left (time_lt _)]
    simp [changeAt,i,j]
  intro z
  have move : SameHalf R s i j → (pos R s (p*p) (swap i j z) < p ↔ pos R s (p*p) z < p) := by
    intro h
    rcases eq_or_ne z i with rfl|zi
    · rw [swap_apply_left]; exact h.symm
    rcases eq_or_ne z j with rfl|zj
    · rw [swap_apply_right]; exact h
    rw [swap_apply_of_ne_of_ne zi zj]
  unfold stopped F
  split
  · rw [trans_apply,pos_insert hx hs,renameAt]
    split
    · simp [changeAt,i,j]
    · exact move (ok.resolve_left (by omega))
  · rw [pos_insert hx hs,renameAt]
    split
    · exact move (ok.resolve_left (by omega))
    · rfl

/-- The same minimum condition used to split off the nonminimal
Hecke count implies pairwise shortestness for the actual grid. -/
theorem noCancellation_of_minimum (h : Connected.Shortest (lineSupport T s)) : NoCancellation T s := by
  intro x hs hx u hu ne step ok
  obtain ⟨C,P,hc,run,out,blocks⟩ := cancel_pair hx hs hu ne step ok
  have bound := minimum_card_le h hc run out blocks
  have erase := line_erase (insert x T) x
  have m := mem_line (mem_insert_self x T)
  rw [erase_insert hx,hs] at erase
  rw [hs] at m
  rw [erase,card_erase_of_mem m] at bound
  have := card_pos.mpr (show (lineSupport (insert x T) s).Nonempty from ⟨_,m⟩)
  omega

end SymFun.HookRibbon.Circular.Tours.LargeLink
