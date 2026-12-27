import StanleyConj.HookRibbonTourClearing

/-!
# Reducing positive pairs on a nonminimal line to actual ridges

In the proof of Theorem 7 of `mixed_hook_tours.md` at `6a9e64d`,
§6, and the residual variant of `residual_tour.md` at `3424741`,
§5, keep the opposite line fixed. Given one representative per
allowed label over P, a nonminimal word admits at most one positive
pair if each extension of P by a site in a support of one of these
labels admits at most one positive single omission. The priorities
are parameters here. Identifying them with the tour order is a
separate step.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Words.TourHecke Equiv Finset

variable {n a b : ℕ} {P S : Finset (LSite (n+1))} {z : Grids (n+1+n)}
  {π : Fin (n+1+n+1) ↪ ℕ}

/-- **A completable deletion is a site.** If a deletion of the
available words admits a positive single omission for a target
two sites above P, then it gives exactly the words of a set Q
one site above P. A support of that label contains Q. -/
theorem deletion_is_grid (hs : S ∈ supports (n+1) a b) (hp : P ⊆ S)
    (gap : P.card + 2 = S.card) (del : SingleDeletion (lineWords P) z)
    (h : (joinedChoices π (n+1) (lineTarget S).1 1 (lineTarget S).2 z.1 z.2 1).Nonempty) :
    ∃ Q, P ⊆ Q ∧ P.card + 1 = Q.card ∧ z = lineWords Q ∧
      ∃ T ∈ supports (n+1) a b, Q ⊆ T ∧ label T = label S := by
  obtain ⟨A,B,ha,hb,len,rfl⟩ := del
  obtain ⟨⟨L,R⟩,h⟩ := h
  obtain ⟨words,blocks,output,count⟩ := choice_data (x := (crossings A,crossings B)) h
  obtain ⟨le,re⟩ := Prod.mk.inj words
  obtain ⟨U,hu,eu,fu⟩ := restore_crossings le
  obtain ⟨V,hv,ev,fv⟩ := restore_crossings re
  have full := lineWords_length P
  have f : flags U + flags V + S.card = 2*((n+1)*(n+1)) := by
    simp only [crossings_length] at count
    omega
  rw [← eu] at blocks output
  rw [← ev] at output
  obtain ⟨T,ht,supp,lab,eq⟩ := (decode_target hs hp
    (Prod.ext (hu.map_fst.trans ha) (hv.map_fst.trans hb)) blocks output f).exists
  obtain ⟨Q,hq,sub,e⟩ := sites_of_clearing ht (Prod.ext ha hb)
    (by rw [eq]; exact hu) (by rw [eq]; exact hv)
  have wz := crossings_joinedTrace hq
  rw [e] at wz
  refine ⟨Q,hq,?_,wz,T,supp,sub,lab⟩
  have tot := lineWords_length Q
  rw [← wz] at tot
  simp only [crossings_length] at tot
  omega

/-- The number of completions of a grid with d positive omissions
and the output and first block of S, for a fixed priority order. -/
noncomputable def gridCount (P S : Finset (LSite (n+1))) (π : Fin (n+1+n+1) ↪ ℕ) (d : ℕ) :=
  (joinedChoices π (n+1) (lineTarget S).1 1 (lineTarget S).2
    (lineWords P).1 (lineWords P).2 d).card

/-- **The nonminimal one-line reduction on the grids.** Count each
allowed label just once. Assume that each ridge extending P inside a
support of an allowed label admits at most one positive completion
across all allowed labels. Then the original grid admits at most
one positive pair when the full word is nonminimal for its own
blocks and output. Both rank conventions are allowed. -/
theorem line_nonminimal_unique {ι : Type*} {I : Finset ι}
    {s : ι → Finset (LSite (n+1))} (priority : ι → Fin (n+1+n+1) ↪ ℕ)
    (hs : ∀ i ∈ I, s i ∈ supports (n+1) a b)
    (hp : ∀ i ∈ I, P ⊆ s i) (gap : ∀ i ∈ I, P.card + 2 = (s i).card)
    (inj : Set.InjOn (fun i => label (s i)) I)
    (bad : ¬ requiresCrossings (n+1) (firstBlock (n+1) (wordPerm (lineWords P).1)) 1
      (wordPerm (lineWords P).1 * wordPerm (lineWords P).2)
      ((lineWords P).1.length + (lineWords P).2.length))
    (ridge : ∀ Q, P ⊆ Q → P.card + 1 = Q.card →
      (∃ i ∈ I, ∃ T ∈ supports (n+1) a b, Q ⊆ T ∧ label T = label (s i)) →
      ∑ i ∈ I, gridCount Q (s i) (priority i) 1 ≤ 1) :
    ∑ i ∈ I, gridCount P (s i) (priority i) 2 ≤ 1 := by
  classical
  apply nonminimal_unique (x := lineWords P) (B := fun i => (lineTarget (s i)).1)
    (τ := fun i => (lineTarget (s i)).2) (π := priority) (hasFirstBlock _ _) bad
  · intro i hi j hj h
    exact inj hi hj ((lineTarget_iff_label (hs j hj) (hs i hi)).mp h)
  · exact fun i hi => lineTarget_pair_bound (hs i hi) (gap i hi)
  · intro z hz
    by_cases h : ∃ i ∈ I, (joinedChoices (priority i) (n+1) (lineTarget (s i)).1 1
        (lineTarget (s i)).2 z.1 z.2 1).Nonempty
    · obtain ⟨i,hi,h⟩ := h
      obtain ⟨Q,hq,card,eq,ht⟩ := deletion_is_grid (hs i hi) (hp i hi) (gap i hi) hz h
      rw [eq]
      exact ridge Q hq card ⟨i,hi,ht⟩
    · rw [sum_eq_zero (fun i hi => card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
        fun he => h ⟨i,hi,he⟩))]
      exact Nat.zero_le _

end SymFun.HookRibbon.Circular.Connected
