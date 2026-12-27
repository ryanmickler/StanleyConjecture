import StanleyConj.HookRibbonTourGridDeletion

/-!
# Identifying the grid count with the count of supports

In the one-line reduction for `mixed_hook_tours.md` at `6a9e64d`,
§6, fixing one more site may remove some representatives from
the allowed label families. The grid count still tests precisely
the supports through the new prescribed set, even if the original
representative does not contain that set. The argument uses the
two-square correspondence with no prescribed sites first.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Words.TourHecke Equiv Finset

variable {n a b d : ℕ} {P S T : Finset (LSite (n+1))}
  {L R : List (Fin (n+1+n) × Bool)} {π : Fin (n+1+n+1) ↪ ℕ}

/-- The joined trace distinguishes any two sets through P. -/
theorem joinedTrace_inj (hs : P ⊆ S) (ht : P ⊆ T) (e : joinedTrace P S = joinedTrace P T) :
    S = T := by
  apply pair_inj hs ht
  have h := (joinedTrace_eq_iff (L := (pair P (contactAt T)).1)
    (R := backward (pair P (contactAt T)).2)).mp e
  rwa [backward_backward] at h

/-- If the grids over P attain the target of S with minimum length,
then a representative of its label exists through P. The given S
need not contain P. Restore P as contacts in the full squares and
decode the resulting support. -/
theorem exists_label_over (hs : S ∈ supports (n+1) a b)
    (words : (L.map Prod.fst,R.map Prod.fst) = lineWords P)
    (hb : HasBlocks (n+1) (lineTarget S).1 (out L))
    (he : out L * out R = (lineTarget S).2)
    (count : flags L + flags R + S.card = 2*((n+1)*(n+1))) :
    ∃ T ∈ supports (n+1) a b, P ⊆ T ∧ label T = label S := by
  have h := crossings_joinedTrace (empty_subset P)
  rw [← h] at words
  obtain ⟨le,re⟩ := Prod.mk.inj words
  obtain ⟨U,hu,eu,fu⟩ := restore_crossings le
  obtain ⟨V,hv,ev,fv⟩ := restore_crossings re
  rw [← eu] at hb he
  rw [← ev] at he
  rw [← fu,← fv] at count
  have full : ((joinedTrace ∅ P).1.map Prod.fst,(joinedTrace ∅ P).2.map Prod.fst) =
      lineWords ∅ := (lineWords_eq ∅ (contactAt P)).symm
  obtain ⟨T,ht,supp,lab,eq⟩ := (decode_target hs (empty_subset _)
    ((Prod.ext hu.map_fst hv.map_fst).trans full) hb he count).exists
  obtain ⟨Q,hq,sub,e⟩ := sites_of_clearing ht full (by rw [eq]; exact hu) (by rw [eq]; exact hv)
  rw [joinedTrace_inj hq (empty_subset P) e] at sub
  exact ⟨T,supp,sub,lab⟩

/-- **Decoding for any prescribed set.** For a label represented by
S and a grid with d more available letters than the minimum length,
a positive choice of d omissions specifies exactly one support
through P with that label and that trace. -/
theorem decode_grid (hs : S ∈ supports (n+1) a b) (gap : P.card + d = S.card)
    (h : ⟨L,R⟩ ∈ joinedChoices π (n+1) (lineTarget S).1 1 (lineTarget S).2
      (lineWords P).1 (lineWords P).2 d) :
    ∃! T, P ⊆ T ∧ T ∈ supports (n+1) a b ∧ label T = label S ∧ joinedTrace P T = (L,R) := by
  obtain ⟨words,hb,he,count⟩ := choice_data (x := lineWords P) h
  have size := lineWords_length P
  have tot : flags L + flags R + S.card = 2*((n+1)*(n+1)) := by omega
  obtain ⟨U,hu,sub,lab⟩ := exists_label_over hs words hb he tot
  rw [← (lineTarget_iff_label hs hu).mpr lab] at hb he
  rw [← lab]
  rw [(mem_supports.mp hs).1.trans (mem_supports.mp hu).1.symm] at tot
  exact decode_target hu sub words hb he tot

/-- At each omitted comparison outside P, the two incoming names
appear in increasing priority order. The second grid starts from
the permutation left by the first. -/
def PositiveTrace (P T : Finset (LSite (n+1))) (π : Fin (n+1+n+1) ↪ ℕ) : Prop :=
  (joinedTrace P T).1 ∈ positive π (lineWords P).1 1 ∧
  (joinedTrace P T).2 ∈ positive π (lineWords P).2 (out (joinedTrace P T).1)

/-- A support over P of the prescribed label contributes its trace
to the count whenever all its unprescribed omissions are positive. -/
theorem choice_of_support (hs : S ∈ supports (n+1) a b) (ht : T ∈ supports (n+1) a b)
    (hp : P ⊆ T) (hl : label T = label S) (gap : P.card + d = S.card)
    (pos : PositiveTrace P T π) :
    ⟨(joinedTrace P T).1,(joinedTrace P T).2⟩ ∈ joinedChoices π (n+1)
      (lineTarget S).1 1 (lineTarget S).2 (lineWords P).1 (lineWords P).2 d := by
  classical
  have h : T.card = S.card := (mem_supports.mp ht).1.trans (mem_supports.mp hs).1.symm
  have cnt := pair_count hp
  have len := lineWords_length P
  rw [← (lineTarget_iff_label hs ht).mpr hl,lineTarget_eq hp]
  apply mem_filter.mpr
  simp only [mem_sigma,one_mul]
  refine ⟨pos,hasFirstBlock _ _,rfl,?_⟩
  have le (X : List (Fin (n+1+n) × Bool)) : flags X ≤ (X.map Prod.fst).length := by
    rw [List.length_map]
    exact List.countP_le_length
  rw [lineWords_eq P (contactAt T)] at len ⊢
  have u := le (pair P (contactAt T)).1
  have v := le (backward (pair P (contactAt T)).2)
  simp only [joinedTrace,flags_backward] at v len ⊢
  omega

open scoped Classical in
/-- The supports with the label of S containing P and comparing
the incoming names in increasing priority order at every contact
outside P. -/
noncomputable def positiveSupports (a b : ℕ) (P S : Finset (LSite (n+1)))
    (π : Fin (n+1+n+1) ↪ ℕ) :=
  (supports (n+1) a b).filter fun T => P ⊆ T ∧ label T = label S ∧ PositiveTrace P T π

/-- **The grid count counts supports exactly once.** The target is
specified by a representative S which need not contain P. If its
label is unavailable over P, both sides vanish. -/
theorem gridCount_eq (hs : S ∈ supports (n+1) a b) (gap : P.card + d = S.card) :
    gridCount P S π d = (positiveSupports a b P S π).card := by
  classical
  symm
  unfold gridCount positiveSupports
  refine card_bij (fun T _ => ⟨(joinedTrace P T).1,(joinedTrace P T).2⟩) ?_ ?_ ?_
  · intro T h
    obtain ⟨ht,hp,hl,pos⟩ := mem_filter.mp h
    exact choice_of_support hs ht hp hl gap pos
  · intro T ht U hu e
    have f := congrArg (fun p : Σ _ : List (Fin (n+1+n) × Bool), List (Fin (n+1+n) × Bool) =>
      (p.1,p.2)) e
    exact joinedTrace_inj (mem_filter.mp ht).2.1 (mem_filter.mp hu).2.1 f
  · rintro ⟨L,R⟩ h
    obtain ⟨T,hp,ht,hl,e⟩ := (decode_grid hs gap h).exists
    have pos : PositiveTrace P T π := by
      unfold PositiveTrace
      rw [e]
      simpa only [one_mul] using mem_sigma.mp (mem_filter.mp h).1
    exact ⟨T,mem_filter.mpr ⟨ht,hp,hl,pos⟩,by rw [e]⟩

/-- **Nonminimal case of the one-line sign count.** For the two
triangular grids with the opposite line fixed, uniqueness of a
positive completion of each actual ridge implies uniqueness for
the original prescribed set. Each admissible label is represented
once. Only the priority description of signs is used here. -/
theorem positiveSupports_nonminimal {ι : Type*} {I : Finset ι}
    {s : ι → Finset (LSite (n+1))} (priority : ι → Fin (n+1+n+1) ↪ ℕ)
    (hs : ∀ i ∈ I, s i ∈ supports (n+1) a b)
    (hp : ∀ i ∈ I, P ⊆ s i) (gap : ∀ i ∈ I, P.card + 2 = (s i).card)
    (inj : Set.InjOn (fun i => label (s i)) I)
    (bad : ¬ requiresCrossings (n+1) (firstBlock (n+1) (wordPerm (lineWords P).1)) 1
      (wordPerm (lineWords P).1 * wordPerm (lineWords P).2)
      ((lineWords P).1.length + (lineWords P).2.length))
    (ridge : ∀ Q, P ⊆ Q → P.card + 1 = Q.card →
      (∃ i ∈ I, ∃ T ∈ supports (n+1) a b, Q ⊆ T ∧ label T = label (s i)) →
      ∑ i ∈ I, (positiveSupports a b Q (s i) (priority i)).card ≤ 1) :
    ∑ i ∈ I, (positiveSupports a b P (s i) (priority i)).card ≤ 1 := by
  apply le_trans _ (line_nonminimal_unique priority hs hp gap inj bad ?_)
  · exact le_of_eq (sum_congr rfl fun i hi => (gridCount_eq (hs i hi) (gap i hi)).symm)
  · intro Q hq e ext
    apply le_trans _ (ridge Q hq e ext)
    exact le_of_eq (sum_congr rfl fun i hi => gridCount_eq (hs i hi) (by
      have := gap i hi
      omega))

end SymFun.HookRibbon.Circular.Connected
