import StanleyConj.HookRibbonTourGridData

/-!
# Decoding the joined targets as supports

For the one-line comparison of `mixed_hook_tours.md` at `6a9e64d`,
§6, a label is tested by the output of the joined word together
with the halves at the join. These data determine exactly the label
of a largest support. A flagging for this target with the prescribed
number of crossings recovers a unique support. We use the fixed-label
correspondence of `bdd_circular_subwords.md` at `52e4bc7`, §§3–5.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Words.TourHecke Equiv Finset

variable {n a b : ℕ} {P S T : Finset (LSite (n+1))}
  {L R : List (Fin (n+1+n) × Bool)} {J : JoinedWords n n}

/-- The two forward traces as read in the joined traversal. -/
def joinedTrace (P S : Finset (LSite (n+1))) : FlagPair n n :=
  let p := pair P (contactAt S)
  (p.1,backward p.2)

/-- Reversing the second trace is invertible. -/
theorem joinedTrace_eq_iff :
    joinedTrace P T = (L,R) ↔ pair P (contactAt T) = (L,backward R) := by
  simp only [joinedTrace,Prod.ext_iff]
  exact and_congr_right fun _ => ⟨fun h => by rw [← h,backward_backward],
    fun h => by rw [h,backward_backward]⟩

/-- The blocks and joined output of the witness S test whether the
two forward words fit the data. The second flagging is given in the
order in which it is read by the joined traversal. -/
theorem fits_iff_target (hp : P ⊆ S) (hj : J.Fits (pair P (contactAt S)))
    (words : (L.map Prod.fst,R.map Prod.fst) = lineWords P) :
    J.Fits (L,backward R) ↔
      HasBlocks (n+1) (lineTarget S).1 (out L) ∧ out L * out R = (lineTarget S).2 := by
  rw [lineWords_eq P (contactAt S)] at words
  obtain ⟨le,re⟩ := Prod.mk.inj words
  have rb : (backward R).map Prod.fst = J.B := by
    rw [backward_map,re,← backward_map,backward_backward,hj.2.1]
  rw [lineTarget_eq hp]
  simp only [firstBlock_eq hj.blocks.1]
  have eq : out L * out R = joinedOut L (backward R) := by
    rw [joinedOut,backward_backward]
  rw [eq,joinedOut_iff]
  constructor
  · intro h
    exact ⟨h.blocks.1,h.partner_eq hj⟩
  · rintro ⟨ht,he⟩
    exact hj.of_partner (le.trans hj.1) rb ht he.symm

/-- **Decoding at the minimum length.** Given a witness S over P,
any flagging of the prescribed grids with the same target and
crossing count comes from exactly one support T over P with the
same label. No positivity or circuit hypothesis enters this result. -/
theorem decode_target (hs : S ∈ supports (n+1) a b) (hp : P ⊆ S)
    (words : (L.map Prod.fst,R.map Prod.fst) = lineWords P)
    (hb : HasBlocks (n+1) (lineTarget S).1 (out L))
    (he : out L * out R = (lineTarget S).2)
    (count : flags L + flags R + S.card = 2*((n+1)*(n+1))) :
    ∃! T, P ⊆ T ∧ T ∈ supports (n+1) a b ∧ label T = label S ∧ joinedTrace P T = (L,R) := by
  obtain ⟨J,hj⟩ := JoinedWords.exists_fitting (pair P (contactAt S))
  have fit := (fits_iff_target hp hj words).mpr ⟨hb,he⟩
  have sol := fit.solution_of_le (witness_solution hs hp hj) (by
    have := pair_count hp
    simp only [flags_backward]
    omega)
  obtain ⟨T,ht,supp,lab,eq⟩ := (solution_iff_support hs hp hj).mp sol
  refine ⟨T,⟨ht,supp,lab,joinedTrace_eq_iff.mpr eq⟩,?_⟩
  rintro U ⟨hu,_,_,f⟩
  exact pair_inj hu ht ((joinedTrace_eq_iff.mp f).trans eq.symm)

/-- **Targets and matching labels agree.** For any two largest
supports of the same ranks, the first-block prescription and joined
permutation agree exactly when their matching labels agree. -/
theorem lineTarget_iff_label (hs : S ∈ supports (n+1) a b)
    (ht : T ∈ supports (n+1) a b) :
    lineTarget T = lineTarget S ↔ label T = label S := by
  let P : Finset (LSite (n+1)) := ∅
  obtain ⟨J,hj⟩ := JoinedWords.exists_fitting (pair P (contactAt S))
  have hp : P ⊆ S := empty_subset _
  have hq : P ⊆ T := empty_subset _
  constructor
  · intro e
    have hb : HasBlocks (n+1) (lineTarget S).1 (out (pair P (contactAt T)).1) := by
      rw [← e,lineTarget_eq hq]
      exact hasFirstBlock _ _
    have he : joinedOut (pair P (contactAt T)).1 (pair P (contactAt T)).2 =
        (lineTarget S).2 := by rw [← e,lineTarget_eq hq]
    have count := pair_count hq
    rw [(mem_supports.mp ht).1.trans (mem_supports.mp hs).1.symm] at count
    obtain ⟨U,hu,_,lab,eq⟩ := (decode_target hs hp
      (lineWords_eq P (contactAt T)).symm hb he (by rwa [flags_backward])).exists
    have f := joinedTrace_eq_iff.mp eq
    rw [backward_backward] at f
    rwa [← pair_inj hu hq f]
  · intro e
    have fit := (fits_iff_matches hs hp hj (keeps_of_subset hq)).mpr (matches_of_label hs ht e)
    rw [lineTarget_eq hq,lineTarget_eq hp]
    exact Prod.ext ((firstBlock_eq fit.blocks.1).trans (firstBlock_eq hj.blocks.1).symm)
      (joinedOut_iff.mpr (fit.partner_eq hj))

end SymFun.HookRibbon.Circular.Connected
