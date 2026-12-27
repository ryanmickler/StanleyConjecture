import StanleyConj.HookRibbonTourGridTargets

/-!
# Restoring omitted comparisons in the original grids

In the one-line argument for Theorem 7 of `mixed_hook_tours.md`
at `6a9e64d`, §6, a deletion is initially a cell of a full square.
It need not be in the triangular grid. We restore the comparison
with a clear flag, so that a solution of the shortened word gives
one of the original word. The latter solution will certify that the
cell was a site.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset

variable {m : ℕ} {A L : List (Fin m × Bool)}

/-- Reinserting every omitted letter with a clear flag preserves
the output and number of crossings. Every omission of the first
word remains an omission in the restored flagging. -/
theorem restore_crossings (h : L.map Prod.fst = crossings A) :
    ∃ U, Clears U A ∧ out U = out L ∧ flags U = flags L := by
  induction A generalizing L with
  | nil =>
    have : L = [] := by simpa [crossings] using h
    subst L
    exact ⟨[],.nil,rfl,rfl⟩
  | cons a A ih =>
    obtain ⟨i,_|_⟩ := a
    · obtain ⟨U,hU,e,f⟩ := ih (L := L) (by simpa [crossings] using h)
      exact ⟨(i,false) :: U,.cons ⟨rfl,fun x => x⟩ hU,by simp [step,e],by simp [f]⟩
    · cases L with
      | nil => simp [crossings] at h
      | cons a L =>
        obtain ⟨j,b⟩ := a
        simp [crossings] at h
        obtain ⟨rfl,h⟩ := h
        obtain ⟨U,hU,e,f⟩ := ih h
        exact ⟨(j,b) :: U,.cons ⟨rfl,fun _ => rfl⟩ hU,by rw [out_cons,out_cons,e],
          by rw [flags_cons,flags_cons,f]⟩

/-- Reversing the second grid respects inclusion of the crossing flags. -/
theorem clears_backward (h : Clears L A) : Clears (backward L) (backward A) := by
  rw [Clears,backward,backward,List.forall₂_map_left_iff,List.forall₂_map_right_iff,
    List.forall₂_reverse_iff]
  exact List.Forall₂.imp (fun _ _ he => ⟨congrArg Fin.rev he.1,he.2⟩) h

/-- Keeping just the crossings commutes with reversing the second grid. -/
theorem crossings_backward (L : List (Fin m × Bool)) :
    crossings (backward L) = (crossings L).reverse.map Fin.rev := by
  simp [backward,crossings,List.filter_map,List.filter_reverse,List.map_reverse,
    Function.comp_def]

/-- A completion counted by the joined enumerator has the prescribed
words, blocks and output. Its crossing count complements its degree. -/
theorem choice_data {k d : ℕ} {π : Fin (m+1) ↪ ℕ} {D : Set (Fin (m+1))}
    {τ : Perm (Fin (m+1))} {R : List (Fin m × Bool)} {x : Grids m}
    (h : ⟨L,R⟩ ∈ joinedChoices π k D 1 τ x.1 x.2 d) :
    (L.map Prod.fst,R.map Prod.fst) = x ∧ HasBlocks k D (out L) ∧
    out L * out R = τ ∧ flags L + flags R + d = x.1.length + x.2.length := by
  classical
  obtain ⟨hp,hb,he,hs⟩ := mem_filter.mp h
  obtain ⟨hL,hR⟩ := mem_sigma.mp hp
  have h₁ : L.map Prod.fst = x.1 := positive_word π x.1 1 hL
  have h₂ : R.map Prod.fst = x.2 := positive_word π x.2 (1 * out L) hR
  change HasBlocks k D (1 * out L) at hb
  change 1 * out L * out R = τ at he
  rw [one_mul] at hb he
  refine ⟨Prod.ext h₁ h₂,hb,he,?_⟩
  have le₁ : flags L ≤ x.1.length := by rw [← h₁,List.length_map]; exact List.countP_le_length
  have le₂ : flags R ≤ x.2.length := by rw [← h₂,List.length_map]; exact List.countP_le_length
  change x.1.length - flags L + (x.2.length - flags R) = d at hs
  omega

end SymFun.HookRibbon.Words.TourHecke
