import StanleyConj.HookRibbonTourGridCount
import StanleyConj.HookRibbonToursExchange

/-!
# The priority test along a segment of the joined tour

For `mixed_hook_tours.md` at `6a9e64d`, §6, we compare the positive
omissions of the Hecke operators with the incoming paths of the
joined grids. A name at a position is read by the permutation in
the word calculation. The grid instead follows each name to its
position, so the two permutations are inverse.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset

variable {m : ℕ} {L R : List (Fin m × Bool)} {π : Fin (m+1) ↪ ℕ}
  {σ : Perm (Fin (m+1))}

/-- A flagging whose omitted comparisons are increasing in the
order π when the initial list of names is σ. -/
def Ordered (π : Fin (m+1) ↪ ℕ) (σ : Perm (Fin (m+1))) (L : List (Fin m × Bool)) : Prop :=
  L ∈ positive π (L.map Prod.fst) σ

/-- A segment of length zero imposes no comparisons. -/
theorem ordered_nil : Ordered π σ [] := by simp [Ordered,positive]

/-- A crossing updates the list of incoming names and a contact
tests the order of its two names without changing the list. -/
theorem ordered_cons (i : Fin m) (b : Bool) :
    Ordered π σ ((i,b) :: L) ↔
      (b = false → π (σ i.castSucc) < π (σ i.succ)) ∧ Ordered π (σ * step (i,b)) L := by
  cases b <;> by_cases h : π (σ i.castSucc) < π (σ i.succ) <;>
    simp [Ordered,positive,step,h]

/-- The second segment starts with the names left by the first. -/
theorem ordered_append :
    Ordered π σ (L ++ R) ↔ Ordered π σ L ∧ Ordered π (σ * out L) R := by
  induction L generalizing σ with
  | nil => simp [ordered_nil]
  | cons a L ih =>
    obtain ⟨i,b⟩ := a
    rw [List.cons_append,ordered_cons,ih,ordered_cons,out_cons,mul_assoc,and_assoc]

end SymFun.HookRibbon.Words.TourHecke

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Words.TourHecke Equiv Finset

variable {n u v w : ℕ} {P T : Finset (LSite (n+1))}
  {L R : List (Fin (n+1+n) × Bool)} {π : Fin (n+1+n+1) ↪ ℕ}

/-- The input name arriving at a port of the joined line with support
T. The two ports are numbered in joined order in both squares. -/
def incoming (T : Finset (LSite (n+1))) (z : LSite (n+1)) (b : Bool) : Fin (n+1+n+1) :=
  ⟨entry (T.disjSum T) (.inl z) b,by
    have := entry_bound (T.disjSum T) (.inl z) b
    omega⟩

/-- At joined time u the grid sends each name to the inverse image
of that name under the current word permutation. -/
def Tracks (T : Finset (LSite (n+1))) (u : ℕ) (σ : Perm (Fin (n+1+n+1))) : Prop :=
  ∀ i, (σ⁻¹ i).val = pos (T.disjSum T) false u i.val

/-- A segment starting at time u and ending just before v updates
the path positions correctly. Its omitted letters test the incoming
names at exactly the contacts of T outside P in this time interval. -/
def ReadsSegment (P T : Finset (LSite (n+1))) (π : Fin (n+1+n+1) ↪ ℕ)
    (u v : ℕ) (L : List (Fin (n+1+n) × Bool)) : Prop :=
  ∀ σ, Tracks T u σ → Tracks T v (σ * out L) ∧ (Ordered π σ L ↔
    ∀ z ∈ T, z ∉ P → u ≤ time z → time z < v →
      π (incoming T z false) < π (incoming T z true))

/-- The empty time interval has empty trace. -/
theorem reads_empty : ReadsSegment P T π u u [] := by
  intro σ h
  simp only [out_nil,mul_one,ordered_nil,true_iff]
  exact ⟨h,fun _ _ _ l r => (r.not_ge l).elim⟩

/-- Consecutive segments read the concatenation of their traces. -/
theorem ReadsSegment.append (f : ReadsSegment P T π u v L) (g : ReadsSegment P T π v w R)
    (uv : u ≤ v) (vw : v ≤ w) : ReadsSegment P T π u w (L ++ R) := by
  intro σ h
  obtain ⟨hf,ef⟩ := f σ h
  obtain ⟨hg,eg⟩ := g _ hf
  rw [out_append,← mul_assoc,ordered_append,ef,eg]
  refine ⟨hg,⟨?_,?_⟩⟩
  · rintro ⟨a,b⟩ z hz hp l r
    rcases lt_or_ge (time z) v with e|e
    · exact a z hz hp l e
    · exact b z hz hp e r
  · exact fun a => ⟨fun z hz hp l r => a z hz hp l (lt_of_lt_of_le r vw),
      fun z hz hp l r => a z hz hp (uv.trans l) r⟩

end SymFun.HookRibbon.Circular.Connected
