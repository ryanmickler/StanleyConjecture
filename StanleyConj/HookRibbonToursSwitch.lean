import StanleyConj.HookRibbonToursGrid

/-!
# Changing one switch of a joined grid

We prove the transposition rule of Codex's unpublished
`bdd_circular_ridges.md`, §3, “Deleting a crossing” at `52e4bc7`,
directly for the positional permutations. No assumption on ranks,
reducedness or compatibility is needed for this rule.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Equiv Finset

variable {p t : ℕ} {F G R : Finset (Site p)} {x y : Site p}

/-- The two entries at a site occupy consecutive positions in the
indicated order immediately before the step. -/
theorem pos_entry (R : Finset (Site p)) (x : Site p) (c : Bool) :
    pos R (side x) (time (localSite x)) (entry R x c) =
      lower p (time (localSite x)) + c.toNat := by
  simp [entry,port]

/-- A switch compares two distinct entries. -/
theorem entries_ne (R : Finset (Site p)) (x : Site p) :
    entry R x false ≠ entry R x true := by
  intro e
  have h := pos_entry R x false
  rw [e,pos_entry] at h
  simp at h

/-- In the ridge word a deleted contact becomes a crossing. -/
theorem pos_after_cross (hx : x ∉ R) (c : Bool) :
    pos R (side x) (time (localSite x)+1) (entry R x c) =
      lower p (time (localSite x)) + (!c).toNat := by
  rw [pos,trans_apply,pos_entry]
  cases c <;> simp [move,siteAt_time,hx]

/-- Away from the time of the changed contact the individual steps agree. -/
theorem move_erase (F : Finset (Site p)) (x : Site p) (ht : t ≠ time (localSite x)) :
    move (F.erase x) (side x) t = move F (side x) t := by
  unfold move
  cases e : siteAt p (side x) t with
  | none => rfl
  | some y =>
    have ne : y ≠ x := by rintro rfl; exact ht (of_siteAt e).2.symm
    simp [ne]

/-- The ridge and its repair agree up to the input of the switch. -/
theorem pos_before (F : Finset (Site p)) (x : Site p) (ht : t ≤ time (localSite x)) :
    pos F (side x) t = pos (F.erase x) (side x) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pos,pos,ih (by omega),move_erase F x (by omega)]

/-- **One-switch rule.** From the output of the switch onwards the
repair interchanges the two original inputs of the ridge word. -/
theorem pos_after (hx : x ∈ F) (ht : time (localSite x) < t) (z : ℕ) :
    pos F (side x) t z = pos (F.erase x) (side x) t
      (swap (entry (F.erase x) x false) (entry (F.erase x) x true) z) := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [pos,pos,trans_apply,trans_apply,pos_before F x le_rfl,
      (pos (F.erase x) _ _).injective.map_swap,pos_entry,pos_entry]
    simp [move,siteAt_time,hx]
  | succ t ht ih =>
    rw [pos,pos,trans_apply,trans_apply,ih,move_erase F x (by omega)]

/-- Equal final permutations of two repairs force equality of their
transpositions on the entries of the common ridge. -/
theorem switch_eq (hx : x ∈ F) (hy : y ∈ G) (hr : F.erase x = G.erase y)
    (hs : side x = side y) (he : pos F (side x) (length p) = pos G (side y) (length p)) :
    swap (entry (F.erase x) x false) (entry (F.erase x) x true) =
      swap (entry (F.erase x) y false) (entry (F.erase x) y true) := by
  ext z
  have e := DFunLike.congr_fun he z
  rw [pos_after hx (time_lt _),pos_after hy (time_lt _),← hr,← hs] at e
  exact (pos _ _ _).injective e

/-- Two repairs with the same output involve exactly the same two
entries, in one order or the other. -/
theorem switch_orders (hx : x ∈ F) (hy : y ∈ G) (hr : F.erase x = G.erase y)
    (hs : side x = side y) (he : pos F (side x) (length p) = pos G (side y) (length p)) :
    (entry (F.erase x) x false = entry (F.erase x) y false ∧
     entry (F.erase x) x true = entry (F.erase x) y true) ∨
    (entry (F.erase x) x false = entry (F.erase x) y true ∧
     entry (F.erase x) x true = entry (F.erase x) y false) := by
  have eq := switch_eq hx hy hr hs he
  have ne := entries_ne (F.erase x) x
  have l := DFunLike.congr_fun eq (entry (F.erase x) x false)
  rw [swap_apply_left] at l
  have cases' := (swap_apply_ne_self_iff.mp (l ▸ ne.symm :
    swap (entry (F.erase x) y false) (entry (F.erase x) y true)
      (entry (F.erase x) x false) ≠ entry (F.erase x) x false)).2
  rcases cases' with e | e
  · left
    rw [e,swap_apply_left] at l
    exact ⟨e,l⟩
  · right
    rw [e,swap_apply_right] at l
    exact ⟨e,l⟩

end SymFun.HookRibbon.Circular.Tours
