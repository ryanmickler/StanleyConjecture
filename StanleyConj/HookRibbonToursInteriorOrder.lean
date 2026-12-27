import StanleyConj.HookRibbonToursInteriorSwitch

/-!
# Order constraints when a same-label exchange is impossible

This gives the contrapositive of the two exchange moves in the proof
of Theorem 3, §4 of GPT Astra 6.3, *Integral mixed differences for every
hook by a shelling of the circular complex*, unpublished at `6a9e64d`.
We use the order at the comparison, the join and the two ends.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j t u v : ℕ} {F R : Finset (Site p)} {x : Site p} {s : Bool}

/-- Two input paths use the same half of the join. -/
def SameHalf (R : Finset (Site p)) (s : Bool) (i j : ℕ) :=
  pos R s (p*p) i < p ↔ pos R s (p*p) j < p

/-- A second crossing of the two ridge inputs gives a repair when
it is in the same grid as the deletion or both paths use one half. -/
theorem repair_of_reversal (hf : lineSupport F (side x) ∈ supports p a b)
    (hx : x ∈ F) (hr : F.erase x = R) (hs : side x = s)
    (hi : entry R x false = i) (hj : entry R x true = j)
    (hu : u < length p) (ne : u ≠ time (localSite x))
    (ok : (u < p*p ↔ time (localSite x) < p*p) ∨ SameHalf R s i j)
    (l : pos R s u j < pos R s u i) (r : pos R s (u+1) i < pos R s (u+1) j) :
    LineRepair a b F x := by
  subst s R
  let R := F.erase x
  have step := reversal_step l r
  rw [swap_comm] at step
  apply repair_of_matches hf hx hu ne
  · intro e
    rw [pos,trans_apply,trans_apply,e,refl_apply,refl_apply] at r
    exact l.asymm r
  apply (runs_stopped step).matches hf
  · ext z
    rw [stopped,ite_eq_left hu,trans_apply,pos_after hx (time_lt _) z,hi,hj]
  intro z
  have join : pos F (side x) (p*p) z =
      pos R (side x) (p*p) (if time (localSite x) < p*p then swap i j z else z) := by
    split
    next h => rw [pos_after hx h,hi,hj]
    next h => rw [pos_before F x (le_of_not_gt h)]
  have move : SameHalf R (side x) i j →
      (pos R (side x) (p*p) (swap i j z) < p ↔ pos R (side x) (p*p) z < p) := by
    intro h
    rcases eq_or_ne z i with rfl|zi
    · rw [swap_apply_left]; exact h.symm
    rcases eq_or_ne z j with rfl|zj
    · rw [swap_apply_right]; exact h
    rw [swap_apply_of_ne_of_ne zi zj]
  rw [join,stopped]
  split_ifs <;> try rfl
  · exact move (ok.resolve_left (by omega))
  · exact (move (ok.resolve_left (by omega))).symm

/-- An inversion between any two times has a witnessing reversal
at one adjacent step in the corresponding interval. -/
theorem reversal_between (h : t ≤ v)
    (l : pos R s t j < pos R s t i) (r : pos R s v i < pos R s v j) :
    ∃ u, t ≤ u ∧ u < v ∧ pos R s u j < pos R s u i ∧
      pos R s (u+1) i < pos R s (u+1) j := by
  induction v, h using Nat.le_induction with
  | base => exact (l.asymm r).elim
  | succ v h ih =>
    have ne : j ≠ i := fun e => l.ne (congrArg _ e)
    rcases lt_or_gt_of_ne ((pos R s v).injective.ne ne) with he | he
    · exact ⟨v,h,lt_add_one _,he,r⟩
    obtain ⟨u,hu,hv,g⟩ := ih he
    exact ⟨u,hu,hv.trans (Nat.lt_succ_self _),g⟩

/-- In the absence of a second same-label repair, the earlier path
was earlier at the start if the contact is in the first grid or the
two paths use the same half. The analogous conclusion holds at the
end for the second grid. -/
theorem no_repair_order (hf : lineSupport F (side x) ∈ supports p a b)
    (hx : x ∈ F) (hr : F.erase x = R) (hs : side x = s)
    (hi : entry R x false = i) (hj : entry R x true = j)
    (no : ¬ LineRepair a b F x) :
    (t ≤ time (localSite x) →
      (time (localSite x) < p*p ∨ p*p ≤ t ∨ SameHalf R s i j) →
      pos R s t i < pos R s t j) ∧
    (time (localSite x) < t → t ≤ length p →
      (p*p ≤ time (localSite x) ∨ t ≤ p*p ∨ SameHalf R s i j) →
      pos R s t j < pos R s t i) := by
  have ne : i ≠ j := by rw [← hi,← hj]; exact entries_ne _ _
  have hx' : x ∉ R := by rw [← hr]; exact notMem_erase _ _
  have m := time_lt (localSite x)
  constructor
  · intro le ok
    rcases lt_or_gt_of_ne ((pos R s t).injective.ne ne) with l|l
    · exact l
    have r : pos R s (time (localSite x)) i < pos R s (time (localSite x)) j := by
      rw [← hi,← hj,← hs,pos_entry,pos_entry]
      simp
    obtain ⟨u,hu,hv,b,c⟩ := reversal_between le l r
    apply (no (repair_of_reversal hf hx hr hs hi hj (hv.trans m) hv.ne ?_ b c)).elim
    rcases ok with h|h|h
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr h
  · intro le ht ok
    rcases lt_or_gt_of_ne ((pos R s t).injective.ne ne.symm) with l|l
    · exact l
    have r : pos R s (time (localSite x)+1) j < pos R s (time (localSite x)+1) i := by
      rw [← hi,← hj,← hs,pos_after_cross hx',pos_after_cross hx']
      simp
    obtain ⟨u,hu,hv,b,c⟩ := reversal_between le r l
    apply (no (repair_of_reversal hf hx hr hs hi hj (hv.trans_le ht) (by omega) ?_ b c)).elim
    rcases ok with h|h|h
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr h

/-- Erasure interchanges the endpoint positions of the two inputs
after the switch and leaves their earlier positions unchanged. -/
theorem repair_positions (hx : x ∈ F) (hr : F.erase x = R) (hs : side x = s)
    (hi : entry R x false = i) (hj : entry R x true = j)
    (t : ℕ) :
    pos F s t i = (if time (localSite x) < t then pos R s t j else pos R s t i) ∧
    pos F s t j = (if time (localSite x) < t then pos R s t i else pos R s t j) := by
  subst s R
  split
  next h => rw [pos_after hx h,pos_after hx h,hi,hj,swap_apply_left,swap_apply_right]; exact ⟨rfl,rfl⟩
  next h => rw [pos_before F x (le_of_not_gt h)]; exact ⟨rfl,rfl⟩

end SymFun.HookRibbon.Circular.Tours
