import StanleyConj.HookRibbonToursExchange

/-!
# Distinct repairs leave the fixed blank paths alone

This is the first step in Codex's unpublished `bdd_circular_ridges.md`,
§4 at `52e4bc7`. If both switches repair the same incorrect fixed input,
they induce the same transposition. We retain the positions at the join
as well as the final exits.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j : ℕ} {F G R : Finset (Site p)} {x y : Site p} {s : Bool}

/-- The transposition on the starting slots induced by one repair. -/
def changeAt (R : Finset (Site p)) (x : Site p) :=
  swap (entry R x false) (entry R x true)

/-- The joined permutation of the repair is obtained by precomposing
the ridge permutation with `changeAt`. -/
theorem repair_exit (hx : x ∈ F) (hs : side x = s) (i : ℕ) :
    exitPos (lineSupport F s) i = pos (F.erase x) s (length p) (changeAt (F.erase x) x i) := by
  subst s
  unfold exitPos
  rw [← pos_support]
  exact pos_after hx (time_lt _) i

/-- At the join only a repair in the first grid has already switched
the positions. The second grid starts at joined time `p*p`. -/
theorem repair_join (hf : lineSupport F s ∈ supports p a b)
    (hx : x ∈ F) (hs : side x = s) (i : ℕ) :
    exits (lineSupport F s) false i = pos (F.erase x) s (p*p)
      (if time (localSite x) < p*p then changeAt (F.erase x) x i else i) := by
  rw [← (support_equality_general hf).2.2.1,← forward_first _ le_rfl,← pos_support]
  subst s
  split
  next ht => exact pos_after hx ht i
  next ht => rw [pos_before F x (le_of_not_gt ht)]

/-- When two transpositions send one input to the same different
input, they agree everywhere. -/
theorem swap_unique {u v w z k : ℕ}
    (eq : swap u v k = swap w z k) (ne : swap u v k ≠ k) :
    swap u v = swap w z := by
  have hx := (swap_apply_ne_self_iff.mp ne).2
  have hy := (swap_apply_ne_self_iff.mp (show swap w z k ≠ k by rwa [← eq])).2
  rcases hx with h | h <;> rcases hy with h' | h' <;> subst_vars <;>
    simp_all [swap_comm]

/-- If two repairs have different labels, their entry transpositions
are distinct. -/
theorem distinct_changes
    (hf : lineSupport F s ∈ supports p a b) (hg : lineSupport G s ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hr : F.erase x = R) (hr' : G.erase y = R)
    (hs : side x = s) (hs' : side y = s)
    (diff : label (lineSupport F s) ≠ label (lineSupport G s)) :
    changeAt R x ≠ changeAt R y := by
  intro e
  apply diff
  apply (exitPos_eq_iff_label_general hf hg).mp
  ext k
  rw [repair_exit hx hs,repair_exit hy hs',hr,hr',e]

/-- Two different repairs on the same line must leave every fixed
blank alone. The ridge already has each of the fixed pairs. -/
theorem fixed_of_distinct
    (hf : lineSupport F s ∈ supports p a b) (hg : lineSupport G s ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hr : F.erase x = R) (hr' : G.erase y = R)
    (hs : side x = s) (hs' : side y = s)
    (diff : label (lineSupport F s) ≠ label (lineSupport G s))
    (hi : i < p) (hn : i ≠ a) :
    changeAt R x i = i ∧ changeAt R y i = i ∧ pos R s (length p) i = p+i := by
  have l := fixed_blank_exits_general hf hi hn
  have r := fixed_blank_exits_general hg hi hn
  rw [repair_exit hx hs,hr] at l
  rw [repair_exit hy hs',hr'] at r
  have eq := (pos R s (length p)).injective (l.trans r.symm)
  have fix : changeAt R x i = i := by
    by_contra neq
    exact distinct_changes hf hg hx hy hr hr' hs hs' diff (swap_unique eq neq)
  rw [fix] at l
  exact ⟨fix,eq.symm.trans fix,l⟩

/-- An input on the extended line is physical or is the extra blank. -/
def onLine (p a i : ℕ) := i < 2*p ∧ (i < p → i = a)

/-- For distinct labels both entries at either switch belong to
the extended line. -/
theorem entry_onLine
    (hf : lineSupport F s ∈ supports p a b) (hg : lineSupport G s ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hr : F.erase x = R) (hr' : G.erase y = R)
    (hs : side x = s) (hs' : side y = s)
    (diff : label (lineSupport F s) ≠ label (lineSupport G s)) (c : Bool) :
    onLine p a (entry R x c) := by
  refine ⟨entry_bound R x c,fun lt => ?_⟩
  by_contra neq
  have fix := (fixed_of_distinct hf hg hx hy hr hr' hs hs' diff lt neq).1
  have ne := entries_ne R x
  cases c <;> simp [changeAt,ne,Ne.symm ne] at fix

end SymFun.HookRibbon.Circular.Tours
