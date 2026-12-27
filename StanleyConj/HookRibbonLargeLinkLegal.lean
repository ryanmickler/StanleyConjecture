import StanleyConj.HookRibbonLargeLinkDisjoint
import StanleyConj.HookRibbonLargeLinkCut
import StanleyConj.HookRibbonLargeLinkPattern

/-!
# Necessary tests on patterns from the actual shortest line

For GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, unpublished `mixed_hook_tours.md`
at `6a9e64d`, §6, we use the ordered endpoints before either switch.
Every comparison of a completing pair is admissible in the original
word. Two disjoint omissions each give a single triangle, and joint
omission gives the prescribed halves and a planar matching.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b i : ℕ} {s : Bool} {T : Finset (Site p)}
  {X : Finset (Finset (Site p))} {x y : Site p}

/-- The position of the original Y partner indexed by input. -/
def yEnd (T : Finset (Site p)) (s : Bool) (i : ℕ) :=
  Ycoord p (pos T s (length p) i)

/-- The pattern of two specified sites, taken in that order. -/
def patternOf (T : Finset (Site p)) (x y : Site p) : Pattern :=
  ⟨letter T x,letter T y⟩

/-- Action on a name at the end of the two squares. -/
theorem pattern_exit (j : Joins X T x y) (sx : side x = s) (sy : side y = s)
    (lt : time (localSite x) < time (localSite y)) (i : ℕ) :
    pos (insert y (insert x T)) s (length p) i =
      pos T s (length p) ((patternOf T x y).act i) := by
  rw [pos_pair j sx sy lt]
  simp only [renameAt,time_lt,↓reduceIte]
  rfl

/-- Action of the same pattern at the join. -/
theorem pattern_join (j : Joins X T x y) (sx : side x = s) (sy : side y = s)
    (lt : time (localSite x) < time (localSite y)) (i : ℕ) :
    pos (insert y (insert x T)) s (p*p) i =
      pos T s (p*p) ((patternOf T x y).middle i) := by
  rw [pos_pair j sx sy lt]
  simp only [Pattern.middle,patternOf,Letter.cut,letter,decide_eq_true_eq]
  rfl

/-- Each transposition preserves membership in the active set. -/
theorem Letter.Allowed.flip_mem {u : Letter} {V : Finset ℕ} {A B : ℕ → ℕ}
    (h : u.Allowed V A B) (hi : i ∈ V) : u.flip i ∈ V := by
  rw [Letter.flip,swap_apply_def]
  split_ifs <;> first | exact h.left | exact h.right | exact hi

/-- The same holds if the switch has not yet occurred by the join. -/
theorem Letter.Allowed.cut_mem {u : Letter} {V : Finset ℕ} {A B : ℕ → ℕ}
    (h : u.Allowed V A B) (hi : i ∈ V) : u.cut i ∈ V := by
  rw [Letter.cut]
  split
  · exact h.flip_mem hi
  · exact hi

namespace ShortGrid

variable (H : ShortGrid X T s a b)
include H

/-- The two endpoint orders of each used letter are forced in its
own square and in both squares for a common half. -/
theorem allowed (hx : x ∈ vertices X T) :
    (letter T x).Allowed (active T s a) (Xcoord p) (yEnd T s) := by
  have l := H.used hx (entry_mem T x false)
  have r := H.used hx (entry_mem T x true)
  have li := active_line l
  have lj := active_line r
  have nx : x ∉ T := by obtain ⟨_,h⟩ := partner H.pure rfl hx; exact h.2.1
  let t := time (localSite x)
  let i := entry T x false
  let j := entry T x true
  have o := fun q => H.short.order (t := q) nx (H.line _ hx)
    (show entry T x false = i from rfl) (show entry T x true = j from rfl)
  have h₁ := H.ordered.block _ li
  have h₂ := H.ordered.block _ lj
  have half : (Xcoord p i < yEnd T s i ↔ Xcoord p j < yEnd T s j) → SameHalf T s i j := by
    unfold SameHalf yEnd i j
    omega
  refine ⟨l,r,entries_ne _ _,?_,?_,?_,?_⟩
  · intro hyp
    apply (x_order li lj).mpr
    exact (o 0).1 (Nat.zero_le _) (hyp.imp (fun h => of_decide_eq_true h) (fun h => .inr (half h)))
  · intro hyp
    apply (H.ordered.reverse_order li lj).mpr
    apply (o _).2 (time_lt _) le_rfl
    exact hyp.imp (fun h => le_of_not_gt fun v => h (decide_eq_true v)) (fun h => .inr (half h))
  · intro early h
    have e : t < p*p := of_decide_eq_true early
    exact h₁.mp ((h₂.mpr h).trans ((o (p*p)).2 e
      (by unfold length; omega) (.inr (.inl le_rfl))).le)
  · intro late h
    have e : p*p ≤ t := le_of_not_gt fun v => late (decide_eq_true v)
    exact h₂.mp ((h₁.mpr h).trans ((o (p*p)).1 e (.inr (.inl le_rfl))).le)


/-- At most three names can interleave another name after a change. -/
theorem few (h : LabelChange X T s x) :
    (letter T x).Few (active T s a) (Xcoord p) (yEnd T s) := by
  obtain ⟨ord,size,_⟩ := h.triangle H.line H.supp
  refine ⟨_,size.le,fun i hi j hj ne e => mem_active.mpr ⟨j,?_⟩⟩
  apply chord_edge ord (active_line hi) (active_line hj)
  unfold Interleaves
  rw [pos_insert h.used.2 (H.line _ h.used.1),pos_insert h.used.2 (H.line _ h.used.1)]
  simp only [renameAt,time_lt,↓reduceIte]
  exact e

/-- The two actual switches in any completion pass all of the
necessary tests on the original chord diagram. -/
theorem legal (j : Joins X T x y) (lt : time (localSite x) < time (localSite y)) :
    (patternOf T x y).Legal (active T s a) (Xcoord p) (yEnd T s) := by
  have l := H.allowed j.vertex
  have r := H.allowed j.symm.vertex
  have sx := H.line _ j.vertex
  have sy := H.line _ j.symm.vertex
  have h := H.supp _ j.2.2.2
  have ex := pattern_exit j sx sy lt
  refine ⟨l,r,fun e => decide_eq_true (lt.trans (of_decide_eq_true e)),?_,?_,?_,?_⟩
  · intro e
    have same := changeAt_eq (show pairAt T x = pairAt T y from e)
    apply H.different_exit j
    ext i
    rw [ex]
    change pos T s (length p) (changeAt T y (changeAt T x i)) = _
    rw [← same,changeAt,swap_apply_self]
  · intro i hi
    have e := (ordered_support h).block i (active_line hi)
    rw [pattern_join j sx sy lt,ex] at e
    exact (H.ordered.block _ (active_line (r.cut_mem (l.cut_mem hi)))).symm.trans e
  · intro i hi k hk ne
    have nc := extended_uncrossed h (active_line hi) (active_line hk) ne
    unfold exitPos at nc
    rw [← pos_support,ex,ex] at nc
    exact nc
  · intro dis
    exact ⟨H.few (H.disjoint_change j dis),H.few (H.disjoint_change j.symm dis.symm)⟩

end ShortGrid

end SymFun.HookRibbon.Circular.Tours.LargeLink
