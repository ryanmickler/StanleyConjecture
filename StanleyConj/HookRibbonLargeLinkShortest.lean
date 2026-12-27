import StanleyConj.HookRibbonLargeLinkGrid
import StanleyConj.HookRibbonToursInteriorTriangle

/-!
# The shortest word on one line and its single omissions

For §6, "The crossing graph when the label varies", of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, unpublished `mixed_hook_tours.md` at `6a9e64d`.
A second comparison of the same two inputs would cancel the first
unless the join separates the comparisons and the inputs have
different halves. The second comparison may be anywhere in the full
square. This gives the orders needed to restore a crossing.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a i j u t : ℕ} {s : Bool} {T : Finset (Site p)} {x y : Site p}
  {X : Finset (Finset (Site p))}

/-- Two crossings of the original names, one at an available site
and one at any other square time, cannot cancel while preserving
the prescribed blocks. -/
def NoCancellation (T : Finset (Site p)) (s : Bool) : Prop :=
  ∀ x, side x = s → x ∉ T → ∀ u, u < length p → u ≠ time (localSite x) →
    (changeAt T x).trans (pos T s (u+1)) = pos T s u →
    ¬ ((u < p*p ↔ time (localSite x) < p*p) ∨
      SameHalf T s (entry T x false) (entry T x true))

/-- An available site crosses its two original paths. -/
theorem step_at (hs : side x = s) (hx : x ∉ T) :
    (changeAt T x).trans (pos T s (time (localSite x)+1)) = pos T s (time (localSite x)) := by
  subst s
  apply reversal_step
  · rw [pos_entry,pos_entry]; simp
  · rw [pos_after_cross hx,pos_after_cross hx]; simp

/-- The full-square condition implies the earlier shortestness test
on just the vertices of the link. -/
theorem NoCancellation.shortLine (h : NoCancellation T s)
    (line : ∀ x ∈ vertices X T, side x = s) : ShortLine X T s := by
  refine ⟨line,?_⟩
  intro x hx y hy ne eq
  have out (v) (hv : v ∈ vertices X T) : v ∉ T := by
    obtain ⟨_,_,m⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp m).2
  have step := step_at (line y hy) (out y hy)
  rw [← eq] at step
  have no := h x (line x hx) (out x hx) _ (time_lt _)
    (time_ne ne.symm ((line y hy).trans (line x hx).symm)) step
  refine ⟨fun e => no (.inl e.symm), fun e => no (.inr ?_)⟩
  have f := congrFun e (entry T x false)
  rw [Function.comp_apply,changeAt,swap_apply_left] at f
  exact (decide_eq_decide.mp f).symm

/-- Before and after the crossing the order cannot reverse again
within its grid, or anywhere if the two halves agree. -/
theorem NoCancellation.order (h : NoCancellation T s) (hx : x ∉ T) (hs : side x = s)
    (hi : entry T x false = i) (hj : entry T x true = j) :
    (t ≤ time (localSite x) →
      (time (localSite x) < p*p ∨ p*p ≤ t ∨ SameHalf T s i j) →
      pos T s t i < pos T s t j) ∧
    (time (localSite x) < t → t ≤ length p →
      (p*p ≤ time (localSite x) ∨ t ≤ p*p ∨ SameHalf T s i j) →
      pos T s t j < pos T s t i) := by
  have ne : i ≠ j := by rw [← hi,← hj]; exact entries_ne _ _
  have m := time_lt (localSite x)
  have stop {v} (hv : v < length p) (diff : v ≠ time (localSite x))
      (l : pos T s v j < pos T s v i) (r : pos T s (v+1) i < pos T s (v+1) j) :
      ¬ ((v < p*p ↔ time (localSite x) < p*p) ∨ SameHalf T s i j) := by
    have step : (changeAt T x).trans (pos T s (v+1)) = pos T s v := by
      rw [changeAt,hi,hj,swap_comm]
      exact reversal_step l r
    simpa only [hi,hj] using h x hs hx v hv diff step
  constructor
  · intro le ok
    rcases lt_or_gt_of_ne ((pos T s t).injective.ne ne) with l|l
    · exact l
    have r : pos T s (time (localSite x)) i < pos T s (time (localSite x)) j := by
      rw [← hi,← hj,← hs,pos_entry,pos_entry]; simp
    obtain ⟨v,hu,hv,b,c⟩ := reversal_between le l r
    exact (stop (hv.trans m) hv.ne b c (by
      rcases ok with v|v|v
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact .inr v)).elim
  · intro le ht ok
    rcases lt_or_gt_of_ne ((pos T s t).injective.ne ne.symm) with l|l
    · exact l
    have r : pos T s (time (localSite x)+1) j < pos T s (time (localSite x)+1) i := by
      rw [← hi,← hj,← hs,pos_after_cross hx,pos_after_cross hx]; simp
    obtain ⟨v,hu,hv,b,c⟩ := reversal_between le r l
    exact (stop (hv.trans_le ht) (by omega) b c (by
      rcases ok with v|v|v
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact .inr v)).elim

/-- At a contact of a single omission the two names are ordered at
the join and at the end of the square where it occurred. A common
half forces the orders at both ends. -/
theorem NoCancellation.forced (h : NoCancellation T s) (hx : x ∉ T) (hs : side x = s)
    (hi : entry T x false = i) (hj : entry T x true = j) :
    pos (insert x T) s (p*p) i < pos (insert x T) s (p*p) j ∧
    (time (localSite x) < p*p ∨ SameHalf (insert x T) s i j → i < j) ∧
    (p*p ≤ time (localSite x) ∨ SameHalf (insert x T) s i j →
      pos (insert x T) s (length p) i < pos (insert x T) s (length p) j) := by
  have ord := fun t => h.order (t := t) hx hs hi hj
  have cut : p*p ≤ length p := by unfold length; omega
  have e := fun t => repair_positions (mem_insert_self _ _) (erase_insert hx) hs hi hj t
  obtain ⟨l,r⟩ := e (p*p)
  have half : SameHalf (insert x T) s i j → SameHalf T s i j := by
    unfold SameHalf
    rw [l,r]
    split
    · exact Iff.symm
    · exact id
  refine ⟨?_,?_,?_⟩
  · rw [l,r]
    split
    next ht => exact (ord _).2 ht cut (.inr (.inl le_rfl))
    next ht => exact (ord _).1 (le_of_not_gt ht) (.inr (.inl le_rfl))
  · intro h'
    exact (ord 0).1 (Nat.zero_le _) (h'.imp_right fun q => .inr (half q))
  · intro h'
    rw [(e _).1,(e _).2,ite_eq_left (time_lt _),ite_eq_left (time_lt _)]
    exact (ord _).2 (time_lt _) le_rfl (h'.imp_right fun q => .inr (half q))

end SymFun.HookRibbon.Circular.Tours.LargeLink
