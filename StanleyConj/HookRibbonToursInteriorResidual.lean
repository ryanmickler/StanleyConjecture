import StanleyConj.HookRibbonToursInterior
import StanleyConj.HookRibbonResidualRidges

/-!
# Positive fixed-path comparisons in residual ranks

For positive residual ranks the order proof for `residual_tour.md`
(unpublished, §3 at `8709e14`, Lemma 4) differs at the reconnection.
We use the complete residual tour and the same sorting bounds and
support exchange as in the ordinary case.
-/

namespace SymFun.HookRibbon.Circular.Tours.Residual

open Finset Equiv

variable {a b : ℕ} {F : Finset (Site (a+b))}

/-- The residual successor of a blank is no earlier in priority,
except for the return to the initial slot. -/
theorem priority_next (a b : ℕ) (s : Bool) (i : ℕ)
    (ne : residualNextBlank a b s i ≠ (false,0)) :
    priority (a+b) a b (s,i) ≤ priority (a+b) a b (residualNextBlank a b s i) := by
  cases s <;> simp only [residualNextBlank,Bool.false_eq_true,ite_false,ite_true] at ne ⊢
  all_goals
    split_ifs at ne ⊢ <;> try exact (ne rfl).elim
    all_goals
      simp only [priority,Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> omega

/-- The residual connection, including either extra, preserves
priority order before the return to the first blank. -/
theorem priority_connect (a b : ℕ) (s : Bool) (f : ℕ)
    (ne : residualConnect a b s f ≠ (false,0)) :
    (if f < a+b then a+b else priority (a+b) a b (s,f-(a+b))) ≤
      priority (a+b) a b (residualConnect a b s f) := by
  simp only [residualConnect] at ne ⊢
  by_cases lt : f < a+b
  · simp [lt,priority]
  rw [ite_eq_right lt] at ne
  rw [ite_eq_right lt,ite_eq_right lt]
  exact priority_next _ _ _ _ ne

/-- The priority of the entering path is monotone along the residual
tour until it returns to its start. -/
theorem residual_priority (hf : F ∈ residualFacets a b) (z : State)
    (ne : (residualGrid a b).step F z ≠ (residualGrid a b).start) :
    statePriority a b F z ≤ statePriority a b F ((residualGrid a b).step F z) := by
  obtain ⟨s,t,l⟩ := z
  by_cases ht : t < length (a+b)
  · rw [step_grid _ _ _ _ ht]
    exact (priority_move a b F s t l ht).le
  have step : (residualGrid a b).step F (s,t,l) = startAt (residualConnect a b s l) := by
    simp [Machine.step,residualGrid,input,siteAt,ht]
  rw [step] at ne ⊢
  simp only [statePriority,Nat.min_eq_right (le_of_not_gt ht),priority_end (facet_line hf s),
    startAt,Nat.zero_min,pos,refl_symm,refl_apply,Prod.mk.eta]
  exact priority_connect _ _ s l (fun e => ne (congrArg startAt e))

/-- **Interiority in Lemma 4 from the nonfixed case of Lemma 3.**
No connectivity or link sign assertion is needed for this implication. -/
theorem positiveInterior_of_nonfixed (ha : 0 < a) (hb : 0 < b)
    (h : NonfixedShared (a+b) a b) :
    (residualGrid a b).PositiveInterior (residualFacets a b) := by
  intro F hf T keep
  apply interior_of_keeps h hf
  intro s
  exact keeps_of_priority le_rfl (facet_line hf s) (complete_of_facet ha hb hf)
    rfl (residual_priority hf) keep

end SymFun.HookRibbon.Circular.Tours.Residual
