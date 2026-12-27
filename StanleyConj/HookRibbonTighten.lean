import StanleyConj.HookRibbonTightenLoss

/-!
# The second finite rank change for the common-complement argument

This is the combinatorial analogue of the rank drop on K in §5 of
*A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`.
Using the rank-only argument of 26 December 2026, we produce C
for the `interval` field of `ThreeLossBounds`.
The construction does not require a representation.
-/

namespace SymFun.HookRibbon.Circle.Tighten

open Finset

variable {A I K : Finset ℕ} {R : Finset ℕ → ℕ} {i j k : ℕ}

/-- **Exact cyclic ranks.** For every interval containing K and
missing j the new rank equals the old rank after deleting i.
All other cyclic ranks are unchanged. Indeed the loss condition
forces j to be outside the interval but spanned by it, so the
interval contains K by the proper-prefix theorem. -/
theorem rank_cyclic (h : ShortDependence A R j i K) (r : Positroid A k R)
    (c : Cyclic A I) :
    rank A k R i j K I = if K ⊆ I ∧ j ∉ I then R (I.erase i) else R I := by
  refine le_antisymm (rank_le_bound h r c) ?_
  split
  · exact erase_le_rank h r c.1
  rename_i out
  refine le_of_not_gt fun lt => ?_
  obtain ⟨_,loss,strict⟩ := lossBound h r I c.1 lt
  have nj : j ∉ I := by
    intro ji
    rw [insert_eq_of_mem (mem_erase.mpr ⟨h.step.ne,ji⟩)] at strict
    exact (lt_irrefl _ strict).elim
  exact out ⟨(h.span_iff r.toRank c loss.mem nj).mp loss.span,nj⟩

end SymFun.HookRibbon.Circle.Tighten

namespace SymFun.HookRibbon.Circle

open Finset

variable {A K : Finset ℕ} {R : Finset ℕ → ℕ} {i j k : ℕ}

/-- **Existence of the interval change C.** On a shortest dependence
with first two points j,i and tail K, there is a positroid of the
same total rank whose cyclic ranks weakly decrease, strictly on K.
Every loss has the second finite obstruction of `ThreeLossBounds`.
The no-coloop condition at i is already part of `ShortDependence`.
For the explicit witness and all interval equalities use
`Tighten.rank` and `Tighten.rank_cyclic`. -/
theorem ShortDependence.exists_tightening (h : ShortDependence A R j i K) (r : Positroid A k R) :
    ∃ C, Positroid A k C ∧ (∀ I, Cyclic A I → C I ≤ R I) ∧ C K < R K ∧
      LossBound A R C (fun X => FiniteLoss R i j X ∧ R (X.erase i) < R (insert j (X.erase i))) :=
  ⟨Tighten.rank A k R i j K,Tighten.positroid h r,fun I _ => Tighten.rank_le h r I,
    Nat.lt_of_succ_le (Tighten.drop h r).le,Tighten.lossBound h r⟩

end SymFun.HookRibbon.Circle
