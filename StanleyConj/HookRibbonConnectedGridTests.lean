import StanleyConj.HookRibbonConnectedArcScore

/-!
# The interval test as inequalities on block counts

Equation (2) translated by (9) of GPT Astra 6.3, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §§1 and 6. The equivalence
holds even for prescriptions without an extension. Empty intervals
enforce the comparisons with no internal arcs.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours Equiv

variable {p a b s v t : ℕ} {x : ℕ → ℕ} {E : Perm ℕ} {P S : Finset (LSite p)}

/-- All upper bounds on the block counts of a proposed partition
obtained from the two greedy grids of P. -/
def Tests (a : ℕ) (P : Finset (LSite p)) (x : ℕ → ℕ) : Prop :=
  ∀ I r, Caps p (a+1) (gridCounts P) I r → (count x I : ℤ) ≤ r

/-- A larger suffix threshold cannot increase a prefix count. -/
theorem prefix_anti (σ : Perm ℕ) (t : ℕ) (sv : s ≤ v) :
    countGE σ v t ≤ countGE σ s t := by
  apply sum_le_sum
  intro i _
  split_ifs <;> omega

/-- No input of a bounded physical prefix lies beyond the last
physical letter, so the end threshold can be clamped to p. -/
theorem prefix_end (P : Finset (LSite p)) (c : Bool) (ht : t ≤ p) (v : ℕ) :
    countGE (exits P c) (p+min v p) t = countGE (exits P c) (p+v) t := by
  apply sum_congr rfl
  intro i hi
  have lt : (exits P c).symm i < 2*p := input_lt
    (fun z hz => sorted_fixed P c le_rfl hz) (by have := mem_range.mp hi; omega)
  split_ifs <;> omega

/-- On each physical interval the single threshold test is exactly
the cap on the corresponding cyclic interval. -/
theorem ReadsPhysical.test (h : ReadsPhysical p E (previous (range (p+1)) x))
    (cnt : count x (range (p+1)) = a+1) (P : Finset (LSite p)) (c : Bool) (t : ℕ)
    (sv : s ≤ v) (vp : v ≤ p) :
    ((count x (tested p c s v) : ℤ) ≤ capacity p (a+1) (gridCounts P) c s v t) ↔
      p-s ≤ countGE (exits P c) (p+s) (2*p-t) +
        countGE (exits P (!c)) (p+v) t + physicalScore p a E c s v := by
  have e := h.blocks c sv vp a
  cases c <;> simp only [capacity,gridCounts,Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;> omega

/-- **Equivalence for all cuts.** The finite interval inequalities
suffice at arbitrary suffix thresholds, including reversed endpoints. -/
theorem ReadsPhysical.iff_tests (h : ReadsPhysical p E (previous (range (p+1)) x))
    (cnt : count x (range (p+1)) = a+1) :
    IntervalBounds P a E ↔ Tests a P x := by
  constructor
  · rintro g _ _ ⟨c,s,v,t,sv,vp,ht,rfl,rfl⟩
    exact (h.test cnt P c t sv vp).mpr (g _ _ _ _ ht)
  intro g c s v t ht
  by_cases sp : p ≤ s
  · omega
  have bound (u : ℕ) (su : s ≤ u) (up : u ≤ p) :=
    (h.test cnt P c t su up).mp (g _ _ ⟨c,s,u,t,su,up,ht,rfl,rfl⟩)
  by_cases sv : s ≤ v
  · have e := bound (min v p) (by omega) (by omega)
    rw [prefix_end P _ ht,h.score,min_eq_left (min_le_right _ _)] at e
    rwa [h.score]
  · have e := bound s le_rfl (by omega)
    have eq : physicalScore p a E c s s = 0 := by
      rw [h.score,arcIndices,Ioc_eq_empty_of_le (by omega)]
      simp
    have := prefix_anti (exits P (!c)) t (show p+v ≤ p+s by omega)
    omega

/-- The actual grid partition satisfies all the cyclic upper bounds. -/
theorem tests_of_support (hs : S ∈ supports p a b) (sub : P ⊆ S) :
    Tests a P (gridBlocks a S) :=
  ((reads_support hs).iff_tests (grid_count hs)).mp (intervalBounds_of_support hs sub)

/-- A support extending P guarantees a nonempty system of feasible
bases. Its block transversals supply witnesses. -/
theorem grid_system (hs : S ∈ supports p a b) (sub : P ⊆ S) :
    IntervalSystem (range (p+1)) (a+1) (Caps p (a+1) (gridCounts P)) := by
  refine ⟨?_,caps_cyclic _ _ _,(grid_prefix P).uncross _ _⟩
  obtain ⟨U,u,_⟩ := exists_transversal (gridBlocks a S) (Subset.refl (range (p+1)))
  refine ⟨U,u.1,u.card.trans (grid_count hs),fun I r hi => ?_⟩
  have := u.le I
  have := tests_of_support hs sub I r hi
  omega

/-- The rank supplied to S1 is the maximum intersection with a
feasible (a+1)-set of the extended circle. -/
noncomputable def gridRank (a : ℕ) (P : Finset (LSite p)) :=
  capRank (range (p+1)) (a+1) (Caps p (a+1) (gridCounts P))

/-- Every extendible prescription in either rank convention gives
a combinatorial positroid of the required rank. -/
theorem grid_positroid (hs : S ∈ supports p a b) (sub : P ⊆ S) :
    Positroid (range (p+1)) (a+1) (gridRank a P) :=
  (grid_system hs sub).positroid

end SymFun.HookRibbon.Circle
