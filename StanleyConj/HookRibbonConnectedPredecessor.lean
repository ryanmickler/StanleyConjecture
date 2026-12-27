import StanleyConj.HookRibbonConnectedDouble

/-!
# From a noncrossing partition to its doubled matching

The inverse in GPT Astra 6.3, *Interval bounds and changes of matching
in the hook degeneration*, unpublished `bdd_circular_intervals.md` at
`52e4bc7`, §6, Proposition 7, with the cut before X₀ as in
`residual_tour.md` at `2253b1a`, §2, Lemma 2. This deals only with the
matching. Realizing a prescribed matching by grid words is a separate
problem.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A : Finset ℕ} {x y f : ℕ → ℕ} {i j : ℕ}

/-- A block member has a cyclic predecessor, given by the greatest
earlier member when there is one and the maximum otherwise. -/
theorem exists_predecessor (x : ℕ → ℕ) (hi : i ∈ A) :
    ∃ j, Predecessor A x i j := by
  by_cases ex : ∃ k ∈ A, x i = x k ∧ k < i
  · obtain ⟨k,hk,e,l⟩ := ex
    obtain ⟨j,hj,hmax⟩ := exists_max_image (A.filter fun u => x i = x u ∧ u < i)
      id ⟨k,mem_filter.mpr ⟨hk,e,l⟩⟩
    obtain ⟨a,b,c⟩ := mem_filter.mp hj
    exact ⟨j,a,b,fun u hu eq =>
      ⟨fun _ lt => hmax _ (mem_filter.mpr ⟨hu,eq,lt⟩),fun h => (c.not_ge h).elim⟩⟩
  · obtain ⟨j,hj,hmax⟩ := exists_max_image (A.filter fun u => x i = x u)
      id ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    obtain ⟨a,b⟩ := mem_filter.mp hj
    have le (u : ℕ) (hu : u ∈ A) (e : x i = x u) : i ≤ u :=
      le_of_not_gt fun lt => ex ⟨u,hu,e,lt⟩
    exact ⟨j,a,b,fun u hu eq =>
      ⟨fun lt => ((le j a b).not_gt lt).elim,
       fun _ => ⟨le u hu eq,hmax _ (mem_filter.mpr ⟨hu,eq⟩)⟩⟩⟩

/-- The local Y index of Xᵢ in the doubling of a partition, extended
by the identity outside the ground set. -/
noncomputable def previous (A : Finset ℕ) (x : ℕ → ℕ) (i : ℕ) :=
  if h : i ∈ A then Classical.choose (exists_predecessor x h) else i

/-- The preceding point read by `previous` satisfies the predecessor test. -/
theorem previous_spec (x : ℕ → ℕ) (hi : i ∈ A) :
    Predecessor A x i (previous A x i) := by
  rw [previous,dite_eq_left hi]
  exact Classical.choose_spec (exists_predecessor x hi)

/-- A predecessor cannot serve two distinct successive points. -/
theorem previous_inj (A : Finset ℕ) (x : ℕ → ℕ) : Set.InjOn (previous A x) A := by
  intro i hi j hj eq
  have h := previous_spec x hi
  have g := previous_spec x hj
  have e := h.2.1.trans ((congrArg x eq).trans g.2.1.symm)
  obtain ⟨a,b⟩ := h.2.2 j hj e
  obtain ⟨c,d⟩ := g.2.2 i hi e.symm
  omega

/-- Doubling a noncrossing partition gives a noncrossing matching.
For another block use noncrossing of the partition. Within the same
block use the defining gap of two consecutive points. -/
theorem NC.double (hx : NC A x) : Double A (previous A x) := by
  refine ⟨fun _ hi => (previous_spec x hi).1,previous_inj _ _,?_⟩
  intro i u hi hu
  have h := previous_spec x hi
  have g := previous_spec x hu
  by_cases e : x i = x u
  · obtain ⟨a,b⟩ := h.2.2 u hu e
    obtain ⟨c,d⟩ := h.2.2 _ g.1 (e.trans g.2.1)
    omega
  have gaps (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (ab : x a = x b) (ne : x a ≠ x u) :
      a < u ∧ u < b ↔ a < previous A x u ∧ previous A x u < b :=
    ⟨hx.inside ha hb hu g.1 ab g.2.1 ne,
     hx.inside ha hb g.1 hu ab g.2.1.symm (fun he => ne (he.trans g.2.1.symm))⟩
  have ne := fun he => e (h.2.1.trans he)
  refine ⟨fun _ => gaps _ _ h.1 hi h.2.1.symm ne,fun _ => ?_⟩
  have gap := gaps _ _ hi h.1 h.2.1 e
  have a : i ≠ u := fun he => e (congrArg x he)
  have b : previous A x i ≠ u := fun he => ne (congrArg x he)
  have c : i ≠ previous A x u := fun he => e ((congrArg x he).trans g.2.1.symm)
  have d := (previous_inj A x).ne hi hu a
  omega

/-- On any finite block an invariant of the predecessor map is
constant. A least counterexample must have an earlier counterexample. -/
theorem invariant_previous (h : ∀ i ∈ A, Predecessor A x i (f i))
    (P : ℕ → Prop) (step : ∀ i ∈ A, P i ↔ P (f i)) : Invariant A x P := by
  classical
  intro i j hi hj ij
  let B := A.filter fun k => x i = x k
  obtain ⟨k,hk,least⟩ := exists_min_image B id ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨ka,ik⟩ := mem_filter.mp hk
  have all (u : ℕ) (hu : u ∈ B) : P u ↔ P k := by
    by_contra bad
    obtain ⟨v,hv,first⟩ := exists_min_image (B.filter fun t => ¬(P t ↔ P k))
      id ⟨u,mem_filter.mpr ⟨hu,bad⟩⟩
    obtain ⟨vb,diff⟩ := mem_filter.mp hv
    obtain ⟨va,iv⟩ := mem_filter.mp vb
    have pred := h v va
    have next : f v ∈ B := mem_filter.mpr ⟨pred.1,iv.trans pred.2.1⟩
    have le : v ≤ f v := first _ (mem_filter.mpr ⟨next,fun e => diff ((step v va).trans e)⟩)
    have vk := ((pred.2.2 k ka (iv.symm.trans ik)).2 le).1
    have eq : v = k := le_antisymm vk (least _ vb)
    exact diff (by rw [eq])
  exact (all i (mem_filter.mpr ⟨hi,rfl⟩)).trans (all j (mem_filter.mpr ⟨hj,ij⟩)).symm

/-- The predecessor equations by themselves recover exactly the
original equivalence relation, without requiring planarity. -/
theorem same_of_predecessor (h : ∀ i ∈ A, Predecessor A x i (f i)) :
    Same A (blockName A f) x := by
  intro i j hi hj
  rw [blockName_eq]
  constructor
  · intro e
    exact (e (fun u => x i = x u) (fun u hu => by rw [(h u hu).2.1])).mp rfl
  · exact fun eq P hp => invariant_previous h P hp hi hj eq

/-- **Inverse circle correspondence.** A doubled matching is the
cyclic predecessor map of a partition exactly when their blocks agree.
Outside A neither function is constrained. -/
theorem Double.same_iff (h : Double A f) :
    Same A (blockName A f) x ↔ ∀ i ∈ A, f i = previous A x i := by
  refine ⟨fun e i hi => (h.pred hi).unique (previous_spec x hi) hi e,fun e => ?_⟩
  apply same_of_predecessor
  intro i hi
  rw [e i hi]
  exact previous_spec x hi

/-- Doubling and reading back the blocks gives the original partition. -/
theorem previous_same (A : Finset ℕ) (x : ℕ → ℕ) : Same A (blockName A (previous A x)) x :=
  same_of_predecessor fun _ hi => previous_spec x hi

end SymFun.HookRibbon.Circle
