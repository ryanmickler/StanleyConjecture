import StanleyConj.HookRibbonExchangeFirst
import StanleyConj.HookRibbonExchangeBasis

/-!
# The shortest dependent interval before the basis exchange

Sections 4 and 5 of *A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`. The tail K is the interval from i to the
last point of the chosen dependence. No representability or positroid
hypothesis is used here.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A D I K : Finset ℕ} {R : Finset ℕ → ℕ} {j i : ℕ}

/-- The interval starting at j is shortest among dependent cyclic
intervals, and K is its independent tail starting at i. We record
the pair and deletion ranks used for the rank drops of §5. -/
structure ShortDependence (A : Finset ℕ) (R : Finset ℕ → ℕ) (j i : ℕ) (K : Finset ℕ) : Prop where
  /-- The first two points occur consecutively on the original circle. -/
  step : Consecutive A j i
  /-- K is a cyclic interval. -/
  cyclic : Cyclic A K
  /-- The tail starts with i. -/
  first : i ∈ K
  /-- Its predecessor is outside the tail. -/
  out : j ∉ K
  /-- Adjoining j gives the chosen cyclic interval. -/
  whole : Cyclic A (insert j K)
  /-- The tail is independent. -/
  indep : R K = K.card
  /-- The tail spans its predecessor. -/
  span : R (insert j K) = K.card
  /-- Every shorter cyclic interval is independent. -/
  shorter : ∀ I, Cyclic A I → I.card ≤ K.card → R I = I.card
  /-- The first two columns have rank two. -/
  pair_rank : R {j,i} = 2
  /-- Removing the second column does not lower the total rank. -/
  erase_rank : R (A.erase i) = R A

/-- Every cyclic interval containing only the second endpoint of
the directed edge is comparable with K. -/
theorem ShortDependence.nested (h : ShortDependence A R j i K)
    (c : Cyclic A I) (hi : i ∈ I) (hj : j ∉ I) : I ⊆ K ∨ K ⊆ I :=
  h.step.nested c h.cyclic hi hj h.first h.out

/-- The rank dichotomy of §5. An interval containing i but missing j
is independent or already spans j. -/
theorem ShortDependence.independent_or_spans (h : ShortDependence A R j i K) (r : Rank R)
    (c : Cyclic A I) (hi : i ∈ I) (hj : j ∉ I) :
    R I = I.card ∨ R (insert j I) = R I := by
  rcases h.nested c hi hj with sub | sub
  · exact .inl (h.shorter I c (card_le_card sub))
  exact .inr (r.span_mono sub (h.span.trans h.indep.symm))

/-- The shortest dependent interval has at least three points. -/
theorem ShortDependence.two_le (h : ShortDependence A R j i K) (r : Rank R) :
    2 ≤ K.card := by
  have le := r.mono (insert_subset_insert j (singleton_subset_iff.mpr h.first))
  rwa [h.pair_rank,h.span] at le

/-- **Shortest dependence for a general matroid rank.** Assume A is
nonempty with no loops, coloops or consecutive parallel points.
Minimize the cardinality of a dependent cyclic interval. Deleting
its first point leaves an independent interval which spans that point. -/
theorem Rank.exists_short_dependence (r : Rank R) (unit : UnitRank R) (zero : R ∅ = 0)
    (ha : A.Nonempty) (loopless : ∀ x ∈ A, 0 < R {x})
    (noColoop : ∀ x ∈ A, R (A.erase x) = R A)
    (pairs : ∀ ⦃j i⦄, Consecutive A j i → R {j,i} = 2) :
    ∃ j i K, ShortDependence A R j i K := by
  classical
  let bad := A.powerset.filter fun I => Cyclic A I ∧ R I < I.card
  have dep : R A < A.card := by
    obtain ⟨x,hx⟩ := ha
    have := unit.le_card zero (A.erase x)
    have := noColoop x hx
    have := card_erase_add_one hx
    omega
  have all : Cyclic A A := ⟨Subset.refl _,.inl ⟨Subset.refl _,fun _ _ _ _ _ h _ _ => h⟩⟩
  obtain ⟨D,hd,minimal⟩ := exists_min_image bad card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),all,dep⟩⟩
  obtain ⟨_,c,lt⟩ := mem_filter.mp hd
  have two : 1 < D.card := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < D.card)
    have := loopless x (c.1 hx)
    have := r.mono (singleton_subset_iff.mpr hx)
    omega
  obtain ⟨j,i,step,dj,di,tail⟩ := c.first_two two
  have size := card_erase_add_one dj
  have shorter (I : Finset ℕ) (ci : Cyclic A I) (le : I.card ≤ (D.erase j).card) :
      R I = I.card := by
    refine le_antisymm (unit.le_card zero I) (le_of_not_gt fun low => ?_)
    have := minimal I (mem_filter.mpr ⟨mem_powerset.mpr ci.1,ci,low⟩)
    omega
  have ind := shorter _ tail le_rfl
  have := r.mono (erase_subset j D)
  refine ⟨j,i,D.erase j,step,tail,di,notMem_erase _ _,?_,ind,?_,shorter,pairs step,
    noColoop _ step.right⟩
  · rwa [insert_erase dj]
  rw [insert_erase dj]
  omega

end SymFun.HookRibbon.Circle
