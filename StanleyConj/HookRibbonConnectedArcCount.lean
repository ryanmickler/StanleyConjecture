import StanleyConj.HookRibbonConnectedCapUnion
import StanleyConj.HookRibbonConnectedPredecessor

/-!
# Two arc counts from cyclic predecessors

Proposition 7, equation (9), of GPT Astra 6.3,
*Interval bounds and changes of matching in the hook degeneration*,
unpublished `bdd_circular_intervals.md` at `52e4bc7`, §6.
The formulas allow a singleton at 0 as required by
`residual_tour.md` at `2253b1a`, §4,
Lemma 5. The identities themselves need no noncrossing assumption.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {p s v i j : ℕ} {x f : ℕ → ℕ}

/-- X indices of the physical arcs internal to (s,v]. An A arc starts
at X and a B arc ends there. -/
def arcIndices (f : ℕ → ℕ) (c : Bool) (s v : ℕ) :=
  (Ioc s v).filter fun i => if c then s < f i ∧ f i < i else i ≤ f i ∧ f i ≤ v

/-- At the X end of an internal B arc there is an earlier member of
the same block in the interval, and conversely. -/
theorem internal_B_iff (pred : Predecessor (range (p+1)) x i (f i)) (hi : i ∈ Ioc s v)
    (m : i ∈ range (p+1)) :
    (s < f i ∧ f i < i) ↔ ∃ j ∈ Ioc s v, x i = x j ∧ j < i := by
  have h := mem_Ioc.mp hi
  constructor
  · exact fun e => ⟨_,mem_Ioc.mpr ⟨e.1,by omega⟩,pred.2.1,e.2⟩
  rintro ⟨j,hj,eq,lt⟩
  have le := (mem_Ioc.mp hj).1
  have bd := mem_range.mp m
  by_cases l : i ≤ f i
  · exact (lt.not_ge ((pred.2.2 _ (mem_range.mpr (by omega)) eq).2 l).1).elim
  have := (pred.2.2 j (mem_range.mpr (by omega)) eq).1 (by omega) lt
  omega

/-- **B count in (9).** A physical interval contains one more point
than internal B arcs for each block that meets it. -/
theorem count_B (pred : ∀ i ∈ range (p+1), Predecessor (range (p+1)) x i (f i))
    (hv : v ≤ p) :
    (arcIndices f true s v).card + count x (Ioc s v) = v-s := by
  let I := Ioc s v
  let first := I.filter fun i => ¬(s < f i ∧ f i < i)
  have sub := (physical_gap (s := s) hv).1
  have least (i : ℕ) (hi : i ∈ first) (j : ℕ) (hj : j ∈ I) (e : x i = x j) : i ≤ j := by
    obtain ⟨m,n⟩ := mem_filter.mp hi
    exact le_of_not_gt fun l => n ((internal_B_iff (pred _ (sub m)) m (sub m)).mpr ⟨j,hj,e,l⟩)
  have eq : first.image x = I.image x := by
    refine Subset.antisymm (image_mono x (filter_subset _ _)) ?_
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,le⟩ := exists_min_image (I.filter fun u => x u = x j) id
      ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    obtain ⟨m,e⟩ := mem_filter.mp hi
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨m,fun bad => ?_⟩,e⟩
    obtain ⟨k,hk,ik,lt⟩ := (internal_B_iff (pred _ (sub m)) m (sub m)).mp bad
    exact lt.not_ge (le k (mem_filter.mpr ⟨hk,ik.symm.trans e⟩))
  have inj : Set.InjOn x first := fun i hi j hj e =>
    le_antisymm (least _ hi _ (mem_filter.mp hj).1 e) (least _ hj _ (mem_filter.mp hi).1 e.symm)
  have ce : count x I = first.card := by rw [count,← eq,card_image_of_injOn inj]
  have tot := card_filter_add_card_filter_not (s := I) (fun i => s < f i ∧ f i < i)
  change (arcIndices f true s v).card + count x I = _
  rw [ce,← Nat.card_Ioc]
  exact tot

/-- **A count in (9).** The X indices of the internal A arcs are
the least points of blocks missing the complement of the interval. -/
theorem count_A (pred : ∀ i ∈ range (p+1), Predecessor (range (p+1)) x i (f i))
    (hv : v ≤ p) :
    (arcIndices f false s v).card + count x (range (p+1) \ Ioc s v) =
      count x (range (p+1)) := by
  let A := range (p+1)
  let I := Ioc s v
  let D := arcIndices f false s v
  have sub := (physical_gap (s := s) hv).1
  have span (i : ℕ) (hi : i ∈ D) (j : ℕ) (hj : j ∈ A) (e : x i = x j) :
      i ≤ j ∧ j ∈ I := by
    have m : i ∈ I ∧ i ≤ f i ∧ f i ≤ v := mem_filter.mp hi
    have := (mem_Ioc.mp m.1).1
    have := ((pred _ (sub m.1)).2.2 j hj e).2 m.2.1
    exact ⟨by omega,mem_Ioc.mpr (by omega)⟩
  have da : D ⊆ A := (filter_subset _ _).trans sub
  have inj : Set.InjOn x D := fun i hi j hj e =>
    le_antisymm (span i hi _ (da hj) e).1 (span j hj _ (da hi) e.symm).1
  have eq : D.image x = A.image x \ (A \ I).image x := by
    ext z
    constructor
    · intro m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ (da hi),fun h => ?_⟩
      obtain ⟨j,hj,e⟩ := mem_image.mp h
      exact (mem_sdiff.mp hj).2 (span _ hi _ (mem_sdiff.mp hj).1 e.symm).2
    · intro m
      obtain ⟨hz,miss⟩ := mem_sdiff.mp m
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have inside (u : ℕ) (hu : u ∈ A) (e : x u = x j) : u ∈ I :=
        Classical.byContradiction fun n => miss (mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu,n⟩,e⟩)
      obtain ⟨i,hi,le⟩ := exists_min_image (A.filter fun u => x u = x j) id
        ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
      obtain ⟨a,e⟩ := mem_filter.mp hi
      have g := pred i a
      have b := g.2.1.symm.trans e
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨inside _ a e,show i ≤ f i ∧ f i ≤ v from
        ⟨le _ (mem_filter.mpr ⟨g.1,b⟩),(mem_Ioc.mp (inside _ g.1 b)).2⟩⟩,e⟩
  change D.card + ((A \ I).image x).card = (A.image x).card
  rw [← card_image_of_injOn inj,eq,card_sdiff_add_card_eq_card (image_mono x sdiff_subset)]

/-- The full physical interval contains exactly the nonzero minima
of the blocks, one for each block except the block of zero. -/
theorem count_starts (pred : ∀ i ∈ range (p+1), Predecessor (range (p+1)) x i (f i)) :
    (arcIndices f false 0 p).card + 1 = count x (range (p+1)) := by
  have e : range (p+1) \ Ioc 0 p = {0} := by ext i; simp; omega
  simpa [e,count] using count_A (s := 0) pred le_rfl

end SymFun.HookRibbon.Circle
