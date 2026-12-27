import StanleyConj.HookRibbonConnectedLeaf

/-!
# Reading blocks from a doubled circle

GPT Astra 6.3, *Interval bounds and changes of matching in the hook degeneration*,
unpublished `bdd_circular_intervals.md` at `52e4bc7`, §6, Proposition 7, and *A
Boolean interval partition of the residual circular complex*, `residual_tour.md`
at `2253b1a`, §2, Lemma 2. A pair Xᵢ Yⱼ reads **backwards** around a block, so j
is the cyclic predecessor of i. We name components by their least points. The
intervals cut out by a chord are invariant under the other pairs.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A : Finset ℕ} {f x y : ℕ → ℕ} {i j k : ℕ}

/-- Two indices cannot be distinguished by a predicate constant along
each pair of the matching on A. -/
def OrbitEq (A : Finset ℕ) (f : ℕ → ℕ) (i j : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ u ∈ A, P u ↔ P (f u)) → (P i ↔ P j)

/-- The least point of the orbit. Points outside A do not need names
when the function maps A to itself. -/
noncomputable def blockName (A : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ j, OrbitEq A f i j from ⟨i, fun _ _ => Iff.rfl⟩)

/-- Block names are equal exactly on a component of the matching. -/
theorem blockName_eq : blockName A f i = blockName A f j ↔ OrbitEq A f i j := by
  classical
  have ex (u) : ∃ v, OrbitEq A f u v := ⟨u, fun _ _ => Iff.rfl⟩
  have spec (u) : OrbitEq A f u (blockName A f u) := Nat.find_spec (ex u)
  constructor
  · intro h P hp
    exact (spec i P hp).trans (h.symm ▸ (spec j P hp).symm : P (blockName A f i) ↔ P j)
  · intro h
    exact le_antisymm
      (Nat.find_min' (ex i) (fun P hp => (h P hp).trans (spec j P hp)))
      (Nat.find_min' (ex j) (fun P hp => (h P hp).symm.trans (spec i P hp)))

/-- The two ends of a doubled pair belong to the same block. -/
theorem blockName_pair (hi : i ∈ A) : blockName A f i = blockName A f (f i) :=
  blockName_eq.mpr fun _ h => h i hi

/-- Xᵢ is matched to the Y of the preceding member of its block.
At a minimum the predecessor is the maximum, including singletons. -/
def Predecessor (A : Finset ℕ) (x : ℕ → ℕ) (i j : ℕ) : Prop :=
  j ∈ A ∧ x i = x j ∧
    ∀ k ∈ A, x i = x k →
      ((j < i → k < i → k ≤ j) ∧ (i ≤ j → i ≤ k ∧ k ≤ j))

/-- The predecessor is unique even when the block names are changed. -/
theorem Predecessor.unique {u : ℕ} (h : Predecessor A x i j)
    (g : Predecessor A y i u) (hi : i ∈ A) (e : Same A x y) : j = u := by
  obtain ⟨a,b⟩ := h.2.2 u g.1 ((e hi g.1).mpr g.2.1)
  obtain ⟨c,d⟩ := g.2.2 j h.1 ((e hi h.1).mp h.2.1)
  omega

/-- Noncrossing of the pairs Xᵢ Y_{f i} in doubled order. The indices
refer to points of the circle, with X before Y at each point. -/
structure Double (A : Finset ℕ) (f : ℕ → ℕ) : Prop where
  /-- Every mate belongs to the ground set. -/
  maps : ∀ ⦃i⦄, i ∈ A → f i ∈ A
  /-- Different X endpoints have different Y mates. -/
  inj : Set.InjOn f A
  /-- A descending pair separates the open gap. An ascending pair
  separates the closed span. -/
  cut : ∀ ⦃i u⦄, i ∈ A → u ∈ A →
    (f i < i → (f i < u ∧ u < i ↔ f i < f u ∧ f u < i)) ∧
    (i ≤ f i → (i ≤ u ∧ u ≤ f i ↔ i ≤ f u ∧ f u ≤ f i))

/-- Every pair reads off the cyclic predecessor. In particular, the
orbit partition determines the entire matching on A. -/
theorem Double.pred (h : Double A f) (hi : i ∈ A) :
    Predecessor A (blockName A f) i (f i) := by
  refine ⟨h.maps hi,blockName_pair hi,?_⟩
  intro k _ eq
  have same := blockName_eq.mp eq
  constructor
  · intro lt l
    have e := same (fun u => f i < u ∧ u < i) (fun _ hu => (h.cut hi hu).1 lt)
    exact le_of_not_gt fun bad => (e.mpr ⟨bad,l⟩).2.false
  · intro le
    exact (same (fun u => i ≤ u ∧ u ≤ f i) (fun _ hu => (h.cut hi hu).2 le)).mp ⟨le_rfl,le⟩

/-- A noncrossing doubled matching gives a noncrossing partition.
For a purported alternation, the first block has a consecutive edge
straddling the second point. Its gap cannot also contain the fourth. -/
theorem Double.nc (h : Double A f) : NC A (blockName A f) := by
  intro i j k l hi hj hk hl ij jk kl ik jl
  by_contra ne
  let B := A.filter fun u => j < u ∧ blockName A f i = blockName A f u
  obtain ⟨u,hu,least⟩ := exists_min_image B id ⟨k,mem_filter.mpr ⟨hk,jk,ik⟩⟩
  obtain ⟨ha,ju,iu⟩ := mem_filter.mp hu
  have uk : u ≤ k := least k (mem_filter.mpr ⟨hk,jk,ik⟩)
  have pred := h.pred ha
  have lt : f u < u := lt_of_not_ge fun le =>
    (show i < u by omega).not_ge ((pred.2.2 i hi iu.symm).2 le).1
  have e := iu.trans pred.2.1
  have fj : f u < j := by
    rcases lt_trichotomy (f u) j with a|a|a
    · exact a
    · exact (ne (a ▸ e)).elim
    · exact (lt.not_ge (least _ (mem_filter.mpr ⟨pred.1,a,e⟩))).elim
  have gap := blockName_eq.mp jl (fun t => f u < t ∧ t < u) (fun _ ht => (h.cut ha ht).1 lt)
  have := (gap.mp ⟨fj,ju⟩).2
  omega

end SymFun.HookRibbon.Circle
