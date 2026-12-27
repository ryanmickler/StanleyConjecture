import StanleyConj.HookRibbonConnectedTree
import StanleyConj.HookRibbonConnectedDouble
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A cut argument for complementary partitions

This replaces the thickening argument in GPT Astra 6.3, *Interval bounds
and changes of matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §6, Proposition 8. If a union
of alternating circuits colours the X and Y halves of an edge
differently, every incident block has at least two such edges. This is
impossible in the incidence tree. We only need block counts.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B : Finset ℕ} {x t f : ℕ → ℕ} {P Q : ℕ → Prop} {i : ℕ}

/-- Complementarity as in the circle model of `shelling.md` at
`787214f`, §2. The incidence graph is connected and has one more vertex
than edges. -/
def Complementary (A : Finset ℕ) (t x : ℕ → ℕ) : Prop :=
  count x A + count t A = A.card + 1 ∧ Joined A t x

/-- Every nonempty set of edges of the incidence tree meets strictly
more vertices than its size. Grow a hypothetical counterexample until
it is invariant under both partitions. -/
theorem Complementary.forest (h : Complementary A t x) (sub : B ⊆ A) (ne : B.Nonempty) :
    B.card < count x B + count t B := by
  by_contra! bad
  let good := A.powerset.filter fun C => count x C + count t C ≤ C.card
  have start : B ∈ good := mem_filter.mpr ⟨mem_powerset.mpr sub,bad⟩
  obtain ⟨C,hc,hm⟩ := exists_max_image good card ⟨_,start⟩
  obtain ⟨hs,le⟩ := mem_filter.mp hc
  have ca := mem_powerset.mp hs
  have inv (u v : ℕ → ℕ) (eq : ∀ D, count u D + count v D = count x D + count t D) :
      Invariant A u (fun i => i ∈ C) := by
    have dir (i j : ℕ) (hj : j ∈ A) (e : u i = u j) (hi : i ∈ C) : j ∈ C := by
      by_contra hn
      have grow : insert j C ∈ good := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj ca),?_⟩
        rw [← eq] at le ⊢
        unfold count at *
        rw [image_insert,image_insert,insert_eq_of_mem (mem_image.mpr ⟨i,hi,e⟩),
          card_insert_of_notMem hn]
        have := card_insert_le (v j) (C.image v)
        omega
      have hh := hm _ grow
      rw [card_insert_of_notMem hn] at hh
      omega
    exact fun i j hi hj e => ⟨dir i j hj e,dir j i hi e.symm⟩
  obtain ⟨i,hi⟩ := card_pos.mp ((card_pos.mpr ne).trans_le (hm _ start))
  have all := h.2 _ (inv t x (fun _ => add_comm _ _)) (inv x t (fun _ => rfl))
  have e := Subset.antisymm ca (show A ⊆ C from fun j hj => (all i (ca hi) j hj).mp hi)
  rw [e,h.1] at le
  omega

/-- In a set of edges with no vertex of degree one on the x side,
the number of x blocks is at most half the number of edges. -/
theorem twice_count_le (h : ∀ i ∈ B, ∃ j ∈ B, i ≠ j ∧ x i = x j) :
    2 * count x B ≤ B.card := by
  have e : (∑ c ∈ B.image x, (B.filter fun i => x i = c).card) = B.card := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ hi => mem_image_of_mem x hi)]
  rw [← e]
  unfold count
  rw [show 2 * (B.image x).card = ∑ _c ∈ B.image x, (2 : ℕ) by simp [Nat.mul_comm]]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨j,hj,ne,eq⟩ := h i hi
  exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,j,mem_filter.mpr ⟨hj,eq.symm⟩,ne⟩

/-- A change of colour at a point forces another change in the same
block. This condition is symmetric in the two colours. -/
def Changes (A : Finset ℕ) (x : ℕ → ℕ) (P Q : ℕ → Prop) : Prop :=
  ∀ i ∈ A, ¬(P i ↔ Q i) → ∃ j ∈ A, i ≠ j ∧ x i = x j ∧ ¬(P j ↔ Q j)

/-- Complementarity rules out any nonempty set of changes which
has no isolated change on either side. -/
theorem Complementary.agree (h : Complementary A t x)
    (hx : Changes A x P Q) (ht : Changes A t Q P) : ∀ i ∈ A, P i ↔ Q i := by
  classical
  intro i hi
  by_contra ne
  let B := A.filter fun j => ¬(P j ↔ Q j)
  have bd := h.forest (B := B) (filter_subset _ _) (show B.Nonempty from ⟨i,mem_filter.mpr ⟨hi,ne⟩⟩)
  have bx : 2 * count x B ≤ B.card := by
    apply twice_count_le
    intro u hu
    obtain ⟨ha,hn⟩ := mem_filter.mp hu
    obtain ⟨j,hj,d,e,w⟩ := hx u ha hn
    exact ⟨j,mem_filter.mpr ⟨hj,w⟩,d,e⟩
  have bt : 2 * count t B ≤ B.card := by
    apply twice_count_le
    intro u hu
    obtain ⟨ha,hn⟩ := mem_filter.mp hu
    obtain ⟨j,hj,d,e,w⟩ := ht u ha (fun e => hn e.symm)
    exact ⟨j,mem_filter.mpr ⟨hj,fun e => w e.symm⟩,d,e⟩
  omega

/-- If a doubled matching preserves colour from X to Y, a point
coloured only on X forces one coloured only on Y in the same block. -/
theorem Double.opposite (h : Double A f) (col : ∀ i ∈ A, P i ↔ Q (f i))
    (hi : i ∈ A) (hp : P i) (hq : ¬ Q i) :
    ∃ j ∈ A, blockName A f i = blockName A f j ∧ ¬P j ∧ Q j := by
  classical
  by_contra! bad
  let B := A.filter fun j => blockName A f i = blockName A f j ∧ P j
  have ib : i ∈ B := mem_filter.mpr ⟨hi,rfl,hp⟩
  have maps : Set.MapsTo f B B := by
    intro j hj
    obtain ⟨ha,e,pj⟩ := mem_filter.mp hj
    have eq := e.trans (blockName_pair ha)
    exact mem_filter.mpr ⟨h.maps ha,eq,Classical.byContradiction
      (fun n => bad _ (h.maps ha) eq n ((col _ ha).mp pj))⟩
  obtain ⟨j,hj,eq⟩ := surjOn_of_injOn_of_card_le f maps
    (fun _ ha _ hb => h.inj (mem_filter.mp ha).1 (mem_filter.mp hb).1) le_rfl ib
  obtain ⟨ha,_,pj⟩ := mem_filter.mp hj
  exact hq (eq ▸ (col _ ha).mp pj)

/-- Colour preserved by a doubled matching has no isolated change on a block. -/
theorem Double.changes (h : Double A f) (col : ∀ i ∈ A, P i ↔ Q (f i)) :
    Changes A (blockName A f) P Q := by
  intro i hi ne
  by_cases pi : P i
  · obtain ⟨j,hj,e,np,q⟩ := h.opposite col hi pi (fun q => ne (iff_of_true pi q))
    exact ⟨j,hj,fun r => np (r ▸ pi),e,fun r => np (r.mpr q)⟩
  · have qi : Q i := Classical.byContradiction fun n => ne (iff_of_false pi n)
    obtain ⟨j,hj,e,np,q⟩ := h.opposite (P := fun i => ¬P i) (Q := fun i => ¬Q i)
      (fun u hu => not_congr (col u hu)) hi pi (not_not.mpr qi)
    exact ⟨j,hj,fun r => np (r ▸ pi),e,fun r => np (fun p => q (r.mp p))⟩

end SymFun.HookRibbon.Circle
