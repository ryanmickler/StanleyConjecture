import StanleyConj.HookRibbonConnectedFibre

/-!
# The singleton step of Theorem S1

In §2 of the unpublished `shelling.md` at `787214f`, deletion maps
complementary partitions onto the smaller family and a line in the smaller
family has adjacent lifts. Deletion need not be injective. We join any two
representatives over one partition inside its fibre.
-/

namespace SymFun.HookRibbon.Circle

open Finset Relation

variable {A : Finset ℕ} {x y t : ℕ → ℕ} {k : ℕ} {R : Finset ℕ → ℕ}

/-- Each step on the remaining points admits a lift by attaching 0 to
the blocks of a common point. Changes of names lift by Lemma D1, and
genuine line steps by Lemma D2. -/
theorem Step.lift (h : Step A k R t x y) (ha : 0 ∉ A) (hne : A.Nonempty)
    (ht : t 0 ∉ A.image t) (hr : Positroid (insert 0 A) k R) (hp : 0 < R {0}) :
    ∃ j ∈ A, Step (insert 0 A) k R t (attach x j) (attach y j) := by
  rcases h with ⟨hx,hy,h | ⟨U,h⟩⟩
  · obtain ⟨j,hj,hf⟩ := (deletion_iff hr hp ha hne).mp hx.1
    have hv := hx.attach_vertex ha ht hj hf
    exact ⟨j,hj,hv,hv.rename (h.attach_same hj),.inl (h.attach_same hj)⟩
  · obtain ⟨j,hj,hf,hg,hl⟩ := line_lift hr hp ha hx.1 hy.1 h
    exact ⟨j,hj,hx.attach_vertex ha ht hj hf,hy.attach_vertex ha ht hj hg,.inr ⟨_,hl⟩⟩

/-- Lift a path with arbitrary specified endpoint lifts. On each intermediate
partition the fibre step joins the two choices of insertion. -/
theorem lift_leaf_path (ha : 0 ∉ A) (hne : A.Nonempty) (ht : t 0 ∉ A.image t)
    (hr : Positroid (insert 0 A) k R) (hp : 0 < R {0})
    (hx : Vertex (insert 0 A) k R t x) (hy : Vertex (insert 0 A) k R t y)
    (path : ReflTransGen (Step A k R t) x y) :
    ReflTransGen (Step (insert 0 A) k R t) x y := by
  have lift : ∀ z, ReflTransGen (Step A k R t) x z →
      ∀ w, Vertex (insert 0 A) k R t w → (∀ i ∈ A, z i = w i) →
        ReflTransGen (Step (insert 0 A) k R t) x w := by
    intro z h
    induction h with
    | refl =>
      intro w hw e
      exact .single (fibre_step ha hne ht hx hw e)
    | tail _ s ih =>
      intro w hw e
      obtain ⟨j,_,h⟩ := s.lift ha hne ht hr hp
      have prev := ih _ h.1 (fun _ hi => (attach_old ha hi).symm)
      exact (prev.tail h).tail (fibre_step ha hne ht h.2.1 hw
        (fun i hi => (attach_old ha hi).trans (e i hi)))
  exact lift _ path y hy fun _ _ => rfl

/-- On at most one point, every two partitions agree. -/
theorem s1_small (h : A.card ≤ 1) : S1 A k R t := by
  intro x y hx hy
  refine .single ⟨hx,hy,.inl ?_⟩
  intro i j hi hj
  simp only [card_le_one.mp h i hi j hj]

/-- **Theorem S1, singleton induction step.** Starting at a singleton
of the opposite partition, connectivity reduces to the smaller ground set
with the same rank. Having a vertex guarantees that the deletion does
not lower rank. No hypothesis of uniqueness of the lifts is needed. -/
theorem s1_singleton (hr : Positroid (insert 0 A) k R) (ha : 0 ∉ A)
    (ht : t 0 ∉ A.image t) (ih : Positroid A k R → S1 A k R t) :
    S1 (insert 0 A) k R t := by
  intro x y hx hy
  by_cases hne : A.Nonempty
  · have hp : 0 < R {0} := Nat.pos_of_ne_zero fun he => no_family_of_loop he hx.1
    have dx := hx.delete ha hne ht
    have dy := hy.delete ha hne ht
    have hk : R A = k := by
      have := dx.1.2.2 A (Subset.refl _)
      rw [dx.1.2.1] at this
      exact le_antisymm ((hr.mono (subset_insert _ _)).trans hr.full.le) this
    exact lift_leaf_path ha hne ht hr hp hx hy (ih (hr.restrict (subset_insert _ _) hk) dx dy)
  · exact s1_small (by simp [not_nonempty_iff_eq_empty.mp hne]) hx hy

end SymFun.HookRibbon.Circle
