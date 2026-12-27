import StanleyConj.HookRibbonLargeLinkCharge

/-!
# Point weights and projected exterior planarity

In §6 of GPT Astra 6.3, *Integral mixed differences for every hook by
a shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`
(unpublished), the inactive chords do not separate active endpoints
in the connected case. Here each individual projected edge that is
not separated in this way gives a balanced point weight. Applying
the signed comparison formula to two point weights shows that the
projected edges do not cross.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Boundary

variable {V W : Finset ℕ} {Y X r k u : ℕ → ℕ} {i j : ℕ}

/-- Equality of comparison differences implies noninterleaving,
including the case of identical chords. -/
theorem uncrossed_of_diff {x y u v : ℕ}
    (h : Boundary.cmp x u - Boundary.cmp y u = Boundary.cmp x v - Boundary.cmp y v) :
    uncrossed x y u v := by
  unfold Boundary.cmp at h
  unfold uncrossed insideArc
  split_ifs at h <;> omega

/-- A family of pairwise noncrossing chords with distinct ends has
zero comparison differences, including along the diagonal. -/
theorem flat_of_uncrossed (inj : Set.InjOn Y ↑V) (inj' : Set.InjOn X ↑V)
    (ne : ∀ i ∈ V, ∀ j ∈ V, Y i ≠ X j)
    (pl : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → uncrossed (Y i) (X i) (Y j) (X j)) :
    Flat V Y X := by
  intro i hi j hj
  by_cases eq : i = j
  · subst j
    have := skew (X i) (Y i)
    have := skew (X i) (X i)
    have := skew (Y i) (Y i)
    omega
  exact same_diff (fun h => eq (inj hi hj h)) (ne i hi j hj) (ne j hj i hi).symm
    (fun h => eq (inj' hi hj h)) (pl i hi j hj eq)

/-- Point charge at a terminal active input. -/
def point (i j : ℕ) : ℤ := if i = j then 1 else 0

/-- A point charge evaluates the difference on the corresponding
return, since different returns have distinct endpoints. -/
theorem charge_point (rinj : Set.InjOn r ↑V) (hi : i ∈ V) (f : ℕ → ℤ) :
    charge V Y X r (point (r i)) f = f (Y i) - f (X i) := by
  unfold charge
  rw [sum_eq_single_of_mem i hi]
  · simp [point]
  intro j hj ne
  simp [point,show r i ≠ r j from fun eq => ne (rinj hi hj eq).symm]

/-- An inactive chord separates no two ends of any projected edge. -/
def Gaps (V W : Finset ℕ) (Y X r : ℕ → ℕ) : Prop :=
  ∀ j ∈ W \ V, ∀ i ∈ V, Boundary.cmp (Y j) (Y i) - Boundary.cmp (X j) (Y i) =
    Boundary.cmp (Y j) (X (r i)) - Boundary.cmp (X j) (X (r i))

/-- With the gap condition the weight of each individual return
is balanced across every inactive chord. -/
theorem Gaps.balanced (h : Gaps V W Y X r) (rinj : Set.InjOn r ↑V) (hi : i ∈ V) :
    Balanced V W Y X r (point (r i)) := by
  intro j hj
  rw [charge_point rinj hi,charge_point rinj hi,Function.comp_apply]
  have := h j hj i hi
  omega

/-- Noninterleaving of the projected returns follows from full
exterior planarity and the gap condition. -/
theorem Restriction.flat (R : Restriction V W r k u)
    (ext : Flat W Y (X ∘ u)) (rest : Flat (W \ V) Y X)
    (h : Gaps V W Y X r) : Flat V Y (X ∘ r) := by
  intro i hi j hj
  have eq := R.cancel ext rest (h.balanced R.active.2.1 hi) (h.balanced R.active.2.1 hj)
  rw [charge_point R.active.2.1 hi,charge_point R.active.2.1 hj,
    charge_point R.active.2.1 hj] at eq
  omega

end SymFun.HookRibbon.Circular.Tours.LargeLink
